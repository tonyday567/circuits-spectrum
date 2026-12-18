{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Fixed-capacity sparse univariate polynomials backed by ordered NumHask.Array vectors.
--
-- @dim@ counts storage slots, not degree. Nonzero terms have strictly ascending
-- degrees and precede zero padding. Addition and multiplication expose their
-- capacity growth in the result type, so these operations never truncate.
module NumHask.ATG.PolyA
  ( PolyA,
    fromTermsA,
    termsA,
    zeroA,
    monomialA,
    oneA,
    coefficientA,
    degreeA,
    evaluateA,
    lagrangeBasisA,
    interpolateA,
    addA,
    negateA,
    multiplyA,
    derivativeA,
    densifyA,
    sparsifyA,
  )
where

import Data.Foldable qualified as Foldable
import Data.List (find, foldl', groupBy, nub, sortOn)
import Data.Maybe (mapMaybe)
import GHC.TypeNats (KnownNat, Nat)
import GHC.TypeNats qualified as TN
import NumHask.Array.Fixed (Array)
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import Numeric.Natural (Natural)
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XDataKinds
-- >>> :set -XRebindableSyntax
-- >>> :set -XTypeApplications
-- >>> import NumHask.Prelude
-- >>> import NumHask.Array.Fixed qualified as F
-- >>> import NumHask.ATG.PolyA

newtype PolyA (dim :: Nat) a = PolyA (Array '[dim] (Natural, a))
  deriving (Eq, Show)

capacity :: forall dim. (KnownNat dim) => Natural
capacity = P.fromIntegral (S.valueOf @dim)

reifyTerms :: forall dim a. (KnownNat dim, Additive a) => [(Natural, a)] -> PolyA dim a
reifyTerms terms = PolyA (F.array (terms <> replicate (P.fromIntegral (capacity @dim) - length terms) (0, zero)))

normalizeTerms :: (Eq a, Additive a) => [(Natural, a)] -> [(Natural, a)]
normalizeTerms = filter ((/= zero) . snd) . fmap combine . groupBy sameDegree . sortOn fst
  where
    sameDegree left right = fst left == fst right
    combine [] = (0, zero)
    combine ((degree, coefficient) : rest) = (degree, foldl' (+) coefficient (fmap snd rest))

-- | Construct a polynomial from arbitrary terms, sorting and combining equal
-- degrees. Returns 'Nothing' when the normalized polynomial exceeds capacity.
--
-- >>> let p = fromTermsA [(2,3),(0,1),(2,-1)] :: Maybe (PolyA 2 Int)
-- >>> fmap termsA p
-- Just [(0,1),(2,2)]
-- >>> fromTermsA [(0,1),(1,1)] :: Maybe (PolyA 1 Int)
-- Nothing
fromTermsA :: forall dim a. (KnownNat dim, Eq a, Additive a) => [(Natural, a)] -> Maybe (PolyA dim a)
fromTermsA terms
  | length normalized > P.fromIntegral (capacity @dim) = Nothing
  | otherwise = Just (reifyTerms normalized)
  where
    normalized = normalizeTerms terms

-- | Nonzero terms in strictly ascending degree order.
termsA :: (Eq a, Additive a) => PolyA dim a -> [(Natural, a)]
termsA (PolyA terms) = filter ((/= zero) . snd) (Foldable.toList terms)

-- | The zero polynomial with no term storage.
zeroA :: PolyA 0 a
zeroA = PolyA (F.array [])

-- | A monomial, or zero when its coefficient is zero.
monomialA :: (Eq a, Additive a) => Natural -> a -> PolyA 1 a
monomialA degree coefficient = reifyTerms (normalizeTerms [(degree, coefficient)])

-- | The multiplicative unit.
oneA :: (Eq a, Additive a, Multiplicative a) => PolyA 1 a
oneA = monomialA 0 one

-- | Coefficient of @t^degree@, defaulting to zero outside the support.
--
-- >>> let Just p = fromTermsA [(0,1),(2,3)] :: Maybe (PolyA 2 Int)
-- >>> (coefficientA p 0, coefficientA p 1, coefficientA p 2)
-- (1,0,3)
coefficientA :: (Eq a, Additive a) => PolyA dim a -> Natural -> a
coefficientA polynomial degree = maybe zero snd (find ((== degree) . fst) (termsA polynomial))

-- | Highest nonzero degree, or 'Nothing' for the zero polynomial.
degreeA :: (Eq a, Additive a) => PolyA dim a -> Maybe Natural
degreeA polynomial = case termsA polynomial of
  [] -> Nothing
  terms -> Just (maximum (fmap fst terms))

naturalPower :: (Multiplicative a) => Natural -> a -> a
naturalPower 0 _ = one
naturalPower powerExponent base = base * naturalPower (powerExponent P.- 1) base

-- | Evaluate a sparse polynomial, sharing powers between consecutive terms.
--
-- >>> let Just p = fromTermsA [(0,1),(2,3)] :: Maybe (PolyA 2 Int)
-- >>> evaluateA p 2
-- 13
-- >>> let Just q = fromTermsA [(0,1),(1,1)] :: Maybe (PolyA 2 Int)
-- >>> evaluateA (multiplyA q q) 3
-- 16
evaluateA :: (Eq a, Additive a, Multiplicative a) => PolyA dim a -> a -> a
evaluateA polynomial point = go 0 one (termsA polynomial)
  where
    go _ _ [] = zero
    go previousDegree previousPower ((degree, coefficient) : rest) =
      let currentPower = previousPower * naturalPower (degree P.- previousDegree) point
       in coefficient * currentPower + go degree currentPower rest

scaleTerms :: (Multiplicative a) => a -> [(Natural, a)] -> [(Natural, a)]
scaleTerms scalar = fmap (fmap (scalar *))

-- | Lagrange basis polynomials for fixed-shape sample points. Repeated points
-- are rejected; the @n@ polynomials each have capacity @n@.
--
-- >>> let samples = F.array [0,1,-1] :: F.Array '[3] Rational
-- >>> let Just basis = lagrangeBasisA samples
-- >>> fmap termsA (toList basis)
-- [[(0,1 :% 1),(2,(-1) :% 1)],[(1,1 :% 2),(2,1 :% 2)],[(1,(-1) :% 2),(2,1 :% 2)]]
-- >>> lagrangeBasisA (F.array [0,0] :: F.Array '[2] Rational)
-- Nothing
lagrangeBasisA :: forall n a. (KnownNat n, Eq a, Field a) => Array '[n] a -> Maybe (Array '[n] (PolyA n a))
lagrangeBasisA samples
  | length points /= length (nub points) = Nothing
  | otherwise = F.array <$> traverse makeBasis [0 .. length points - 1]
  where
    points = Foldable.toList samples
    makeBasis selected = fromTermsA (scaleTerms (recip normalizer) numeratorTerms)
      where
        point = points !! selected
        others = [other | (index, other) <- zip [0 :: Int ..] points, index /= selected]
        numeratorTerms = foldl' multiplyTerms [(0, one)] [[(0, negate other), (1, one)] | other <- others]
        normalizer = product [point - other | other <- others]

-- | Interpolate values at fixed-shape sample points. Repeated points are
-- rejected. Empty samples produce the zero polynomial.
--
-- >>> let samples = F.array [0,1,-1] :: F.Array '[3] Rational
-- >>> let Just p = interpolateA samples (F.array [1,6,2])
-- >>> termsA p
-- [(0,1 :% 1),(1,2 :% 1),(2,3 :% 1)]
interpolateA :: forall n a. (KnownNat n, Eq a, Field a) => Array '[n] a -> Array '[n] a -> Maybe (PolyA n a)
interpolateA samples values = do
  basisPolynomials <- lagrangeBasisA samples
  fromTermsA (foldl' addTerms [] (zipWith (\value polynomial -> scaleTerms value (termsA polynomial)) (Foldable.toList values) (Foldable.toList basisPolynomials)))

addTerms :: (Eq a, Additive a) => [(Natural, a)] -> [(Natural, a)] -> [(Natural, a)]
addTerms [] right = right
addTerms left [] = left
addTerms left@((dl, cl) : restLeft) right@((dr, cr) : restRight)
  | dl < dr = (dl, cl) : addTerms restLeft right
  | dl > dr = (dr, cr) : addTerms left restRight
  | combined == zero = addTerms restLeft restRight
  | otherwise = (dl, combined) : addTerms restLeft restRight
  where
    combined = cl + cr

-- | Exact addition with enough capacity for every input term.
--
-- >>> let Just p = fromTermsA [(0,1),(2,3)] :: Maybe (PolyA 2 Int)
-- >>> let Just q = fromTermsA [(1,4),(2,-3)] :: Maybe (PolyA 2 Int)
-- >>> termsA (addA p q)
-- [(0,1),(1,4)]
addA :: (KnownNat (m TN.+ n), Eq a, Additive a) => PolyA m a -> PolyA n a -> PolyA (m TN.+ n) a
addA left right = reifyTerms (addTerms (termsA left) (termsA right))

-- | Coefficientwise negation.
negateA :: (Subtractive a) => PolyA dim a -> PolyA dim a
negateA (PolyA terms) = PolyA (fmap (fmap negate) terms)

multiplyTerms :: (Eq a, Additive a, Multiplicative a) => [(Natural, a)] -> [(Natural, a)] -> [(Natural, a)]
multiplyTerms left right = foldl' addTerms [] rows
  where
    rows =
      [ filter ((/= zero) . snd) [(dl + dr, cl * cr) | (dr, cr) <- right]
      | (dl, cl) <- left
      ]

-- | Exact convolution with capacity for every pairwise term product.
--
-- >>> let Just p = fromTermsA [(0,1),(1,1)] :: Maybe (PolyA 2 Int)
-- >>> termsA (multiplyA p p)
-- [(0,1),(1,2),(2,1)]
multiplyA :: (KnownNat (m TN.* n), Eq a, Additive a, Multiplicative a) => PolyA m a -> PolyA n a -> PolyA (m TN.* n) a
multiplyA left right = reifyTerms (multiplyTerms (termsA left) (termsA right))

-- | Formal derivative, preserving storage capacity.
--
-- >>> let Just p = fromTermsA [(0,1),(1,1)] :: Maybe (PolyA 2 Int)
-- >>> termsA (derivativeA (multiplyA p p))
-- [(0,2),(1,2)]
derivativeA :: (KnownNat dim, Eq a, Additive a, Multiplicative a, FromInteger a) => PolyA dim a -> PolyA dim a
derivativeA polynomial = reifyTerms (mapMaybe derive (termsA polynomial))
  where
    derive (0, _) = Nothing
    derive (degree, coefficient) = Just (degree P.- 1, coefficient * fromInteger (P.toInteger degree))

-- | Convert to dense coefficients through a single ordered pass. Returns
-- 'Nothing' when the requested vector cannot hold the polynomial's degree.
--
-- >>> let Just p = fromTermsA [(0,1),(2,3)] :: Maybe (PolyA 2 Int)
-- >>> densifyA @4 p
-- Just [1,0,3,0]
-- >>> densifyA @2 p
-- Nothing
densifyA :: forall n dim a. (KnownNat n, Eq a, Additive a) => PolyA dim a -> Maybe (Array '[n] a)
densifyA polynomial
  | any ((>= capacity @n) . fst) terms = Nothing
  | otherwise = Just (F.array (take (P.fromIntegral (capacity @n)) (dense 0 terms)))
  where
    terms = termsA polynomial
    dense _ [] = repeat zero
    dense index remaining@((degree, coefficient) : rest)
      | index < degree = zero : dense (index + 1) remaining
      | index == degree = coefficient : dense (index + 1) rest
      | otherwise = []

-- | Convert dense coefficients to the canonical sparse representation.
--
-- >>> let Just p = fromTermsA [(0,1),(2,3)] :: Maybe (PolyA 2 Int)
-- >>> let Just dense = densifyA @4 p
-- >>> termsA (sparsifyA dense)
-- [(0,1),(2,3)]
sparsifyA :: forall n a. (KnownNat n, Eq a, Additive a) => Array '[n] a -> PolyA n a
sparsifyA coefficients = reifyTerms [(P.fromIntegral degree, coefficient) | (degree, coefficient) <- zip [0 :: Int ..] (Foldable.toList coefficients), coefficient /= zero]
