{-# LANGUAGE RebindableSyntax #-}

-- | Free exponential rings with canonical exact equality.
--
-- An element is an integer polynomial in generators and exponential factors.
-- Each monomial holds at most one exponential factor: multiplication merges
-- @exp(x) exp(y)@ into @exp(x+y)@, and removes @exp(0)@. Consequently, 'Eq'
-- decides exactly the identities induced by commutative-ring arithmetic and
-- the two exponential-ring laws. It does not decide numerical identities that
-- require additional relations or transcendence results.
module NumHask.ATG.ExponentialRing
  ( FreeExp,
    ExpTerm (..),
    generator,
    exponential,
    freeTerms,
    foldExp,
    evalExp,
  )
where

import Data.List (intercalate)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import NumHask.Prelude
import Numeric.Natural (Natural)
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import NumHask.ATG.ExponentialRing

newtype FreeExp a = FreeExp (Map (Monomial a) Integer)
  deriving (Eq, Ord)

data Monomial a = Monomial (Map a Natural) (Maybe (FreeExp a))
  deriving (Eq, Ord)

-- | A canonical term: an integer coefficient, positive generator powers and
-- an optional exponential factor.
data ExpTerm a = ExpTerm
  { termCoefficient :: Integer,
    termGenerators :: [(a, Natural)],
    termExponential :: Maybe (FreeExp a)
  }
  deriving (Eq, Show)

instance (Show a) => Show (FreeExp a) where
  show (FreeExp terms) = case Map.toAscList terms of
    [] -> "0"
    (term : rest) -> showFirst term <> concatMap showNext rest
    where
      showFirst (monomial, coefficient)
        | coefficient < 0 = "-" <> showMagnitude (negate coefficient) monomial
        | otherwise = showMagnitude coefficient monomial
      showNext (monomial, coefficient)
        | coefficient < 0 = " - " <> showMagnitude (negate coefficient) monomial
        | otherwise = " + " <> showMagnitude coefficient monomial
      showMagnitude coefficient (Monomial generators factor)
        | coefficient == 1 && not (null factors) = intercalate "*" factors
        | otherwise = show coefficient <> if null factors then "" else "*" <> intercalate "*" factors
        where
          factors = fmap showPower (Map.toAscList generators) <> maybe [] ((: []) . showFactor) factor
      showPower (name, 1) = show name
      showPower (name, power) = show name <> "^" <> show power
      showFactor argument = "exp(" <> show argument <> ")"

instance (Ord a) => Additive (FreeExp a) where
  FreeExp left + FreeExp right = FreeExp (removeZeroCoefficients (Map.unionWith (+) left right))
  zero = FreeExp Map.empty

instance (Ord a) => Subtractive (FreeExp a) where
  negate (FreeExp terms) = FreeExp (Map.map negate terms)

instance (Ord a) => Multiplicative (FreeExp a) where
  FreeExp left * FreeExp right =
    FreeExp $
      removeZeroCoefficients $
        Map.fromListWith
          (+)
          [ (multiplyMonomials x y, a * b)
          | (x, a) <- Map.toAscList left,
            (y, b) <- Map.toAscList right
          ]
  one = FreeExp (Map.singleton (Monomial Map.empty Nothing) 1)

instance (Ord a) => FromInteger (FreeExp a) where
  fromInteger 0 = zero
  fromInteger coefficient = FreeExp (Map.singleton (Monomial Map.empty Nothing) coefficient)

removeZeroCoefficients :: Map (Monomial a) Integer -> Map (Monomial a) Integer
removeZeroCoefficients = Map.filter (/= 0)

multiplyMonomials :: (Ord a) => Monomial a -> Monomial a -> Monomial a
multiplyMonomials (Monomial generators left) (Monomial generators' right) =
  Monomial (Map.unionWith (+) generators generators') (mergeExponentials left right)

mergeExponentials :: (Ord a) => Maybe (FreeExp a) -> Maybe (FreeExp a) -> Maybe (FreeExp a)
mergeExponentials Nothing factor = factor
mergeExponentials factor Nothing = factor
mergeExponentials (Just left) (Just right)
  | combined == zero = Nothing
  | otherwise = Just combined
  where
    combined = left + right

-- | Embed a generator in its free exponential ring.
--
-- >>> generator 'x' * generator 'y' == generator 'y' * generator 'x'
-- True
generator :: a -> FreeExp a
generator name = FreeExp (Map.singleton (Monomial (Map.singleton name 1) Nothing) 1)

-- | The free exponential operation.
--
-- >>> let x = generator 'x'; y = generator 'y' in exponential (x + y) == exponential x * exponential y
-- True
-- >>> let x = generator 'x' in exponential x * exponential (negate x) == one
-- True
-- >>> exponential (zero :: FreeExp Char) == one
-- True
exponential :: (Ord a) => FreeExp a -> FreeExp a
exponential argument
  | argument == zero = one
  | otherwise = FreeExp (Map.singleton (Monomial Map.empty (Just argument)) 1)

-- | Inspect the canonical terms in deterministic order.
--
-- >>> freeTerms (generator 'x' * generator 'x')
-- [ExpTerm {termCoefficient = 1, termGenerators = [('x',2)], termExponential = Nothing}]
-- >>> let x = generator 'x' in show (2 * x * exponential (x + 1))
-- "2*'x'*exp(1 + 'x')"
freeTerms :: FreeExp a -> [ExpTerm a]
freeTerms (FreeExp terms) = fmap expose (Map.toAscList terms)
  where
    expose (Monomial generators factor, coefficient) = ExpTerm coefficient (Map.toAscList generators) factor

-- | The universal fold into a ring equipped with integer embedding and an
-- exponential operation. Supplying operations that obey the exponential-ring
-- laws makes this the unique exponential-ring homomorphism extending the
-- generator assignment.
foldExp ::
  (Ord a, Ring r) =>
  (Integer -> r) ->
  (r -> r) ->
  (a -> r) ->
  FreeExp a ->
  r
foldExp embedInteger expTarget assignment (FreeExp terms) = sum (fmap value (Map.toAscList terms))
  where
    value (Monomial generators factor, coefficient) =
      embedInteger coefficient
        * product (fmap (power assignment) (Map.toAscList generators))
        * maybe one (expTarget . foldExp embedInteger expTarget assignment) factor
    power assign (name, degree) = naturalPower (assign name) degree

naturalPower :: (Multiplicative a) => a -> Natural -> a
naturalPower _ 0 = one
naturalPower base degree
  | P.even degree = naturalPower (base * base) (degree `P.quot` 2)
  | otherwise = base * naturalPower base (degree P.- 1)

-- | Evaluate through NumHask's 'ExpField'.
--
-- >>> evalExp (const 0) (exponential (one :: FreeExp Char)) :: Double
-- 2.718281828459045
evalExp :: (Ord a, ExpField r, FromInteger r) => (a -> r) -> FreeExp a -> r
evalExp = foldExp fromInteger exp
