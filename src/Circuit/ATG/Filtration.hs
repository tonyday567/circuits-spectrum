{-# LANGUAGE RebindableSyntax #-}

-- | Vanishing-order filtrations, polynomial orbit tests and evaluation grids.
-- Simultaneous adelic comparison and the monodromy theorems remain cited inputs.
module Circuit.ATG.Filtration
  ( filtrationDimensions,
    meanOrder,
    cappedOrders,
    cappedMeanOrder,
    survivingLineBound,
    Bivariate,
    bivariate,
    bivariateTerms,
    evaluateBivariate,
    lineOrbitFactor,
    lineOrbitRemainder,
    vanishesOnLineOrbit,
    hyperbolaOrbitFactor,
    hyperbolaOrbitRemainder,
    vanishesOnHyperbolaOrbit,
    evaluationRow,
    gridPoints,
    gridEvaluationRank,
    gridEvaluationCount,
  )
where

import Circuit.ATG.Rank (rationalRank)
import Data.List (groupBy, sortOn)
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import Circuit.ATG.Filtration

validOrders :: [Int] -> Bool
validOrders = all (>= 0)

naturalPower :: (Multiplicative a) => Int -> a -> a
naturalPower 0 _ = one
naturalPower power value = value * naturalPower (power - 1) value

-- | Dimensions of the order filtration at levels one through the largest order.
-- A basis vector of order @k@ occurs in exactly the first @k@ dimensions.
--
-- >>> filtrationDimensions [0,0,1,3,6]
-- Just [3,2,2,1,1,1]
-- >>> filtrationDimensions [0,-1]
-- Nothing
filtrationDimensions :: [Int] -> Maybe [Int]
filtrationDimensions orders
  | not (validOrders orders) = Nothing
  | otherwise = Just [length (filter (>= level) orders) | level <- [1 .. P.maximum (0 : orders)]]

-- | Mean adapted-basis order. The empty space has no mean.
--
-- >>> meanOrder [0,0,1,3,6]
-- Just (2 :% 1)
meanOrder :: [Int] -> Maybe Rational
meanOrder orders
  | null orders || not (validOrders orders) = Nothing
  | otherwise = Just (fromInteger (sum (fmap P.toInteger orders)) / fromIntegral (length orders))

-- | Cap every order at a truncation level.
cappedOrders :: Int -> [Int] -> Maybe [Int]
cappedOrders cap orders
  | cap < 0 || not (validOrders orders) = Nothing
  | otherwise = Just (fmap (min cap) orders)

-- | Mean order after truncation.
--
-- >>> cappedMeanOrder 3 [0,0,1,3,6]
-- Just (7 :% 5)
cappedMeanOrder :: Int -> [Int] -> Maybe Rational
cappedMeanOrder cap orders = cappedOrders cap orders >>= meanOrder

-- | Lower bound @N/r@ on the mean truncated order when one line survives to
-- level @N@ in an @r@-dimensional space.
--
-- >>> survivingLineBound 5 6
-- Just (6 :% 5)
survivingLineBound :: Int -> Int -> Maybe Rational
survivingLineBound dimension level
  | dimension <= 0 || level < 0 = Nothing
  | otherwise = Just (fromIntegral level / fromIntegral dimension)

normalizeTerms :: (Ord monomial) => [(monomial, Rational)] -> [(monomial, Rational)]
normalizeTerms = filter ((/= 0) . snd) . fmap combine . groupBy sameMonomial . sortOn fst
  where
    sameMonomial left right = fst left == fst right
    combine [] = error "normalizeTerms: empty group"
    combine (term : rest) = (fst term, sum (fmap snd (term : rest)))

-- | Exact bivariate polynomial with nonnegative powers and ascending monomials.
newtype Bivariate = Bivariate
  { bivariateTerms :: [((Int, Int), Rational)]
  }
  deriving (Eq, Show)

-- | Combine repeated monomials and remove zero coefficients.
--
-- >>> bivariate [((1,0),1),((0,1),-2)]
-- Just (Bivariate {bivariateTerms = [((0,1),(-2) :% 1),((1,0),1 :% 1)]})
-- >>> bivariate [((-1,0),1)]
-- Nothing
bivariate :: [((Int, Int), Rational)] -> Maybe Bivariate
bivariate terms
  | any (\((x, y), _) -> x < 0 || y < 0) terms = Nothing
  | otherwise = Just (Bivariate (normalizeTerms terms))

-- | Evaluate at a pair of rational numbers.
evaluateBivariate :: Bivariate -> Rational -> Rational -> Rational
evaluateBivariate (Bivariate terms) x y = sum [coefficient * naturalPower xPower x * naturalPower yPower y | ((xPower, yPower), coefficient) <- terms]

-- | The defining factor @Y-slope*X@ of a line orbit.
lineOrbitFactor :: Rational -> Bivariate
lineOrbitFactor slope = Bivariate (normalizeTerms [((0, 1), 1), ((1, 0), negate slope)])

-- | Remainder after substituting @Y=slope*X@. Its vanishing is equivalent to
-- divisibility by 'lineOrbitFactor' and to vanishing on the entire line orbit.
--
-- >>> fmap (lineOrbitRemainder 2) (bivariate [((0,1),1),((1,0),-2)])
-- Just []
-- >>> fmap (lineOrbitRemainder 2) (bivariate [((1,0),1)])
-- Just [(1,1 :% 1)]
lineOrbitRemainder :: Rational -> Bivariate -> [(Int, Rational)]
lineOrbitRemainder slope (Bivariate terms) = normalizeTerms [(xPower + yPower, coefficient * naturalPower yPower slope) | ((xPower, yPower), coefficient) <- terms]

-- | Test exact vanishing on @(t,slope*t)@.
vanishesOnLineOrbit :: Rational -> Bivariate -> Bool
vanishesOnLineOrbit slope = null . lineOrbitRemainder slope

-- | The defining factor @XY-1@ of the nonzero hyperbola orbit.
hyperbolaOrbitFactor :: Bivariate
hyperbolaOrbitFactor = Bivariate [((0, 0), -1), ((1, 1), 1)]

-- | Laurent remainder after substituting @Y=1/X@. A zero remainder is
-- equivalent to divisibility by @XY-1@ in the polynomial ring.
--
-- >>> hyperbolaOrbitRemainder hyperbolaOrbitFactor
-- []
hyperbolaOrbitRemainder :: Bivariate -> [(Int, Rational)]
hyperbolaOrbitRemainder (Bivariate terms) = normalizeTerms [(xPower - yPower, coefficient) | ((xPower, yPower), coefficient) <- terms]

-- | Test exact vanishing on @(t,1/t)@ for nonzero @t@.
vanishesOnHyperbolaOrbit :: Bivariate -> Bool
vanishesOnHyperbolaOrbit = null . hyperbolaOrbitRemainder

-- | Tensor product of one-variable evaluation rows.
--
-- >>> evaluationRow 2 1 2 3
-- Just [1 :% 1,3 :% 1,2 :% 1,6 :% 1,4 :% 1,12 :% 1]
evaluationRow :: Int -> Int -> Rational -> Rational -> Maybe [Rational]
evaluationRow xDegree yDegree x y
  | xDegree < 0 || yDegree < 0 = Nothing
  | otherwise = Just [xPower * yPower | xPower <- powers x xDegree, yPower <- powers y yDegree]
  where
    powers value degree = [naturalPower power value | power <- [0 .. degree]]

-- | The square integer grid with one more point than either degree bound.
gridPoints :: Int -> Int -> [(Rational, Rational)]
gridPoints xDegree yDegree = [(fromIntegral x, fromIntegral y) | x <- [0 .. xDegree], y <- [0 .. yDegree]]

-- | Rank of the evaluation functionals at the supplied points. A full square
-- grid has rank @(dx+1)(dy+1)@; fewer functionals leave a nonzero kernel.
gridEvaluationRank :: Int -> Int -> [(Rational, Rational)] -> Maybe Int
gridEvaluationRank xDegree yDegree points = traverse (uncurry (evaluationRow xDegree yDegree)) points >>= rationalRank

-- | Dimension of polynomials bounded by the two separate degrees.
gridEvaluationCount :: Int -> Int -> Maybe Integer
gridEvaluationCount xDegree yDegree
  | xDegree < 0 || yDegree < 0 = Nothing
  | otherwise = Just ((P.toInteger xDegree + 1) * (P.toInteger yDegree + 1))
