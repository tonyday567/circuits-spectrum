{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE RebindableSyntax #-}

-- | Marginal moment polytopes and weighted marginal-entropy functionals.
module Circuit.ATG.Functional
  ( Triple (..),
    Marginals (..),
    Halfspace (..),
    MomentPolytope (..),
    EntropyConfig (..),
    EntropyResult (..),
    QuantumEvaluation (..),
    defaultEntropyConfig,
    shannonEntropy,
    weightedEntropy,
    validMomentPolytope,
    supportFunction,
    maximumEntropy,
    maximumEntropyWith,
    quantumEntropy,
  )
where

import Data.List (foldl')
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NE
import NumHask.Prelude

-- | Three tensor legs or three weights.
data Triple a = Triple a a a
  deriving (Eq, Show, Functor, Foldable, Traversable)

instance Applicative Triple where
  pure a = Triple a a a
  Triple f g h <*> Triple a b c = Triple (f a) (g b) (h c)

-- | One probability distribution for each tensor leg.
newtype Marginals a = Marginals (Triple [a])
  deriving (Eq, Show, Functor, Foldable, Traversable)

-- | A linear inequality normal · point <= bound.
data Halfspace a = Halfspace (Marginals a) a
  deriving (Eq, Show, Functor, Foldable, Traversable)

-- | An exact or floating V-representation with optional H-representation checks.
data MomentPolytope a = MomentPolytope
  { polytopeVertices :: NonEmpty (Marginals a),
    polytopeFacets :: [Halfspace a]
  }
  deriving (Eq, Show, Functor, Foldable, Traversable)

data EntropyConfig = EntropyConfig
  { entropyTolerance :: Double,
    entropyMaxIterations :: Int,
    entropyLineSearchIterations :: Int
  }
  deriving (Eq, Show)

data EntropyResult = EntropyResult
  { entropyValue :: Double,
    entropyPoint :: Marginals Double,
    entropyGap :: Double,
    entropyIterations :: Int
  }
  deriving (Eq, Show)

newtype QuantumEvaluation = QuantumEvaluation
  { quantumResult :: EntropyResult
  }
  deriving (Eq, Show)

defaultEntropyConfig :: EntropyConfig
defaultEntropyConfig = EntropyConfig 1e-11 10000 60

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Prelude
-- >>> import Circuit.ATG.Functional

-- | Base-two Shannon entropy, with 0 log 0 = 0.
--
-- >>> shannonEntropy [0.5,0.5]
-- 1.0
shannonEntropy :: [Double] -> Double
shannonEntropy = sum . fmap term
  where
    term p = if p > 0 then -(p * logBase 2 p) else 0

weightedEntropy :: Triple Double -> Marginals Double -> Double
weightedEntropy weights (Marginals distributions) = sum $ liftA2 (\theta p -> theta * shannonEntropy p) weights distributions

zipMarginals :: (a -> b -> c) -> Marginals a -> Marginals b -> Marginals c
zipMarginals f (Marginals as) (Marginals bs) = Marginals (liftA2 (zipWith f) as bs)

mapMarginals :: (a -> b) -> Marginals a -> Marginals b
mapMarginals = fmap

scaleMarginals :: Double -> Marginals Double -> Marginals Double
scaleMarginals x = mapMarginals (x *)

addMarginals :: Marginals Double -> Marginals Double -> Marginals Double
addMarginals = zipMarginals (+)

subtractMarginals :: Marginals Double -> Marginals Double -> Marginals Double
subtractMarginals = zipMarginals (-)

dotMarginals :: Marginals Double -> Marginals Double -> Double
dotMarginals as bs = sum $ zipWith (*) (toList as) (toList bs)

averageVertices :: NonEmpty (Marginals Double) -> Marginals Double
averageVertices vertices = scaleMarginals (1 / fromIntegral (length vertices)) (foldl1 addMarginals vertices)

sameShape :: Marginals a -> Marginals b -> Bool
sameShape (Marginals as) (Marginals bs) = and $ liftA2 (\a b -> length a == length b) as bs

normalized :: Double -> Marginals Double -> Bool
normalized tolerance (Marginals distributions) = all validDistribution distributions
  where
    validDistribution ps = not (null ps) && all (>= -tolerance) ps && abs (sum ps - 1) <= tolerance

satisfies :: Double -> Marginals Double -> Halfspace Double -> Bool
satisfies tolerance point (Halfspace normal bound) = sameShape point normal && dotMarginals normal point <= bound + tolerance

-- | Check weights, common leg dimensions, normalization and every supplied facet.
validMomentPolytope :: Double -> Triple Double -> MomentPolytope Double -> Bool
validMomentPolytope tolerance weights polytope =
  all (>= -tolerance) weights
    && abs (sum weights - 1) <= tolerance
    && all validVertex vertices
    && all (\facet -> all (\vertex -> satisfies tolerance vertex facet) vertices) facets
  where
    vertices = polytopeVertices polytope
    facets = polytopeFacets polytope
    first = NE.head vertices
    validVertex vertex = sameShape first vertex && normalized tolerance vertex

-- | Maximize a linear marginal functional over the vertices.
supportFunction :: Marginals Double -> MomentPolytope Double -> Double
supportFunction direction = maximum . fmap (dotMarginals direction) . polytopeVertices

entropyGradient :: Triple Double -> Marginals Double -> Marginals Double
entropyGradient weights (Marginals distributions) = Marginals $ liftA2 gradientLeg weights distributions
  where
    gradientLeg theta = fmap (\p -> if p > 0 then -(theta * (logBase 2 p + 1 / log 2)) else 0)

bestVertex :: Marginals Double -> NonEmpty (Int, Marginals Double) -> (Int, Marginals Double)
bestVertex gradient = foldl1 choose
  where
    choose a b = if dotMarginals gradient (snd b) > dotMarginals gradient (snd a) then b else a

lineSearch :: Int -> Double -> Double -> Triple Double -> Marginals Double -> Marginals Double -> Double
lineSearch iterations lower upper weights point direction = ternary iterations lower upper
  where
    objective gamma = weightedEntropy weights (addMarginals point (scaleMarginals gamma direction))
    ternary 0 lo hi = (lo + hi) / 2
    ternary n lo hi =
      let left = (2 * lo + hi) / 3
          right = (lo + 2 * hi) / 3
       in if objective left < objective right
            then ternary (n - 1) left hi
            else ternary (n - 1) lo right

coefficientAt :: Int -> NonEmpty Double -> Double
coefficientAt index coefficients = case NE.drop index coefficients of
  coefficient : _ -> coefficient
  [] -> 0

vertexAt :: Int -> NonEmpty (Marginals Double) -> Marginals Double
vertexAt index vertices = case NE.drop index vertices of
  vertex : _ -> vertex
  [] -> NE.head vertices

pairwiseCoefficients :: Int -> Int -> Double -> NonEmpty (Int, Marginals Double) -> NonEmpty Double -> NonEmpty Double
pairwiseCoefficients forwardIndex awayIndex gamma indexed coefficients = NE.zipWith update indexed coefficients
  where
    update (index, _) coefficient
      | index == forwardIndex = coefficient + gamma
      | index == awayIndex = coefficient - gamma
      | otherwise = coefficient

-- | Maximize weighted marginal entropy by cyclic pairwise coordinate ascent.
maximumEntropy :: Triple Double -> NonEmpty (Marginals Double) -> EntropyResult
maximumEntropy = maximumEntropyWith defaultEntropyConfig

maximumEntropyWith :: EntropyConfig -> Triple Double -> NonEmpty (Marginals Double) -> EntropyResult
maximumEntropyWith config weights vertices = iterateFrom 0 initialPoint initialCoefficients (weightedEntropy weights initialPoint)
  where
    indexed = NE.zip (0 :| [1 ..]) vertices
    initialPoint = averageVertices vertices
    initialCoefficients = fmap (const (1 / fromIntegral (length vertices))) vertices
    pairs = [(i, j) | i <- [0 .. length vertices - 1], j <- [i + 1 .. length vertices - 1]]
    result iterations point = EntropyResult value point gap iterations
      where
        value = weightedEntropy weights point
        gradient = entropyGradient weights point
        forward = snd $ bestVertex gradient indexed
        linearizedBound = value + dotMarginals gradient (subtractMarginals forward point)
        dimensionBound = sum $ liftA2 (\theta ps -> theta * logBase 2 (fromIntegral (length ps))) weights distributions
        Marginals distributions = point
        upperBound = if all (all (> 0)) distributions then min dimensionBound linearizedBound else dimensionBound
        gap = max 0 (upperBound - value)
    optimizePair (point, coefficients) (forwardIndex, awayIndex) =
      let direction = subtractMarginals (vertexAt forwardIndex vertices) (vertexAt awayIndex vertices)
          lower = -coefficientAt forwardIndex coefficients
          upper = coefficientAt awayIndex coefficients
          gamma = lineSearch (entropyLineSearchIterations config) lower upper weights point direction
          next = addMarginals point (scaleMarginals gamma direction)
          nextCoefficients = pairwiseCoefficients forwardIndex awayIndex gamma indexed coefficients
       in (next, nextCoefficients)
    iterateFrom iterations point coefficients previousValue
      | iterations >= entropyMaxIterations config = result iterations point
      | otherwise =
          let (next, nextCoefficients) = foldl' optimizePair (point, coefficients) pairs
              value = weightedEntropy weights next
           in if abs (value - previousValue) <= entropyTolerance config
                then result (iterations + 1) next
                else iterateFrom (iterations + 1) next nextCoefficients value

-- | Evaluate a quantum functional on a supplied full moment polytope.
quantumEntropy :: Triple Double -> MomentPolytope Double -> QuantumEvaluation
quantumEntropy weights = QuantumEvaluation . maximumEntropy weights . polytopeVertices
