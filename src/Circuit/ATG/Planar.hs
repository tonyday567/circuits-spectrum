{-# LANGUAGE RebindableSyntax #-}

-- | Planar placement geometry and bounds for compatible spectral measurements.
-- These functions evaluate the book's inequalities; they do not construct the
-- cited compatible measurements themselves.
module Circuit.ATG.Planar
  ( validPlacement,
    placementWidth,
    transportBound,
    copyingBound,
    detourGain,
    Triangle (..),
    feasibleTriangle,
    halfPerimeter,
    PlacementBound (..),
    maximumWireCost,
    oneHeavyPlacement,
    twoHeavyPlacement,
    PlanarData (..),
    planarTwoErrorBound,
    wireCapacityBound,
  )
where

import Circuit.ATG.TwoError (ErrorRates (..), validErrorRates)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NE
import NumHask.Prelude
import NumHask.Space.Convex (convexHull, meanWidthPlanar)
import NumHask.Space.Point (Point (..))
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Prelude
-- >>> import NumHask.Space.Point (Point (..))
-- >>> import Circuit.ATG.Planar
-- >>> import Circuit.ATG.TwoError

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

finitePoint :: Point Double -> Bool
finitePoint = all finite

-- | Check that every coordinate is finite.
validPlacement :: NonEmpty (Point Double) -> Bool
validPlacement = all finitePoint

-- | Planar mean width, normalized so a segment has its length and a polygon has
-- half its perimeter.
--
-- >>> placementWidth (Point 0 0 :| [Point 3 4])
-- 5.0
placementWidth :: NonEmpty (Point Double) -> Double
placementWidth = meanWidthPlanar . convexHull

-- | Bound absolute measurement change when legs move between placements.
-- Every moved leg carries its positive local dimension.
--
-- >>> transportBound ((Point 0 0, Point 0.1 0, 16) :| [])
-- Just 0.4
transportBound :: NonEmpty (Point Double, Point Double, Int) -> Maybe Double
transportBound moves
  | any invalid moves = Nothing
  | otherwise = Just (sum (fmap moveCost moves))
  where
    invalid (source, target, dimension) = dimension <= 0 || not (finitePoint source) || not (finitePoint target)
    moveCost (source, target, dimension) = magnitude (target - source) * logBase 2 (fromIntegral dimension)

-- | Bound the cost of copying a readable label from existing readers to new
-- sites. The label dimension must be positive.
--
-- >>> copyingBound (Point 0 0 :| [Point 3 4]) [Point 0 4] 2
-- Just 1.0
copyingBound :: NonEmpty (Point Double) -> [Point Double] -> Int -> Maybe Double
copyingBound readers newSites dimension
  | dimension <= 0 || not (validPlacement readers) || any (not . finitePoint) newSites = Nothing
  | otherwise = Just ((placementWidth allSites - placementWidth readers) * logBase 2 (fromIntegral dimension))
  where
    allSites = NE.fromList (NE.toList readers <> newSites)

-- | Half the detour excess @|AC| + |CB| - |AB|@ for a third reader.
--
-- >>> detourGain (Point 0 0) (Point 3 4) (Point 0 4)
-- Just 1.0
detourGain :: Point Double -> Point Double -> Point Double -> Maybe Double
detourGain a b c
  | any (not . finitePoint) [a, b, c] = Nothing
  | otherwise = Just (placementWidth (a :| [b, c]) - magnitude (b - a))

-- | Side lengths opposite the site pairs AB, BC and CA.
data Triangle = Triangle
  { triangleAB :: Double,
    triangleBC :: Double,
    triangleCA :: Double
  }
  deriving (Eq, Show)

-- | Positive finite side lengths satisfying all triangle inequalities, with
-- collinear placements allowed.
--
-- >>> feasibleTriangle (Triangle 1 1 2)
-- True
-- >>> feasibleTriangle (Triangle 1 1 2.1)
-- False
feasibleTriangle :: Triangle -> Bool
feasibleTriangle (Triangle x y z) =
  all finite sides
    && all (> 0) sides
    && x + y >= z
    && y + z >= x
    && z + x >= y
  where
    sides = [x, y, z]

-- | Half the triangle perimeter.
halfPerimeter :: Triangle -> Double
halfPerimeter (Triangle x y z) = (x + y + z) / 2

-- | A normalized triangle and the maximum of its three weighted wire lengths.
data PlacementBound = PlacementBound
  { placementSides :: Triangle,
    placementMaxCost :: Double
  }
  deriving (Eq, Show)

-- | Maximum weighted side length for three wire-size exponents.
maximumWireCost :: Double -> Double -> Double -> Triangle -> Double
maximumWireCost a b c (Triangle x y z) = maximum [a * x, b * y, c * z]

-- | Optimal normalized placement for wire-size exponents @a,1,1@.
--
-- >>> fmap placementMaxCost (oneHeavyPlacement 2)
-- Just 0.8
-- >>> fmap (halfPerimeter . placementSides) (oneHeavyPlacement 2)
-- Just 1.0
oneHeavyPlacement :: Double -> Maybe PlacementBound
oneHeavyPlacement a
  | not (finite a) || a < 1 = Nothing
  | otherwise = Just (PlacementBound sides (maximumWireCost a 1 1 sides))
  where
    sides = Triangle (2 / (2 * a + 1)) y y
    y = 2 * a / (2 * a + 1)

-- | Optimal normalized placement for wire-size exponents @a,a,1@. The optimum
-- flattens at @a = 2@ and remains flat beyond it.
--
-- >>> fmap placementMaxCost (twoHeavyPlacement 1.5)
-- Just 0.8571428571428571
-- >>> fmap placementSides (twoHeavyPlacement 3)
-- Just (Triangle {triangleAB = 0.5, triangleBC = 0.5, triangleCA = 1.0})
twoHeavyPlacement :: Double -> Maybe PlacementBound
twoHeavyPlacement a
  | not (finite a) || a < 1 = Nothing
  | otherwise = Just (PlacementBound sides (maximumWireCost a a 1 sides))
  where
    sides
      | a <= 2 = Triangle x x (2 * a / (a + 2))
      | otherwise = Triangle 0.5 0.5 1
    x = 2 / (a + 2)

-- | Geometric inputs for the planar two-error estimate. Logarithms are base two.
data PlanarData = PlanarData
  { planarTargetWidth :: Double,
    planarDiameter :: Double,
    planarLogEntries :: Double,
    planarSumScale :: Double
  }
  deriving (Eq, Show)

validPlanarData :: ErrorRates -> PlanarData -> Bool
validPlanarData rates (PlanarData width diameter logEntries sumScale) =
  validErrorRates rates
    && all finite [width, diameter, logEntries, sumScale]
    && all (>= 0) [width, diameter, logEntries, sumScale]

-- | Evaluate Chapter 9's cited lower bound on the planar supremum of the
-- approximant. A positive surviving rate is required.
--
-- >>> let rates = ErrorRates 0 0 1
-- >>> fmap (\bound -> bound > (-0.9) && bound < (-0.8)) (planarTwoErrorBound rates (PlanarData 1.5 1 3 1.5))
-- Just True
planarTwoErrorBound :: ErrorRates -> PlanarData -> Maybe Double
planarTwoErrorBound rates geometry
  | not (validPlanarData rates geometry) || not (finite result) = Nothing
  | otherwise = Just result
  where
    result = survivingFraction rates * planarTargetWidth geometry - (normPenalty rates + denominatorPenalty rates) * planarDiameter geometry * planarLogEntries geometry - planarSumScale geometry * logBase 2 3

-- | Include the direct-sum charge for a positive number of wire alternatives.
--
-- >>> let Just rates = errorRates 1 99 0.001
-- >>> fmap (\bound -> bound > 1418 && bound < 1419) (wireCapacityBound rates (PlanarData 1500 1 3000 1.5) 1024)
-- Just True
wireCapacityBound :: ErrorRates -> PlanarData -> Int -> Maybe Double
wireCapacityBound rates geometry alternatives
  | alternatives <= 0 = Nothing
  | otherwise = do
      bound <- planarTwoErrorBound rates geometry
      let result = bound - planarSumScale geometry * logBase 2 (fromIntegral alternatives)
      if finite result then Just result else Nothing
