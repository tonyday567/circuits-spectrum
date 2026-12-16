{-# LANGUAGE RebindableSyntax #-}

-- | Finite functional screening for asymptotic-restriction obstructions.
module Circuit.Spectrum.Restriction
  ( FunctionalPair (..),
    Obstruction (..),
    DirectionScreen (..),
    PairClassification (..),
    PairScreen (..),
    functionalDifference,
    screenDirection,
    screenPair,
    simplexWeights,
    refineCrossing,
  )
where

import Circuit.Spectrum.Functional (Triple (..))
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NE
import NumHask.Prelude

-- | Demand and supply evaluations at one named spectral point.
data FunctionalPair = FunctionalPair
  { spectralPointName :: String,
    demandValue :: Triple Double -> Double,
    supplyValue :: Triple Double -> Double
  }

data Obstruction = Obstruction
  { obstructionName :: String,
    obstructionWeights :: Triple Double,
    obstructionDemand :: Double,
    obstructionSupply :: Double
  }
  deriving (Eq, Show)

data DirectionScreen
  = Obstructed (NonEmpty Obstruction)
  | NoSampledObstruction
  deriving (Eq, Show)

data PairClassification = Incomparable | ForwardObstructed | BackwardObstructed | Inconclusive
  deriving (Eq, Show)

data PairScreen = PairScreen
  { forwardScreen :: DirectionScreen,
    backwardScreen :: DirectionScreen,
    pairClassification :: PairClassification
  }
  deriving (Eq, Show)

functionalDifference :: FunctionalPair -> Triple Double -> Double
functionalDifference pair weights = demandValue pair weights - supplyValue pair weights

obstructionAt :: Double -> FunctionalPair -> Triple Double -> Maybe Obstruction
obstructionAt tolerance pair weights =
  let demand = demandValue pair weights
      supply = supplyValue pair weights
   in if demand > supply + tolerance
        then Just $ Obstruction (spectralPointName pair) weights demand supply
        else Nothing

-- | Find actual counterexamples to demand <= supply in a finite functional sample.
screenDirection :: Double -> [FunctionalPair] -> [Triple Double] -> DirectionScreen
screenDirection tolerance pairs weights = maybe NoSampledObstruction Obstructed (NE.nonEmpty (concatMap obstruct pairs))
  where
    obstruct pair = case mapMaybe (obstructionAt tolerance pair) weights of
      [] -> []
      first : rest -> [NE.head (first :| rest)]

-- | Screen both directions. No sampled obstruction is inconclusive, not an existence proof.
screenPair :: Double -> [FunctionalPair] -> [Triple Double] -> PairScreen
screenPair tolerance pairs weights = PairScreen forward backward classification
  where
    forward = screenDirection tolerance pairs weights
    backward = screenDirection tolerance (fmap reversePair pairs) weights
    reversePair (FunctionalPair name demand supply) = FunctionalPair name supply demand
    classification = case (forward, backward) of
      (Obstructed _, Obstructed _) -> Incomparable
      (Obstructed _, NoSampledObstruction) -> ForwardObstructed
      (NoSampledObstruction, Obstructed _) -> BackwardObstructed
      _ -> Inconclusive

-- | Rational barycentric weights with denominator n. Empty when n is nonpositive.
simplexWeights :: Int -> [Triple Rational]
simplexWeights n
  | n <= 0 = []
  | otherwise = [Triple (fromIntegral i / n') (fromIntegral j / n') (fromIntegral (n - i - j) / n') | i <- [0 .. n], j <- [0 .. n - i]]
  where
    n' = fromIntegral n

-- | Bisect a bracketed functional sign change without claiming to construct a restriction map.
refineCrossing :: Int -> FunctionalPair -> Triple Double -> Triple Double -> (Triple Double, Triple Double)
refineCrossing iterations pair left right = go iterations left (functionalDifference pair left) right (functionalDifference pair right)
  where
    go 0 left' _ right' _ = (left', right')
    go n left' leftDifference right' rightDifference
      | leftDifference * rightDifference > 0 = (left', right')
      | otherwise =
          let middle = liftA2 (\a b -> (a + b) / 2) left' right'
              middleDifference = functionalDifference pair middle
           in if leftDifference * middleDifference <= 0
                then go (n - 1) left' leftDifference middle middleDifference
                else go (n - 1) middle middleDifference right' rightDifference
