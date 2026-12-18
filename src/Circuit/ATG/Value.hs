{-# LANGUAGE RebindableSyntax #-}

-- | Value tensors, masked digits and normalized-excess formulas from Chapter 16.
-- The prime-excess and adelic-comparison theorems remain cited inputs.
module Circuit.ATG.Value
  ( labelMatrix,
    labelRank,
    valueTensor,
    appendOutput,
    valueCutRank,
    DigitMask (..),
    DigitRanks (..),
    digitRanks,
    digitGainBits,
    jointRecoveryGains,
    normalizedExcess,
    degreeRatioBound,
    pressureValue,
    pressureCrossover,
    pressureSlope,
  )
where

import Circuit.ATG.Adelic (primeExponents)
import Data.List (nub)
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import Circuit.ATG.Value

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

-- | Indicator rows for the distinct labels, with columns in first-appearance order.
--
-- >>> labelMatrix ([0,2,0,1] :: [Int])
-- [[1,0,0],[0,1,0],[1,0,0],[0,0,1]]
labelMatrix :: (Eq a) => [a] -> [[Int]]
labelMatrix values = [[bool 0 1 (label == value) | label <- labels] | value <- values]
  where
    labels = nub values

-- | Rank of a label matrix: the number of distinct values.
labelRank :: (Eq a) => [a] -> Int
labelRank = length . nub

-- | Sparse value-tensor terms. Each pair contains an input and its labels at
-- separate output sites; the input itself can be selected by 'valueCutRank'.
valueTensor :: [i] -> [i -> a] -> [(i, [a])]
valueTensor inputs functions = [(input, fmap ($ input) functions) | input <- inputs]

-- | Append an exact output label to every term.
appendOutput :: (i -> a) -> [(i, [a])] -> [(i, [a])]
appendOutput output = fmap (\(input, labels) -> (input, labels <> [output input]))

-- | Rank of a value-tensor flattening. Site indices are zero-based and select
-- output labels independently; the boolean controls inclusion of the input site.
--
-- >>> let terms = valueTensor [(0,0),(0,1),(1,0),(1,1)] [fst, snd]
-- >>> valueCutRank False [0] terms
-- Just 2
-- >>> valueCutRank False [0,1,2] (appendOutput (uncurry (+)) terms)
-- Just 4
-- >>> valueCutRank False [2] terms
-- Nothing
valueCutRank :: (Eq i, Eq a) => Bool -> [Int] -> [(i, [a])] -> Maybe Int
valueCutRank includeInput sites terms
  | length sites /= length (nub sites) = Nothing
  | not uniform || any (\site -> site < 0 || site >= arity) sites = Nothing
  | otherwise = Just (labelRank (fmap project terms))
  where
    arity = case terms of
      [] -> 0
      (_, labels) : _ -> length labels
    uniform = all ((== arity) . length . snd) terms
    project (input, labels) = (if includeInput then Just input else Nothing, fmap (labels !!) sites)

-- | @DirectDigit@ uses @c=v@; @DifferenceDigit@ uses
-- @c=v-q^(d-1)b (mod q^d)@.
data DigitMask = DirectDigit | DifferenceDigit
  deriving (Eq, Show)

-- | Label-matrix ranks before and after appending the exact integer output.
data DigitRanks = DigitRanks
  { digitBaseRank :: Integer,
    digitAuxiliaryRank :: Integer,
    digitJointRank :: Integer
  }
  deriving (Eq, Show)

-- | Rank counts for @y=u+q^m*v@ with @u<q^m@ and @v,b<q^d@.
-- Masking leaves @q^(d-1)@ output lifts, so one masked digit gains one
-- base-@q@ digit and two masked digits still gain exactly one.
--
-- >>> digitRanks 2 1 1 DirectDigit
-- Just (DigitRanks {digitBaseRank = 2, digitAuxiliaryRank = 4, digitJointRank = 4})
-- >>> digitRanks 2 1 1 DifferenceDigit
-- Just (DigitRanks {digitBaseRank = 2, digitAuxiliaryRank = 4, digitJointRank = 8})
-- >>> digitRanks 2 1 2 DifferenceDigit
-- Just (DigitRanks {digitBaseRank = 2, digitAuxiliaryRank = 8, digitJointRank = 16})
-- >>> digitRanks 4 1 1 DifferenceDigit
-- Nothing
digitRanks :: Integer -> Int -> Int -> DigitMask -> Maybe DigitRanks
digitRanks base m digits mask
  | not prime || m <= 0 || digits <= 0 = Nothing
  | otherwise = Just (DigitRanks low auxiliary joint)
  where
    prime = case primeExponents base of
      [(factor, 1)] -> factor == base
      _ -> False
    low = base P.^ m
    auxiliary = base P.^ (m + digits)
    joint = case mask of
      DirectDigit -> auxiliary
      DifferenceDigit -> base P.^ (m + digits + 1)

-- | Base-two log-rank gain from appending the exact output.
digitGainBits :: DigitRanks -> Double
digitGainBits ranks = logBase 2 (fromIntegral (digitJointRank ranks) / fromIntegral (digitAuxiliaryRank ranks))

-- | Gains after learning @b@, @v-b@, or both. Either auxiliary alone leaves
-- every @v@ possible; their separate sites jointly recover it.
--
-- >>> jointRecoveryGains 2 1
-- Just (1.0,1.0,0.0)
jointRecoveryGains :: Integer -> Int -> Maybe (Double, Double, Double)
jointRecoveryGains base m = case digitRanks base m 1 DifferenceDigit of
  Nothing -> Nothing
  Just _ -> Just (gain, gain, 0)
  where
    gain = logBase 2 (fromIntegral base)

-- | Chapter 16's normalized excess @(Jq(T+)-H(T)-Blow)/n@.
-- The output count must be positive and every measurement must be finite.
--
-- >>> normalizedExcess 2 12 8 2
-- Just 1.0
-- >>> normalizedExcess 0 12 8 2
-- Nothing
normalizedExcess :: Int -> Double -> Double -> Double -> Maybe Double
normalizedExcess outputs residueMeasurement integralMeasurement copyAllowance
  | outputs <= 0 || not (all finite [residueMeasurement, integralMeasurement, copyAllowance]) = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    result = (residueMeasurement - integralMeasurement - copyAllowance) / fromIntegral outputs

-- | Degree-ratio bound @exp(2-R)@ from @kR <= log(binomial l k)@.
--
-- >>> degreeRatioBound 2
-- Just 1.0
-- >>> fmap (< 0.01) (degreeRatioBound 7)
-- Just True
degreeRatioBound :: Double -> Maybe Double
degreeRatioBound size
  | not (finite size) || not (finite result) = Nothing
  | otherwise = Just result
  where
    result = exp (2 - size)

-- | Shifted pressure envelope @max(3,2+u,3u-shift)@.
pressureValue :: Double -> Double -> Maybe Double
pressureValue shift u
  | shift < 0 || not (all finite [shift, u]) = Nothing
  | otherwise = Just (max 3 (max (2 + u) (3 * u - shift)))

-- | First point where the slope-three term takes over after a negative shift.
pressureCrossover :: Double -> Maybe Double
pressureCrossover shift
  | shift < 0 || not (finite shift) = Nothing
  | otherwise = Just (1 + shift / 2)

-- | Slope on an open affine region of the pressure envelope. Breakpoints have
-- no unique slope and return 'Nothing'.
--
-- >>> pressureSlope 4 0
-- Just 0.0
-- >>> pressureSlope 4 2.5
-- Just 1.0
-- >>> pressureSlope 4 4
-- Just 3.0
-- >>> pressureSlope 4 3
-- Nothing
pressureSlope :: Double -> Double -> Maybe Double
pressureSlope shift u
  | shift < 0 || not (all finite [shift, u]) = Nothing
  | u < 1 = Just 0
  | u > 1 && u < crossover = Just 1
  | u > crossover = Just 3
  | otherwise = Nothing
  where
    crossover = 1 + shift / 2
