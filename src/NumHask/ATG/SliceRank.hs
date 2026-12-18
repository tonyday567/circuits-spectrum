{-# LANGUAGE RebindableSyntax #-}

-- | Arithmetic slice-rank bounds, conjugate transfer and the encoded diagonal counterexample.
module NumHask.ATG.SliceRank
  ( SliceRankBound (..),
    sliceErrorLevel,
    naiveSliceCost,
    groupedSliceCost,
    slicePlanarBound,
    naiveSliceRankBound,
    sliceRankBound,
    sliceRankBoundFromErrors,
    conjugateTransfer,
    encodingBits,
    EncodedDiagonal (..),
    encodedDiagonal,
  )
where

import Data.Maybe (fromMaybe)
import GHC.TypeNats (KnownNat)
import NumHask.ATG.Tensor (frobeniusSquared, sharedLabel)
import NumHask.ATG.TwoError (ErrorRates (..), TwoError (..), errorRates, twoError)
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> :set -XTypeApplications
-- >>> import NumHask.Array.Fixed qualified as F
-- >>> import NumHask.Prelude
-- >>> import NumHask.ATG.SliceRank
-- >>> import NumHask.ATG.TwoError

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

-- | The real and integer forms of an arithmetic slice-rank lower bound.
data SliceRankBound = SliceRankBound
  { sliceExponent :: Double,
    sliceRealBound :: Double,
    sliceIntegerBound :: Integer
  }
  deriving (Eq, Show)

-- | @t = log2(1+3 epsilon) + b/(b+q)@ from the two-error theorem.
--
-- >>> sliceErrorLevel 0 1 0
-- Just 0.0
-- >>> sliceErrorLevel 1 0 0
-- Nothing
sliceErrorLevel :: Int -> Int -> Double -> Maybe Double
sliceErrorLevel denominatorBits divisibleBits eps = fmap (\rates -> normPenalty rates + denominatorPenalty rates) (errorRates denominatorBits divisibleBits eps)

-- | The ungrouped wiring price @log2 d + 3/2 log2 r@.
naiveSliceCost :: Integer -> Integer -> Maybe Double
naiveSliceCost dimension slices
  | dimension < 1 || slices < 1 || not (finite result) = Nothing
  | otherwise = Just result
  where
    result = logBase 2 (fromIntegral dimension) + 1.5 * logBase 2 (fromIntegral slices)

-- | The orientation-grouped two-wire price @log2 d + log2 r + 3/2 log2 3@.
groupedSliceCost :: Integer -> Integer -> Maybe Double
groupedSliceCost dimension slices
  | dimension < 1 || slices < 1 || not (finite result) = Nothing
  | otherwise = Just result
  where
    result = logBase 2 (fromIntegral dimension) + logBase 2 (fromIntegral slices) + 1.5 * logBase 2 3

-- | The unit-equilateral planar lower bound used in Chapter 12.
slicePlanarBound :: Integer -> Double -> Maybe Double
slicePlanarBound dimension errorLevel
  | dimension < 1 || not (finite errorLevel) || errorLevel < 0 || errorLevel >= 1 = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    result = (1.5 - 4.5 * errorLevel) * logBase 2 (fromIntegral dimension) - 1.5 * logBase 2 3

makeBound :: Integer -> Double -> Double -> Double -> Maybe SliceRankBound
makeBound dimension errorLevel powerExponent realBound
  | dimension < 1 || not (finite errorLevel) || errorLevel < 0 || errorLevel >= 1 = Nothing
  | not (all finite [powerExponent, realBound]) || realBound < 0 = Nothing
  | otherwise = Just (SliceRankBound powerExponent realBound (max 1 (P.ceiling realBound)))

-- | The naive one-slice-at-a-time bound @d^(1/3-3t)/3@.
naiveSliceRankBound :: Integer -> Double -> Maybe SliceRankBound
naiveSliceRankBound dimension errorLevel = makeBound dimension errorLevel powerExponent realBound
  where
    powerExponent = 1 / 3 - 3 * errorLevel
    realBound = fromIntegral dimension ** powerExponent / 3

-- | Chapter 12's orientation-grouped bound @d^(1/2-9t/2)/27@.
--
-- >>> fmap sliceIntegerBound (sliceRankBound 1099511627776 (1 / 18))
-- Just 38
-- >>> fmap sliceIntegerBound (sliceRankBound 1099511627776 (1 / 8))
-- Just 1
-- >>> fmap sliceIntegerBound (naiveSliceRankBound 1099511627776 (1 / 18))
-- Just 34
sliceRankBound :: Integer -> Double -> Maybe SliceRankBound
sliceRankBound dimension errorLevel = makeBound dimension errorLevel powerExponent realBound
  where
    powerExponent = 1 / 2 - 9 * errorLevel / 2
    realBound = fromIntegral dimension ** powerExponent / 27

-- | Evaluate the slice-rank theorem directly from two-error parameters.
sliceRankBoundFromErrors :: Integer -> Int -> Int -> Double -> Maybe SliceRankBound
sliceRankBoundFromErrors dimension denominatorBits divisibleBits eps = sliceErrorLevel denominatorBits divisibleBits eps >>= sliceRankBound dimension

-- | Combine the errors at two quadratic embeddings into
-- @Y = -V + 2A + (Y-T+) + (V-T-)@. Entry grids and the target-scale norm
-- are checked by 'twoError'; the same construction applies to every sign flip
-- of a square-free radical.
--
-- >>> let Just transfer = conjugateTransfer 1 3 0.5 (F.array @'[1] [1]) (F.array [4]) (F.array [15 / 2]) (F.array [1 / 4]) (F.array [1 / 4])
-- >>> (twoErrorDenominatorBits transfer, twoErrorDivisibleBits transfer, twoErrorEpsilon transfer)
-- (1,3,0.5)
-- >>> conjugateTransfer 1 3 0.5 (F.array @'[1] [1]) (F.array [1]) (F.array [15 / 2]) (F.array [1 / 4]) (F.array [1 / 4])
-- Nothing
conjugateTransfer :: (S.KnownNats s) => Int -> Int -> Double -> F.Array s Rational -> F.Array s Integer -> F.Array s Rational -> F.Array s Rational -> F.Array s Rational -> Maybe (TwoError s)
conjugateTransfer denominatorBits divisibleBits eps target coefficients secondApproximation firstError secondError =
  twoError denominatorBits divisibleBits eps target (negate secondApproximation) (fmap ((2 *) . fromInteger) coefficients) (firstError + secondError)

-- | The encoding scale @q = ceiling(log2(d^2))@ from Problem 12.4.
--
-- >>> encodingBits 2
-- Just 2
-- >>> encodingBits 240
-- Just 16
-- >>> encodingBits 1
-- Nothing
encodingBits :: Int -> Maybe Int
encodingBits dimension
  | dimension < 2 = Nothing
  | otherwise = Just (ceilingLog2 (P.toInteger dimension * P.toInteger dimension))
  where
    ceilingLog2 n = go 0 1
      where
        go bits power
          | power >= n = bits
          | otherwise = go (bits + 1) (2 * power)

-- | A rank-one encoding of the diagonal, together with its exact two-error decomposition.
data EncodedDiagonal d = EncodedDiagonal
  { encodedBits :: Int,
    encodedBase :: Integer,
    encodedDenominatorBits :: Int,
    encodedErrorRatio :: Double,
    encodedDecomposition :: TwoError '[d, d, d]
  }
  deriving (Eq, Show)

-- | Construct @Z_ijk = M^(i+d*j-(d+1)*k)@ with @M = 2^q@. Positive
-- off-diagonal exponents enter the divisible error and negative exponents
-- enter the dyadic norm error. The construction is valid only because the
-- denominator price grows like @q(d^2-1)@.
--
-- >>> let Just encoded = encodedDiagonal @2
-- >>> (encodedBits encoded, encodedBase encoded, encodedDenominatorBits encoded)
-- (2,4,6)
-- >>> encodedErrorRatio encoded <= 1 / 2
-- True
encodedDiagonal :: forall d. (KnownNat d, S.KnownNats '[d, d, d]) => Maybe (EncodedDiagonal d)
encodedDiagonal
  | dimension < 2 || denominatorBitsInteger > P.toInteger (maxBound :: Int) = Nothing
  | otherwise = case encodingBits dimension of
      Nothing -> Nothing
      Just scaleBits ->
        case twoError denominatorBits scaleBits relativeError target approximation divisible normError of
          Nothing -> Nothing
          Just decomposition -> Just (EncodedDiagonal scaleBits (2 P.^ scaleBits) denominatorBits relativeError decomposition)
  where
    dimension = S.valueOf @d
    denominatorBitsInteger = P.toInteger (fromMaybe 0 (encodingBits dimension)) * (P.toInteger dimension * P.toInteger dimension - 1)
    denominatorBits = fromInteger denominatorBitsInteger
    bits = fromMaybe 0 (encodingBits dimension)
    target = sharedLabel
    approximation = F.tabulate (valueAt . exponentAt)
    divisible = F.tabulate (\indices -> let power = exponentAt indices in bool zero (negate (valueAt power)) (power > 0))
    normError = F.tabulate (\indices -> let power = exponentAt indices in bool zero (negate (valueAt power)) (power < 0))
    relativeError = sqrt (fromRatio (frobeniusSquared normError / frobeniusSquared target))
    exponentAt indices = case S.fromFins indices of
      [i, j, k] -> bits * (i + dimension * j - (dimension + 1) * k)
      _ -> error "encodedDiagonal: expected three indices"
    valueAt power
      | power >= 0 = fromInteger (2 P.^ power)
      | otherwise = 1 / fromInteger (2 P.^ negate power)
