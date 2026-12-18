{-# LANGUAGE RebindableSyntax #-}

-- | Exact two-error decompositions and shared arithmetic error bounds.
module NumHask.ATG.TwoError
  ( TwoError (..),
    twoError,
    rankOneImpostor,
    nearestDivisible,
    ErrorRates (..),
    errorRates,
    validErrorRates,
    RankBound (..),
    rankBound,
  )
where

import GHC.TypeNats (KnownNat)
import NumHask.ATG.Tensor (frobeniusSquared)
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
-- >>> import NumHask.ATG.TwoError

-- | @Y = Z + G + L@ on the dyadic and divisible grids, with a certified
-- relative Frobenius-error allowance.
data TwoError s = TwoError
  { twoErrorTarget :: F.Array s Rational,
    twoErrorApproximation :: F.Array s Rational,
    twoErrorDivisible :: F.Array s Rational,
    twoErrorNorm :: F.Array s Rational,
    twoErrorDenominatorBits :: Int,
    twoErrorDivisibleBits :: Int,
    twoErrorEpsilon :: Double
  }
  deriving (Eq, Show)

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

powerOfTwo :: Int -> Integer
powerOfTwo = (2 P.^)

onDyadicGrid :: Int -> Rational -> Bool
onDyadicGrid bits value
  | bits < 0 || denominator value == 0 = False
  | otherwise = powerOfTwo bits `rem` denominator canonical == 0
  where
    canonical = reduce (numerator value) (denominator value)

onDivisibleGrid :: Int -> Rational -> Bool
onDivisibleGrid bits value
  | bits < 1 || denominator value == 0 = False
  | otherwise = denominator canonical == 1 && numerator canonical `rem` powerOfTwo bits == 0
  where
    canonical = reduce (numerator value) (denominator value)

-- | Validate the decomposition, both entry grids and the squared Frobenius
-- bound exactly. The stored epsilon may be larger than the observed error.
--
-- >>> let Just scalar = twoError 2 3 0.25 (F.array @'[1] [1]) (F.array [(-27) / 4]) (F.array [8]) (F.array [(-1) / 4])
-- >>> (twoErrorDenominatorBits scalar, twoErrorDivisibleBits scalar, twoErrorEpsilon scalar)
-- (2,3,0.25)
-- >>> twoError 1 3 0.25 (F.array @'[1] [1]) (F.array [(-27) / 4]) (F.array [8]) (F.array [(-1) / 4])
-- Nothing
-- >>> fmap twoErrorEpsilon (twoError 1 1 0.25 (F.array @'[1] [2]) (F.array [2 :% 4]) (F.array [4 :% 2]) (F.array [(-2) :% 4]))
-- Just 0.25
-- >>> twoError 1 1 0 (F.array @'[1] [0]) (F.array [0 :% 0]) zero zero
-- Nothing
twoError :: (S.KnownNats s) => Int -> Int -> Double -> F.Array s Rational -> F.Array s Rational -> F.Array s Rational -> F.Array s Rational -> Maybe (TwoError s)
twoError denominatorBits divisibleBits eps target approximation divisible normError
  | denominatorBits < 0 || divisibleBits < 1 = Nothing
  | not (finite eps) || eps < 0 = Nothing
  | target /= approximation + divisible + normError = Nothing
  | not (all (onDyadicGrid denominatorBits) approximation) = Nothing
  | not (all (onDivisibleGrid divisibleBits) divisible) = Nothing
  | frobeniusSquared normError > epsilonRational * epsilonRational * frobeniusSquared target = Nothing
  | otherwise = Just (TwoError target approximation divisible normError denominatorBits divisibleBits eps)
  where
    epsilonRational = toRatio eps

-- | Chapter 8's rank-one approximation to the identity. Its smallest general
-- denominator bound is @q(n-1)@ bits.
--
-- >>> let Just impostor = rankOneImpostor @4 3
-- >>> twoErrorDenominatorBits impostor
-- 9
-- >>> toList (twoErrorApproximation impostor)
-- [1 :% 1,1 :% 8,1 :% 64,1 :% 512,8 :% 1,1 :% 1,1 :% 8,1 :% 64,64 :% 1,8 :% 1,1 :% 1,1 :% 8,512 :% 1,64 :% 1,8 :% 1,1 :% 1]
-- >>> rankOneImpostor @4 0
-- Nothing
rankOneImpostor :: forall n. (KnownNat n, S.KnownNats '[n, n]) => Int -> Maybe (TwoError '[n, n])
rankOneImpostor divisibleBits
  | divisibleBits < 1 || dimension < 1 = Nothing
  | denominatorBitsInteger > P.toInteger (maxBound :: Int) = Nothing
  | otherwise = twoError denominatorBits divisibleBits relativeError target approximation divisible normError
  where
    dimension = S.valueOf @n
    denominatorBitsInteger = P.toInteger divisibleBits * P.toInteger (dimension - 1)
    denominatorBits = fromInteger denominatorBitsInteger
    target = F.ident
    approximation = F.tabulate entry
    entry indices = case S.fromFins indices of
      [row, column] -> dyadicPower (divisibleBits * (row - column))
      _ -> error "rankOneImpostor: expected a matrix index"
    divisible = F.tabulate (triangleEntry (>))
    normError = F.tabulate (triangleEntry (<))
    triangleEntry comparison indices = case S.fromFins indices of
      [row, column] -> bool zero (negate (F.index approximation indices)) (comparison row column)
      _ -> error "rankOneImpostor: expected a matrix index"
    relativeError = sqrt (fromRatio (frobeniusSquared normError / frobeniusSquared target))
    dyadicPower power
      | power >= 0 = fromInteger (powerOfTwo power)
      | otherwise = 1 / fromInteger (powerOfTwo (negate power))

-- | Choose a nearest multiple of @2^q@, breaking exact ties toward positive infinity.
--
-- >>> nearestDivisible 5 ((-64) - 1 / 8)
-- Just ((-64) :% 1)
nearestDivisible :: Int -> Rational -> Maybe Rational
nearestDivisible divisibleBits value
  | divisibleBits < 1 || denominator value == 0 = Nothing
  | otherwise = Just (fromInteger (step * nearestInteger (canonical / fromInteger step)))
  where
    canonical = reduce (numerator value) (denominator value)
    step = powerOfTwo divisibleBits
    nearestInteger x =
      let n = numerator x
          d = denominator x
          (whole, remainder) = P.divMod n d
       in if 2 * remainder >= d then whole + 1 else whole

-- | Norm, denominator and surviving rates shared by Chapters 9 and 10.
data ErrorRates = ErrorRates
  { normPenalty :: Double,
    denominatorPenalty :: Double,
    survivingFraction :: Double
  }
  deriving (Eq, Show)

-- | Check finite nonnegative penalties and a positive surviving rate.
validErrorRates :: ErrorRates -> Bool
validErrorRates rates =
  all finite [normPenalty rates, denominatorPenalty rates, survivingFraction rates]
    && normPenalty rates >= 0
    && denominatorPenalty rates >= 0
    && survivingFraction rates > 0

-- | Compute @alpha = log2(1+3 epsilon)@, @beta = b/(b+q)@ and
-- @theta = 1-alpha-beta@. A nonpositive theta is retained so callers can
-- distinguish an inactive theorem from invalid numerical inputs.
--
-- >>> fmap denominatorPenalty (errorRates 1 99 0.001)
-- Just 1.0e-2
-- >>> fmap (\rates -> survivingFraction rates > 0 && survivingFraction rates < 1) (errorRates 1 99 0.001)
-- Just True
errorRates :: Int -> Int -> Double -> Maybe ErrorRates
errorRates denominatorBits divisibleBits eps
  | denominatorBits < 0 || divisibleBits < 1 || not (finite eps) || eps < 0 = Nothing
  | not (all finite [alpha, beta, theta]) = Nothing
  | otherwise = Just (ErrorRates alpha beta theta)
  where
    alpha = logBase 2 (1 + 3 * eps)
    beta = fromIntegral denominatorBits / (fromIntegral denominatorBits + fromIntegral divisibleBits)
    theta = 1 - alpha - beta

-- | Integer lower bounds for @B = Z + G@ and for the approximation @Z@.
data RankBound = RankBound
  { retainedRank :: Int,
    approximationRank :: Int
  }
  deriving (Eq, Show)

-- | Evaluate Chapter 8's theorem for an independently established flattening
-- rank @r@. Negative approximation bounds are clamped to zero.
--
-- >>> rankBound 100 1 9 0.1
-- Just (RankBound {retainedRank = 99, approximationRank = 88})
-- >>> rankBound 3 0 1 0
-- Just (RankBound {retainedRank = 3, approximationRank = 3})
-- >>> rankBound 3 0 1 0.5
-- Just (RankBound {retainedRank = 3, approximationRank = 1})
-- >>> rankBound 100 1 9 1
-- Nothing
rankBound :: Int -> Int -> Int -> Double -> Maybe RankBound
rankBound rank denominatorBits divisibleBits eps
  | rank < 0 || denominatorBits < 0 || divisibleBits < 1 = Nothing
  | not (finite eps) || eps < 0 || eps >= 1 = Nothing
  | otherwise = Just (RankBound retained (max 0 (P.ceiling approximation)))
  where
    retainedReal = (1 - eps * eps) * fromIntegral rank
    retained = P.ceiling retainedReal
    scaleDenominator = fromIntegral divisibleBits + fromIntegral denominatorBits
    logNumerator = fromIntegral divisibleBits - logBase 2 (1 + eps / sqrt (1 - eps * eps))
    approximation = retainedReal * logNumerator / scaleDenominator
