{-# LANGUAGE RebindableSyntax #-}

-- | Rational heights, product-formula arithmetic and adelic comparison witnesses.
module NumHask.ATG.Adelic
  ( Place (..),
    ScalarLocal (..),
    DiagonalAdelic (..),
    primeExponents,
    scalarLocals,
    scalarRatioLocals,
    scalarProductSum,
    scalarProductSumBits,
    scaleScalarLocals,
    diagonalAdelic,
    pAdicValuation,
    pAdicLogNormBits,
    primitiveEntries,
    primitiveFrobeniusSquared,
    tensorHeightBits,
    TensorLocal (..),
    tensorLocals,
    tensorLocalHeight,
    placewiseMinimumSum,
    placewiseMinimumNorms,
    localAdvantageSum,
    MatrixComparison (..),
    smithComparison,
    WeightedGap (..),
    weightedGapSum,
    gapBudgetHolds,
    simultaneousGapWeight,
    placewiseChoicePenalty,
    PlacewiseChoice (..),
    placewiseChoiceBound,
  )
where

import Data.List (nub, sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (fromMaybe)
import NumHask.Prelude
import Prelude qualified as P

data Place = Infinity | Finite Integer
  deriving (Eq, Show)

data ScalarLocal = ScalarLocal
  { scalarPlace :: Place,
    scalarLogNorm :: Double
  }
  deriving (Eq, Show)

data DiagonalAdelic = DiagonalAdelic
  { diagonalGeometricLog :: Double,
    diagonalFiniteCoefficientLog :: Double,
    diagonalLocalLog :: Double,
    diagonalGap :: Double,
    diagonalHeight :: Double,
    diagonalHeightBound :: Double,
    diagonalInfiniteLog :: Double,
    diagonalInfiniteGap :: Double
  }
  deriving (Eq, Show)

-- | Prime factors and positive exponents of a nonzero integer's absolute value.
primeExponents :: Integer -> [(Integer, Int)]
primeExponents value
  | value == 0 = []
  | otherwise = factors (abs value) 2
  where
    factors 1 _ = []
    factors n p
      | p * p > n = [(n, 1)]
      | otherwise =
          let (count, rest) = strip n p 0
              next = if p == 2 then 3 else p + 2
           in if count > 0 then (p, count) : factors rest next else factors n next
    strip n p count
      | n `rem` p == 0 = strip (n `quot` p) p (count + 1)
      | otherwise = (count, n)

-- | Local logarithmic absolute values over Q, with unit weights at every place.
scalarLocals :: Integer -> Maybe (NonEmpty ScalarLocal)
scalarLocals value = scalarRatioLocals value 1

-- | Rational scalar local values, including negative exponents from the denominator.
scalarRatioLocals :: Integer -> Integer -> Maybe (NonEmpty ScalarLocal)
scalarRatioLocals 0 _ = Nothing
scalarRatioLocals _ 0 = Nothing
scalarRatioLocals num den = Just $ ScalarLocal Infinity infinityLog :| finiteEntries
  where
    infinityLog = log (fromIntegral (abs num)) - log (fromIntegral (abs den))
    finiteEntries = fmap (\(p, depth) -> ScalarLocal (Finite p) (-(fromIntegral depth * log (fromIntegral p)))) signedFactors
    signedFactors = mergeFactors (primeExponents num) (fmap (\(p, depth) -> (p, -depth)) (primeExponents den))
    mergeFactors xs [] = xs
    mergeFactors [] ys = ys
    mergeFactors xs@((p, a) : rest) ys@((q, b) : rest')
      | p < q = (p, a) : mergeFactors rest ys
      | p > q = (q, b) : mergeFactors xs rest'
      | a + b == 0 = mergeFactors rest rest'
      | otherwise = (p, a + b) : mergeFactors rest rest'

scalarProductSum :: NonEmpty ScalarLocal -> Double
scalarProductSum = sum . fmap scalarLogNorm

scaleScalarLocals :: Double -> NonEmpty ScalarLocal -> NonEmpty ScalarLocal
scaleScalarLocals lambda = fmap (\local -> local {scalarLogNorm = lambda * scalarLogNorm local})

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import NumHask.ATG.Adelic
-- >>> import Data.List.NonEmpty (NonEmpty (..))

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

-- | The unit-separation diag(1,p^m) witness at the p-adic and infinite places. All logarithms are natural.
diagonalAdelic :: Integer -> Int -> Double -> Maybe DiagonalAdelic
diagonalAdelic p m lambda
  | not prime || m < 0 || not (finite lambda) || lambda <= 0 = Nothing
  | otherwise = Just $ DiagonalAdelic geometric 0 local gap height (lambda * height) infinite infiniteGap
  where
    prime = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False
    p' = fromIntegral p
    m' = fromIntegral m
    geometric = log 2
    local = log (1 + exp (-(m' * lambda * log p')))
    gap = geometric - local
    height = 0.5 * log (1 + exp (2 * m' * log p'))
    infiniteScale = 1 + lambda / 2
    infinite = infiniteScale * log (1 + exp (lambda * m' * log p' / infiniteScale))
    infiniteGap = geometric + lambda * height - infinite

-- | Convert the natural-log scalar product sum to bits.
scalarProductSumBits :: NonEmpty ScalarLocal -> Double
scalarProductSumBits locals = scalarProductSum locals / log 2

-- | The exact exponent of a prime in a nonzero rational.
--
-- >>> pAdicValuation 2 (1 / 8)
-- Just (-3)
-- >>> pAdicValuation 2 8
-- Just 3
-- >>> pAdicValuation 4 8
-- Nothing
pAdicValuation :: Integer -> Rational -> Maybe Int
pAdicValuation p value
  | not prime || value == 0 || denominator value == 0 = Nothing
  | otherwise = Just (factorExponent (numerator value) - factorExponent (denominator value))
  where
    prime = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False
    factorExponent = fromMaybe 0 . lookup p . primeExponents

-- | Base-two logarithm of a rational's p-adic absolute value.
pAdicLogNormBits :: Integer -> Rational -> Maybe Double
pAdicLogNormBits p value = fmap (\valuation -> negate (fromIntegral valuation) * logBase 2 (fromIntegral p)) (pAdicValuation p value)

-- | Clear denominators and remove the greatest common entry divisor.
-- The result is a primitive integer representative of the same projective tensor.
--
-- >>> primitiveEntries [6 / 7, 9 / 7, 12 / 7]
-- Just [2,3,4]
-- >>> primitiveEntries [5 / 6]
-- Just [1]
-- >>> primitiveEntries [0,0]
-- Nothing
primitiveEntries :: [Rational] -> Maybe [Integer]
primitiveEntries values
  | null values || all (== 0) values || any ((== 0) . denominator) values = Nothing
  | otherwise = Just (fmap (`quot` commonDivisor) scaled)
  where
    commonDenominator = foldr (P.lcm . denominator) 1 values
    scaled = fmap (\value -> numerator value * (commonDenominator `quot` denominator value)) values
    commonDivisor = foldr (P.gcd . abs) 0 scaled

-- | Exact squared Frobenius norm of the primitive integer representative.
--
-- >>> primitiveFrobeniusSquared [6 / 7, 9 / 7, 12 / 7]
-- Just 29
primitiveFrobeniusSquared :: [Rational] -> Maybe Integer
primitiveFrobeniusSquared = fmap (sum . fmap (\value -> value * value)) . primitiveEntries

-- | Projective tensor height in bits, computed from a primitive integer representative.
--
-- >>> fmap (\height -> abs (height - logBase 2 (sqrt 29)) < 1e-12) (tensorHeightBits [6 / 7, 9 / 7, 12 / 7])
-- Just True
-- >>> tensorHeightBits [5 / 6]
-- Just 0.0
tensorHeightBits :: [Rational] -> Maybe Double
tensorHeightBits values = case primitiveFrobeniusSquared values of
  Nothing -> Nothing
  Just squares
    | not (finite result) -> Nothing
    | otherwise -> Just result
    where
      result = logBase 2 (sqrt (fromIntegral squares))

-- | A tensor's Frobenius norm at infinity or maximum entry norm at a finite place.
data TensorLocal = TensorLocal
  { tensorPlace :: Place,
    tensorLogNorm :: Double
  }
  deriving (Eq, Show)

-- | All nonzero local logarithmic tensor norms over Q, in bits. Finite places
-- with unit norm are omitted.
--
-- >>> fmap (fmap tensorPlace . toList) (tensorLocals [6 / 7, 9 / 7, 12 / 7])
-- Just [Infinity,Finite 3,Finite 7]
tensorLocals :: [Rational] -> Maybe (NonEmpty TensorLocal)
tensorLocals values
  | null values || all (== 0) values || any ((== 0) . denominator) values = Nothing
  | not (all finite (infinityLog : fmap tensorLogNorm finiteLocals)) = Nothing
  | otherwise = Just (TensorLocal Infinity infinityLog :| finiteLocals)
  where
    nonzero = filter (/= 0) values
    infinityLog = logBase 2 (sqrt (sum (fmap (\value -> fromRatio (value * value)) values)))
    primes = nub (sort (concatMap (\value -> fmap fst (primeExponents (numerator value) <> primeExponents (denominator value))) nonzero))
    finiteLocals = filter ((/= 0) . tensorLogNorm) (fmap finiteLocal primes)
    finiteLocal p = TensorLocal (Finite p) (maximum (fmap (fromMaybe 0 . pAdicLogNormBits p) nonzero))

-- | Sum the local tensor norms. This agrees with 'tensorHeightBits'.
tensorLocalHeight :: NonEmpty TensorLocal -> Double
tensorLocalHeight = sum . fmap tensorLogNorm

-- | Sum the placewise minima of two nonzero integer scalars, in bits. Missing
-- finite places carry their implicit unit norm.
--
-- >>> fmap (\total -> abs (total + logBase 2 30) < 1e-12) (placewiseMinimumSum 1 30)
-- Just True
placewiseMinimumSum :: Integer -> Integer -> Maybe Double
placewiseMinimumSum left right = placewiseMinimumNorms (left :| [right])

-- | Sum placewise minima of a nonempty finite list of nonzero integer scalars.
--
-- >>> fmap (\total -> abs (total + logBase 2 72) < 1e-12) (placewiseMinimumNorms (1 :| [8,9]))
-- Just True
placewiseMinimumNorms :: NonEmpty Integer -> Maybe Double
placewiseMinimumNorms values = case traverse scalarLocals values of
  Just localValues
    | finite result -> Just result
    | otherwise -> Nothing
    where
      result = sum (fmap minimumAt places) / log 2
      places = nub (concatMap (fmap scalarPlace . toList) (toList localValues))
      minimumAt place = minimum (fmap (localAt place) localValues)
      localAt place = maybe 0 scalarLogNorm . find ((== place) . scalarPlace)
  _ -> Nothing

-- | The local advantage of the scalars 1 and the product of distinct primes.
--
-- >>> fmap (\total -> abs (total + logBase 2 30) < 1e-12) (localAdvantageSum (2 :| [3,5]))
-- Just True
-- >>> localAdvantageSum (2 :| [2,3])
-- Nothing
localAdvantageSum :: NonEmpty Integer -> Maybe Double
localAdvantageSum primes
  | nub primeList /= primeList || not (all prime primeList) = Nothing
  | otherwise = placewiseMinimumSum 1 (product primeList)
  where
    primeList = toList primes
    prime p = case primeExponents p of
      [(factor, 1)] -> factor == p
      _ -> False

-- | The two sides of the integer-matrix Smith-factor comparison, in bits.
data MatrixComparison = MatrixComparison
  { matrixLocalSum :: Double,
    matrixHeightBound :: Double
  }
  deriving (Eq, Show)

-- | Evaluate the Smith-factor formula for independently certified Smith
-- factors and an independently established Frobenius norm. Positive factors
-- must satisfy the Smith divisibility chain; this function does not compute
-- or certify a Smith decomposition.
--
-- >>> fmap (\result -> matrixLocalSum result <= matrixHeightBound result) (smithComparison (1 :| [4]) (sqrt 17) 1)
-- Just True
-- >>> fmap (\result -> abs (matrixLocalSum result + logBase 2 6) < 1e-12) (smithComparison (6 :| []) 6 1)
-- Just True
smithComparison :: NonEmpty Integer -> Double -> Double -> Maybe MatrixComparison
smithComparison factors frobenius lambda
  | any (<= 0) factorList || not divisibilityChain = Nothing
  | not (all finite [frobenius, lambda]) || frobenius <= 0 || lambda <= 0 = Nothing
  | not (all finite [localSum, heightBound]) = Nothing
  | otherwise = Just (MatrixComparison localSum heightBound)
  where
    factorList = toList factors
    divisibilityChain = and (zipWith (\left right -> right `rem` left == 0) factorList (drop 1 factorList))
    rank = length factorList
    primes = nub (sort (concatMap (fmap fst . primeExponents) factorList))
    localSum = sum (fmap local primes)
    local p = logBase 2 (sum (fmap (factorNorm p) factorList) / fromIntegral rank)
    factorNorm p factor = fromIntegral p ** negate (lambda * fromIntegral (fromMaybe 0 (lookup p (primeExponents factor))))
    heightBound = lambda * logBase 2 frobenius

-- | A normalized place weight and an expected local gap.
data WeightedGap = WeightedGap
  { gapPlaceWeight :: Double,
    gapExpected :: Double
  }
  deriving (Eq, Show)

-- | Sum expected gaps against normalized local weights.
weightedGapSum :: [WeightedGap] -> Maybe Double
weightedGapSum gaps
  | not (all valid gaps) || not (finite result) = Nothing
  | otherwise = Just result
  where
    valid (WeightedGap weight gap) = all finite [weight, gap] && weight >= 0 && gap >= 0
    result = sum (fmap (\(WeightedGap weight gap) -> weight * gap) gaps)

-- | Check the global budget @sum_v n_v E gap_v <= lambda*h(T)@.
gapBudgetHolds :: Double -> Double -> [WeightedGap] -> Maybe Bool
gapBudgetHolds lambda height gaps
  | not (all finite [lambda, height]) || lambda <= 0 || height < 0 = Nothing
  | otherwise = fmap (<= lambda * height) (weightedGapSum gaps)

-- | Markov bound on the total weight where at least one of several expected
-- gaps exceeds the threshold.
--
-- >>> simultaneousGapWeight 0.5 0.25 [1,2]
-- Just 6.0
simultaneousGapWeight :: Double -> Double -> [Double] -> Maybe Double
simultaneousGapWeight lambda threshold heights
  | null heights || not (all finite (lambda : threshold : heights)) = Nothing
  | lambda <= 0 || threshold <= 0 || any (< 0) heights = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    result = lambda * sum heights / threshold

-- | The additive penalty in the placewise-choice theorem. With
-- @gamma = sigma/(2(sigma+20))@, it is
-- @w*log2(3/(2^gamma-1))@; the exponent is significant.
placewiseChoicePenalty :: Double -> Double -> Maybe Double
placewiseChoicePenalty sigma width
  | not (all finite [sigma, width]) || sigma <= 0 || width <= 0 = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    gamma = sigma / (2 * (sigma + 20))
    result = width * logBase 2 (3 / (2 ** gamma - 1))

-- | Aggregate numerical hypotheses for placewise choice. The two positive-sum
-- fields are the weighted @log+@ budgets for errors and approximants.
data PlacewiseChoice = PlacewiseChoice
  { choiceSigma :: Double,
    choiceWidth :: Double,
    choiceHeight0 :: Double,
    choiceErrorLogSum :: Double,
    choiceErrorPositiveSum :: Double,
    choiceApproximantPositiveSum :: Double,
    choiceApproximantHeights :: NonEmpty Double
  }
  deriving (Eq, Show)

-- | Validate the aggregate placewise hypotheses and return
-- @max_v H(Yv) + penalty@. Tensor-level decompositions and local measurements
-- remain external inputs to this numerical witness.
placewiseChoiceBound :: PlacewiseChoice -> Maybe Double
placewiseChoiceBound choice
  | not (all finite [sigma, width, height0, choiceErrorLogSum choice, errorPositive, approximantPositive]) = Nothing
  | sigma <= 0 || width <= 0 || height0 <= 2 / sigma = Nothing
  | choiceErrorLogSum choice > negate (sigma * height0) = Nothing
  | errorPositive < 0 || errorPositive > 10 * height0 || approximantPositive < 0 || approximantPositive > 10 * height0 = Nothing
  | any (< 0) heights || not (all finite heights) = Nothing
  | otherwise = fmap (maximum heights +) (placewiseChoicePenalty sigma width)
  where
    sigma = choiceSigma choice
    width = choiceWidth choice
    height0 = choiceHeight0 choice
    errorPositive = choiceErrorPositiveSum choice
    approximantPositive = choiceApproximantPositiveSum choice
    heights = toList (choiceApproximantHeights choice)
