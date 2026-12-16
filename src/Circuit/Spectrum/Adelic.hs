{-# LANGUAGE RebindableSyntax #-}

-- | Scalar product-formula arithmetic and the diagonal finite-place comparison witness over Q.
module Circuit.Spectrum.Adelic
  ( Place (..),
    ScalarLocal (..),
    DiagonalAdelic (..),
    primeExponents,
    scalarLocals,
    scalarRatioLocals,
    scalarProductSum,
    scaleScalarLocals,
    diagonalAdelic,
  )
where

import Data.List.NonEmpty (NonEmpty (..))
import NumHask.Prelude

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
    diagonalHeightBound :: Double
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
scalarRatioLocals num den = Just $ ScalarLocal Infinity infinityLog :| finite
  where
    infinityLog = log (fromIntegral (abs num)) - log (fromIntegral (abs den))
    finite = fmap (\(p, depth) -> ScalarLocal (Finite p) (-(fromIntegral depth * log (fromIntegral p)))) signedFactors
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

-- | The unit-separation diag(1,p^m) witness at the p-adic place. All logarithms are natural.
diagonalAdelic :: Integer -> Int -> Double -> Maybe DiagonalAdelic
diagonalAdelic p m lambda
  | not prime || m < 0 || lambda <= 0 = Nothing
  | otherwise = Just $ DiagonalAdelic geometric 0 local gap height (lambda * height)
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
