{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE RebindableSyntax #-}

-- | Quadratic field traces, arithmetic transfer and uniform-certificate budgets.
module NumHask.ATG.Transfer
  ( Quadratic (..),
    conjugate,
    traceQuadratic,
    normQuadratic,
    powerQuadratic,
    quadraticEmbeddings,
    quadraticTransfer,
    cubicTrace,
    certificateDenominatorBits,
    certificateVariationBound,
    TraceBudget (..),
    minkowskiVolumeBudget,
  )
where

import NumHask.ATG.Tensor (frobeniusSquared)
import NumHask.ATG.TwoError (TwoError (..), twoError)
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
-- >>> import NumHask.ATG.Transfer
-- >>> import NumHask.ATG.TwoError

-- | @a+b sqrt 2@ with coefficients in @a@.
data Quadratic a = Quadratic
  { quadraticRational :: a,
    quadraticRadical :: a
  }
  deriving (Eq, Show, Functor, Foldable, Traversable)

instance Applicative Quadratic where
  pure a = Quadratic a a
  Quadratic f g <*> Quadratic a b = Quadratic (f a) (g b)

instance (Additive a) => Additive (Quadratic a) where
  zero = pure zero
  (+) = liftA2 (+)

instance (Additive a, Subtractive a) => Subtractive (Quadratic a) where
  negate = fmap negate

instance (Additive a, Multiplicative a) => Multiplicative (Quadratic a) where
  one = Quadratic one zero
  Quadratic a b * Quadratic c d = Quadratic (a * c + b * d + b * d) (a * d + b * c)

-- | The other embedding, @a+b sqrt 2 ↦ a-b sqrt 2@.
conjugate :: (Subtractive a) => Quadratic a -> Quadratic a
conjugate (Quadratic a b) = Quadratic a (negate b)

-- | Sum of both embeddings.
--
-- >>> traceQuadratic (Quadratic 3 2 :: Quadratic Int)
-- 6
traceQuadratic :: (Multiplicative a, FromInteger a) => Quadratic a -> a
traceQuadratic (Quadratic a _) = 2 * a

-- | Product of both embeddings.
--
-- >>> normQuadratic (Quadratic 3 2 :: Quadratic Int)
-- 1
normQuadratic :: (Subtractive a, Multiplicative a) => Quadratic a -> a
normQuadratic value = quadraticRational normValue
  where
    normValue = value * conjugate value

-- | Nonnegative powers in the quadratic ring.
--
-- >>> powerQuadratic 2 (Quadratic 1 1 :: Quadratic Int)
-- Just (Quadratic {quadraticRational = 3, quadraticRadical = 2})
powerQuadratic :: (Subtractive a, Multiplicative a) => Int -> Quadratic a -> Maybe (Quadratic a)
powerQuadratic power value
  | power < 0 = Nothing
  | otherwise = Just (go power)
  where
    go 0 = one
    go n = value * go (n - 1)

-- | Values at the positive and negative square-root embeddings.
--
-- >>> let (plus, minus) = quadraticEmbeddings (Quadratic 3 2 :: Quadratic Double)
-- >>> (plus > 5.8 && plus < 5.9, minus > 0.17 && minus < 0.18)
-- (True,True)
quadraticEmbeddings :: (ExpField a, FromInteger a) => Quadratic a -> (a, a)
quadraticEmbeddings (Quadratic a b) = (a + rootTwo * b, a - rootTwo * b)
  where
    rootTwo = sqrt 2

-- | Construct the two-error decomposition from Chapter 11. The radical
-- coefficient cancels from the norm error, so only the target, integer
-- coefficient array and integral approximant are needed.
--
-- >>> let Just transfer = quadraticTransfer (F.array @'[1] [1]) (F.array [1]) (F.array [1])
-- >>> (twoErrorDenominatorBits transfer, twoErrorDivisibleBits transfer, twoErrorEpsilon transfer)
-- (0,1,0.0)
quadraticTransfer :: (S.KnownNats s) => F.Array s Integer -> F.Array s Integer -> F.Array s Integer -> Maybe (TwoError s)
quadraticTransfer target coefficients approximation = twoError 0 1 relativeError y (negate v) (fmap (2 *) a) normError
  where
    y = fmap fromInteger target
    a = fmap fromInteger coefficients
    v = fmap fromInteger approximation
    normError = y + v - fmap (2 *) a
    relativeError = sqrt (fromRatio (frobeniusSquared normError / frobeniusSquared y))

-- | The three embeddings of @A+xB+x²C@ at the cube roots of two sum to @3A@.
-- The other two arrays are intentionally irrelevant to the trace.
cubicTrace :: (Multiplicative a, FromInteger a) => F.Array s a -> F.Array s a -> F.Array s a -> F.Array s a
cubicTrace a _ _ = fmap (3 *) a

-- | Rounding degree-@D@ certificate parameters to multiples of @2^-h@ costs at
-- most @D*h@ denominator bits.
--
-- >>> certificateDenominatorBits 2 3
-- Just 6
-- >>> certificateDenominatorBits (-1) 3
-- Nothing
certificateDenominatorBits :: Int -> Int -> Maybe Int
certificateDenominatorBits degree fractionalBits
  | degree < 0 || fractionalBits < 0 || bits > P.toInteger (maxBound :: Int) = Nothing
  | otherwise = Just (fromInteger bits)
  where
    bits = P.toInteger degree * P.toInteger fractionalBits

-- | The univariate certificate variation bound @M*D*R^(D-1)*distance@.
--
-- >>> certificateVariationBound 2 6 2 0.1
-- Just 2.4000000000000004
certificateVariationBound :: Int -> Double -> Double -> Double -> Maybe Double
certificateVariationBound degree coefficientBound radius parameterDistance
  | degree < 1 = Nothing
  | not (all finite [coefficientBound, radius, parameterDistance]) = Nothing
  | coefficientBound < 0 || radius < 1 || parameterDistance < 0 = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    result = coefficientBound * fromIntegral degree * radius ** fromIntegral (degree - 1) * parameterDistance
    finite value = not (P.isNaN value || P.isInfinite value)

-- | Inputs to the logarithmic Minkowski volume budget for a trace multiplier.
data TraceBudget = TraceBudget
  { selectedWeight :: Double,
    savingGap :: Double,
    tileCount :: Int,
    formatSize :: Double,
    uncontrolledHeight :: Double,
    finiteBits :: Int
  }
  deriving (Eq, Show)

-- | Room at selected places minus the uncontrolled-place and finite-place costs.
--
-- >>> fmap (> 0) (minkowskiVolumeBudget (TraceBudget 0.9 0.1 10 1000 1 1))
-- Just True
minkowskiVolumeBudget :: TraceBudget -> Maybe Double
minkowskiVolumeBudget (TraceBudget rho gap tiles format height divisibleBits)
  | tiles < 0 || divisibleBits < 0 = Nothing
  | not (all finite [rho, gap, format, height]) = Nothing
  | rho < 0 || rho > 1 || gap <= 0 || format < 0 || height < 0 = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    result = rho * (gap * gap * fromIntegral tiles * format / 3) - (1 - rho) * (4 * fromIntegral tiles * height) - fromIntegral divisibleBits
    finite value = not (P.isNaN value || P.isInfinite value)
