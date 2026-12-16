{-# LANGUAGE RebindableSyntax #-}

-- | Exact order profiles and local readings for spectral height inequalities.
module Circuit.Spectrum.Measurement
  ( Window (..),
    Profile (..),
    profileMass,
    scalarContact,
    firstPivot,
    secondPivot,
    sameMarkForm,
    reflectionMajorant,
    heightOffset,
  )
where

import Data.List (sortOn)
import Data.List.NonEmpty (NonEmpty)
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Prelude
-- >>> import Circuit.Spectrum.Measurement
-- >>> let d = Profile (Window 1 2 2 :| [Window 2 5 1])
-- >>> let x = Profile (Window 1 4 2 :| [])

-- | One positive-frequency window with a nonnegative reading order.
--
-- The lower endpoint is strictly below the upper endpoint. Endpoints do not
-- affect any of the integrals.
data Window = Window
  { windowLower :: Rational,
    windowUpper :: Rational,
    windowOrder :: Int
  }
  deriving (Eq, Show)

-- | A compactly supported order profile with finitely many marked windows.
newtype Profile = Profile (NonEmpty Window)
  deriving (Eq, Show)

-- | Profile mass against @dR(u) = du/u²@.
--
-- >>> profileMass d
-- 13 :% 10
-- >>> profileMass x
-- 3 :% 2
profileMass :: Profile -> Rational
profileMass (Profile windows) = sum [fromIntegral b * (one / l - one / h) | Window l h b <- toList windows]

-- | Isolated first-layer pivot for contact @c@ and weighted frequency @x@.
--
-- >>> firstPivot 4 4
-- 2 :% 1
firstPivot :: Rational -> Rational -> Rational
firstPivot c x = min (x / 2) (c - x / 2)

-- | Isolated second-layer pivot for contact @c@, derivative depth @d@ and
-- weighted frequency @x@.
--
-- >>> secondPivot 4 1 4
-- 1 :% 1
secondPivot :: Rational -> Rational -> Rational -> Rational
secondPivot c d x = minimum [x, d, 2 * c - x]

shiftedOverlap :: Integer -> Int -> Window -> Window -> Rational
shiftedOverlap p k (Window l h b) (Window l' h' b')
  | lo >= hi = zero
  | otherwise = fromIntegral (b * b') * (one / lo - one / hi)
  where
    scale = fromIntegral (p P.^ k)
    lo = max l (scale * l')
    hi = min h (scale * h')

-- | Scalar contact at a prime, normalized by its logarithm.
--
-- This is the sum over positive shifts @k@ of the profile product
-- @a(z)a(z/p^k)@ integrated against @dR@.
--
-- >>> scalarContact 2 d
-- 13 :% 20
-- >>> scalarContact 3 d
-- 4 :% 15
-- >>> scalarContact 2 x
-- 1 :% 1
-- >>> scalarContact 3 x
-- 1 :% 3
-- >>> scalarContact 7 d
-- 0 :% 1
scalarContact :: Integer -> Profile -> Rational
scalarContact p (Profile windows) = go one zero
  where
    ws = toList windows
    lower = minimum (windowLower <$> ws)
    upper = maximum (windowUpper <$> ws)
    go k acc
      | fromIntegral (p P.^ k) * lower >= upper = acc
      | otherwise = go (k + one) (acc + sum [shiftedOverlap p k w w' | w <- ws, w' <- ws])

reciprocalWindows :: Profile -> [Window]
reciprocalWindows (Profile windows) = sortOn windowLower (invert <$> toList windows)
  where
    invert (Window l h b) = Window (one / h) (one / l) b

f :: Double -> Double
f t = bool (t * log t) zero (t == zero)

doubleWindow :: Window -> (Double, Double, Double)
doubleWindow (Window l h b) = (fromRatio l, fromRatio h, fromIntegral b)

-- | Same-mark archimedean form on reciprocal-frequency windows.
sameMarkForm :: Double -> Profile -> Double
sameMarkForm gamma profile = sum (own <$> ws) + sum (cross <$> pairs ws)
  where
    ws = doubleWindow <$> reciprocalWindows profile
    own (l, h, b) = b * b / 2 * (f h - f l - f (h - l) - (h - l) * gamma)
    cross ((l, h, b), (l', h', b')) = -(b * b' / 2 * (f (h' - l) - f (l' - l) - f (h' - h) + f (l' - h)))
    pairs [] = []
    pairs (w : rest) = ((,) w <$> rest) <> pairs rest

-- | Positive-sign reflection majorant on all ordered window pairs.
reflectionMajorant :: Profile -> Double
reflectionMajorant profile = sum (term <$> pairs)
  where
    ws = doubleWindow <$> reciprocalWindows profile
    pairs = (,) <$> ws <*> ws
    term ((l, h, b), (l', h', b')) = b * b' / 4 * (f (h + h') - f (h + l') - f (l + h') + f (l + l'))

-- | Combined archimedean and finite-prime offset, normalized by twice the
-- profile mass. The first argument is @γ + log(2π)@.
heightOffset :: Double -> [Integer] -> Profile -> Double
heightOffset gamma primes profile = (sameMarkForm gamma profile + reflectionMajorant profile + finite) / (2 * fromRatio (profileMass profile))
  where
    finite = sum [fromRatio (scalarContact p profile) * log (fromIntegral p) | p <- primes]
