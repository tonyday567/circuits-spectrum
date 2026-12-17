{-# LANGUAGE RebindableSyntax #-}

-- | Exact order profiles and local readings for spectral height inequalities.
module Circuit.ATG.Measurement
  ( Window (..),
    Profile,
    profile,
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
import Data.List.NonEmpty (NonEmpty (..))
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Prelude
-- >>> import Circuit.ATG.Measurement
-- >>> let Just d = profile (Window 1 2 2 :| [Window 2 5 1])
-- >>> let Just x = profile (Window 1 4 2 :| [])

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

-- | Construct ordered, nonoverlapping positive-frequency windows with positive total order.
--
-- >>> profile (Window 1 2 1 :| [Window 1 2 1])
-- Nothing
profile :: NonEmpty Window -> Maybe Profile
profile windows = case sortOn windowLower (toList windows) of
  [] -> Nothing
  first : rest
    | all validWindow ordered && nonoverlapping ordered && any ((> 0) . windowOrder) ordered -> Just (Profile (first :| rest))
    | otherwise -> Nothing
    where
      ordered = first : rest
  where
    validWindow (Window lower upper order) = lower > 0 && upper > lower && order >= 0
    nonoverlapping (Window _ upper _ : rest@(Window lower _ _ : _)) = upper <= lower && nonoverlapping rest
    nonoverlapping _ = True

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
-- Just (13 :% 20)
-- >>> scalarContact 3 d
-- Just (4 :% 15)
-- >>> scalarContact 2 x
-- Just (1 :% 1)
-- >>> scalarContact 3 x
-- Just (1 :% 3)
-- >>> scalarContact 7 d
-- Just (0 :% 1)
-- >>> scalarContact 1 d
-- Nothing
scalarContact :: Integer -> Profile -> Maybe Rational
scalarContact p orderProfile
  | not (isPrime p) = Nothing
  | otherwise = Just (contact p orderProfile)

contact :: Integer -> Profile -> Rational
contact p (Profile windows) = go one zero
  where
    ws = toList windows
    lower = minimum (windowLower <$> ws)
    upper = maximum (windowUpper <$> ws)
    go k acc
      | fromIntegral (p P.^ k) * lower >= upper = acc
      | otherwise = go (k + one) (acc + sum [shiftedOverlap p k w w' | w <- ws, w' <- ws])

isPrime :: Integer -> Bool
isPrime p = p >= 2 && all (\d -> p `P.rem` d /= 0) (takeWhile (\d -> d * d <= p) [2 ..])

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
sameMarkForm gamma orderProfile = sum (own <$> ws) + sum (cross <$> pairs ws)
  where
    ws = doubleWindow <$> reciprocalWindows orderProfile
    own (l, h, b) = b * b / 2 * (f h - f l - f (h - l) - (h - l) * gamma)
    cross ((l, h, b), (l', h', b')) = -(b * b' / 2 * (f (h' - l) - f (l' - l) - f (h' - h) + f (l' - h)))
    pairs [] = []
    pairs (w : rest) = ((,) w <$> rest) <> pairs rest

-- | Positive-sign reflection majorant on all ordered window pairs.
reflectionMajorant :: Profile -> Double
reflectionMajorant orderProfile = sum (term <$> pairs)
  where
    ws = doubleWindow <$> reciprocalWindows orderProfile
    pairs = (,) <$> ws <*> ws
    term ((l, h, b), (l', h', b')) = b * b' / 4 * (f (h + h') - f (h + l') - f (l + h') + f (l + l'))

-- | Combined archimedean and finite-prime offset, normalized by twice the
-- profile mass. The first argument is @γ + log(2π)@.
heightOffset :: Double -> [Integer] -> Profile -> Maybe Double
heightOffset gamma primes orderProfile
  | not (all isPrime primes) = Nothing
  | otherwise = Just ((sameMarkForm gamma orderProfile + reflectionMajorant orderProfile + finite) / (2 * fromRatio (profileMass orderProfile)))
  where
    finite = sum [fromRatio (contact p orderProfile) * log (fromIntegral p) | p <- primes]
