{-# LANGUAGE RebindableSyntax #-}

-- | Exact coprime-sum arithmetic and symbolic thresholds for the abc conjecture.
module NumHask.ATG.Abc
  ( AbcTriple (..),
    radical,
    abcTriple,
    abcRadical,
    abcQuality,
    abcHeightRatio,
    abcMargin,
    Tower (..),
    effectiveThreshold,
  )
where

import NumHask.ATG.Adelic (primeExponents)
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import NumHask.ATG.Abc

-- | A coprime positive integer sum @a + b = c@.
data AbcTriple = AbcTriple
  { abcA :: Integer,
    abcB :: Integer,
    abcC :: Integer
  }
  deriving (Eq, Show)

radicalFactors :: Integer -> Integer
radicalFactors = product . fmap fst . primeExponents

-- | The product of the distinct prime divisors of a positive integer.
--
-- >>> radical 360
-- Just 30
-- >>> radical 12
-- Just 6
-- >>> radical 0
-- Nothing
radical :: Integer -> Maybe Integer
radical value
  | value <= 0 = Nothing
  | otherwise = Just (radicalFactors value)

-- | Validate a coprime positive sum.
--
-- >>> abcTriple 1 8 9
-- Just (AbcTriple {abcA = 1, abcB = 8, abcC = 9})
-- >>> abcTriple 2 4 6
-- Nothing
abcTriple :: Integer -> Integer -> Integer -> Maybe AbcTriple
abcTriple a b c
  | a > 0 && b > 0 && c == a + b && P.gcd a b == 1 = Just (AbcTriple a b c)
  | otherwise = Nothing

-- | The radical of @abc@ for a validated triple.
--
-- >>> abcRadical <$> abcTriple 2 6436341 6436343
-- Just 15042
abcRadical :: AbcTriple -> Integer
abcRadical (AbcTriple a b c) = radicalFactors (a * b * c)

-- | The logarithmic quality @log c / log rad(abc)@.
--
-- >>> abcQuality (AbcTriple 1 1 2)
-- 1.0
abcQuality :: AbcTriple -> Double
abcQuality triple = logBase (fromIntegral (abcRadical triple)) (fromIntegral (abcC triple))

-- | The normalized radical height @R/H = log rad(abc) / log c@.
abcHeightRatio :: AbcTriple -> Double
abcHeightRatio = (1 /) . abcQuality

-- | The largest margin @eta@ satisfying @R <= (1-eta)H@.
--
-- >>> let Just triple = abcTriple 3 125 128
-- >>> (abcRadical triple, abcHeightRatio triple > 0.7 && abcHeightRatio triple < 0.702, abcMargin triple > 0.298 && abcMargin triple < 0.3)
-- (30,True,True)
abcMargin :: AbcTriple -> Double
abcMargin triple = 1 - abcHeightRatio triple

-- | The unevaluated binary tower @tow_height(argument)@.
data Tower = Tower
  { towerHeight :: Int,
    towerArgument :: Integer
  }
  deriving (Eq, Show)

-- | The symbolic threshold @tow_6(10^15 N)@ with @N = 1 + ceil(1/epsilon)@.
--
-- >>> effectiveThreshold 1
-- Just (Tower {towerHeight = 6, towerArgument = 2000000000000000})
-- >>> effectiveThreshold (1 / 3)
-- Just (Tower {towerHeight = 6, towerArgument = 4000000000000000})
-- >>> effectiveThreshold 0
-- Nothing
effectiveThreshold :: Rational -> Maybe Tower
effectiveThreshold increment
  | increment <= 0 = Nothing
  | otherwise = Just (Tower 6 (1000000000000000 * (1 + ceilingPositive (1 / increment))))
  where
    ceilingPositive value = (numerator value + denominator value - 1) `P.div` denominator value
