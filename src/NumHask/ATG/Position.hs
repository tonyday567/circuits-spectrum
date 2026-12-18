{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Hidden-position tensors, exact local tests and position-counting bounds.
module NumHask.ATG.Position
  ( PositionShape,
    PositionTestShape,
    positionTensor,
    positionMaps,
    positionTest,
    positionOutput,
    erasedPosition,
    positionGain,
    pairLabelSize,
    PositionChoice (..),
    positionChoice,
    positionChoiceContradiction,
  )
where

import GHC.TypeNats (KnownNat)
import GHC.TypeNats qualified as TN
import NumHask.ATG.Tensor (LocalMaps (..), restrict, sharedLabel)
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
-- >>> import NumHask.ATG.Position

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

type family PositionSlots n where
  PositionSlots 0 = '[]
  PositionSlots n = 2 ': PositionSlots (n TN.- 1)

type family PositionTestSlots n where
  PositionTestSlots 0 = '[]
  PositionTestSlots n = 1 ': PositionTestSlots (n TN.- 1)

-- | One position register followed by @m@ binary slots.
type PositionShape m = m ': PositionSlots m

-- | The retained position register followed by scalar test outputs.
type PositionTestShape m = m ': PositionTestSlots m

-- | Store one distinguished vector @c=e1@ and ordinary vectors @u=e0@ elsewhere.
positionTensor :: forall m. (S.KnownNats (PositionShape m)) => F.Array (PositionShape m) Int
positionTensor = F.tabulate entry
  where
    entry indices = case S.fromFins indices of
      position : slots -> bool 0 1 (and (zipWith (\value slot -> value == bool 0 1 (slot == position)) slots [0 ..]))
      _ -> error "positionTensor: expected a position register"

class PositionMapBuilder slots tests where
  buildPositionMaps :: Int -> LocalMaps slots tests Int

instance PositionMapBuilder '[] '[] where
  buildPositionMaps _ = NoMaps

instance (S.KnownNats slots, S.KnownNats tests, PositionMapBuilder slots tests) => PositionMapBuilder (2 ': slots) (1 ': tests) where
  buildPositionMaps guess = (if guess == 0 then distinguish else ordinary) :& buildPositionMaps @slots @tests (guess - 1)
    where
      distinguish = F.array @'[1, 2] [0, 1]
      ordinary = F.array @'[1, 2] [1, 1]

-- | Keep the position register, apply @f(u)=0,f(c)=1@ at the guessed slot,
-- and apply the all-ones functional elsewhere.
positionMaps :: forall m. (KnownNat m, S.KnownNats '[m, m], S.KnownNats (PositionSlots m), S.KnownNats (PositionTestSlots m), PositionMapBuilder (PositionSlots m) (PositionTestSlots m)) => Int -> Maybe (LocalMaps (PositionShape m) (PositionTestShape m) Int)
positionMaps guess
  | guess < 0 || guess >= S.valueOf @m = Nothing
  | otherwise = Just (F.ident :& buildPositionMaps @(PositionSlots m) @(PositionTestSlots m) guess)

-- | Test a guessed position by exact local restriction.
--
-- >>> fmap toList (positionTest @3 1)
-- Just [0,1,0]
-- >>> fmap toList (positionTest @3 0)
-- Just [1,0,0]
-- >>> positionTest @3 3
-- Nothing
positionTest :: forall m. (KnownNat m, S.KnownNats '[m, m], S.KnownNats (PositionShape m), S.KnownNats (PositionSlots m), S.KnownNats (PositionTestSlots m), PositionMapBuilder (PositionSlots m) (PositionTestSlots m)) => Int -> Maybe (F.Array (PositionTestShape m) Int)
positionTest guess = fmap (\maps -> restrict maps (positionTensor @m)) (positionMaps @m guess)

-- | The three-reader label left when the secret and both guesses agree.
positionOutput :: forall m a. (S.KnownNats '[m, m, m], Additive a, Multiplicative a) => F.Array '[m, m, m] a
positionOutput = sharedLabel

-- | Erase the secret register after testing, leaving the original two-party guess wire.
--
-- >>> erasedPosition @3 == F.ident
-- True
erasedPosition :: forall m. (KnownNat m, S.KnownNats '[m], S.KnownNats '[m, m], S.KnownNats '[1, m, m], S.KnownNats '[m, m, m]) => F.Array '[m, m] Int
erasedPosition = F.reshape @'[m, m] (restrict (ordinary :& F.ident :& F.ident :& NoMaps) (positionOutput @m) :: F.Array '[1, m, m] Int)
  where
    ordinary = F.array @'[1, m] (P.replicate (S.valueOf @m) 1)

-- | The triangle gain @1/2 log2 m@ over the original guess wire.
positionGain :: Integer -> Maybe Double
positionGain positions
  | positions <= 0 || not (finite result) = Nothing
  | otherwise = Just result
  where
    result = 0.5 * logBase 2 (fromIntegral positions)

-- | Number of unordered position pairs.
pairLabelSize :: Int -> Maybe Integer
pairLabelSize positions
  | positions < 0 = Nothing
  | otherwise = Just (n * (n - 1) `P.div` 2)
  where
    n = P.toInteger positions

-- | Explicit parameter choices for the toy position contradiction.
data PositionChoice = PositionChoice
  { positionCount :: Integer,
    chainLength :: Integer,
    upperOverhead :: Double,
    lowerOverhead :: Double
  }
  deriving (Eq, Show)

-- | Choose @m=2^16@ and the least integer @N>Bm@. The upper bound is
-- @Bm/N+5@ and the lower bound is @1/2 log2(m)-1 = 7@.
--
-- >>> fmap positionChoiceContradiction (positionChoice 100)
-- Just True
positionChoice :: Double -> Maybe PositionChoice
positionChoice overhead
  | not (finite overhead) || overhead <= 0 || not (all finite [upper, lower]) = Nothing
  | otherwise = Just (PositionChoice positions chain upper lower)
  where
    positions = 65536
    chain = P.floor (overhead * fromIntegral positions) + 1
    upper = overhead * fromIntegral positions / fromIntegral chain + 5
    lower = 7

positionChoiceContradiction :: PositionChoice -> Bool
positionChoiceContradiction choice = upperOverhead choice < lowerOverhead choice
