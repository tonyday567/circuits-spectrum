{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Independent local restriction and diagonal direct sums for fixed-shape tensors.
module Circuit.Spectrum.Tensor
  ( LocalMaps (..),
    restrict,
    directSum,
  )
where

import GHC.TypeNats (KnownNat, type (+))
import Harpie.Fixed qualified as F
import Harpie.Shape qualified as S
import NumHask.Prelude

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> :set -XTypeApplications
-- >>> import Harpie.Fixed qualified as F
-- >>> import NumHask.Prelude
-- >>> import Circuit.Spectrum.Tensor

-- | One independent matrix for every tensor site.
data LocalMaps s t a where
  NoMaps :: LocalMaps '[] '[] a
  (:&) :: (KnownNat n, KnownNat m, S.KnownNats s, S.KnownNats t) => F.Array '[m, n] a -> LocalMaps s t a -> LocalMaps (n ': s) (m ': t) a

infixr 5 :&

-- | Apply independent local matrices at every site.
--
-- >>> let double = F.array @'[1, 1] [2] :: F.Array '[1, 1] Int
-- >>> toList (restrict (double :& NoMaps) (F.array @'[1] [3] :: F.Array '[1] Int))
-- [6]
-- >>> let triangular = F.array @'[2, 2] [2, 3, 0, 2] :: F.Array '[2, 2] Int
-- >>> toList (restrict (triangular :& NoMaps) (F.array @'[2] [5, 7] :: F.Array '[2] Int))
-- [31,14]
restrict :: forall s t a. (Additive a, Multiplicative a) => LocalMaps s t a -> F.Array s a -> F.Array t a
restrict NoMaps a = a
restrict ((m :: F.Array '[m, n] a) :& ms) a =
  F.prod (F.Dims @'[1]) (F.Dims @'[0]) sum (*) m (F.maps (F.Dims @'[0]) (restrict ms) a)

type family SumShapes s t where
  SumShapes '[] '[] = '[]
  SumShapes (n ': ns) (m ': ms) = (n + m) ': SumShapes ns ms

-- | Place two tensors in complementary diagonal blocks at every site.
--
-- >>> toList (directSum (F.array @'[2] [1, 2] :: F.Array '[2] Int) (F.array @'[1] [3] :: F.Array '[1] Int))
-- [1,2,3]
directSum ::
  forall s t a.
  ( S.KnownNats s,
    S.KnownNats t,
    S.KnownNats (SumShapes s t),
    KnownNat (S.Eval (S.Rank (SumShapes s t))),
    S.KnownNats (S.Eval (S.Rerank (S.Eval (S.Rank (SumShapes s t))) s)),
    S.KnownNats (S.Eval (S.Rerank (S.Eval (S.Rank (SumShapes s t))) t)),
    Additive a
  ) =>
  F.Array s a ->
  F.Array t a ->
  F.Array (SumShapes s t) a
directSum a b = F.zipWith (+) (F.pad @(SumShapes s t) zero a) (F.lpad @(SumShapes s t) zero b)
