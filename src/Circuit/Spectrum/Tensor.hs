{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Fixed-shape tensor operations and independent local restriction.
module Circuit.Spectrum.Tensor
  ( LocalMaps (..),
    matArray,
    identityMap,
    restrict,
    tensorProduct,
    SumShapes,
    directSum,
    ordinarySum,
    contract,
    regroup,
    flatten,
  )
where

import Circuit.Mat (Mat, runMat)
import Circuit.Mat.Harpie (F, finF, matF)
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
  (:&) :: (KnownNat n, KnownNat m) => Mat a (F n) (F m) -> LocalMaps s t a -> LocalMaps (n ': s) (m ': t) a

infixr 5 :&

-- | View a fixed matrix as a 'Mat' local map.
matArray :: forall n m a. (KnownNat n, KnownNat m) => F.Array '[n, m] a -> Mat a (F n) (F m)
matArray a = matF (\i j -> F.index a (S.UnsafeFins [S.fromFin j, S.fromFin i]))

-- | The identity local map at one site.
identityMap :: forall n a. (KnownNat n, Additive a, Multiplicative a) => Mat a (F n) (F n)
identityMap = matArray F.ident

-- | Apply independent local maps at every site.
--
-- >>> let double = matArray (F.array @'[1, 1] [2] :: F.Array '[1, 1] Int)
-- >>> toList (restrict (double :& NoMaps) (F.array @'[1] [3] :: F.Array '[1] Int))
-- [6]
-- >>> let triangular = matArray (F.array @'[2, 2] [2, 3, 0, 2] :: F.Array '[2, 2] Int)
-- >>> toList (restrict (triangular :& NoMaps) (F.array @'[2] [5, 7] :: F.Array '[2] Int))
-- [31,14]
restrict :: forall s t a. (S.KnownNats s, S.KnownNats t, Additive a, Multiplicative a) => LocalMaps s t a -> F.Array s a -> F.Array t a
restrict maps a = F.tabulate entry
  where
    entry out = sum [coefficient maps (S.fromFins out) (S.fromFins i) * F.index a i | i <- inputs]
    inputs = S.UnsafeFins <$> traverse (\n -> [0 .. n - 1]) (S.valuesOf @s)
    coefficient :: LocalMaps s' t' a -> [Int] -> [Int] -> a
    coefficient NoMaps [] [] = one
    coefficient (m :& ms) (o : os) (i : is) = runMat m (finF i) (finF o) * coefficient ms os is
    coefficient _ _ _ = zero

-- | Place computations independently at disjoint sites.
--
-- >>> toList (tensorProduct (F.array @'[2] [2, 3] :: F.Array '[2] Int) (F.array @'[2] [5, 7] :: F.Array '[2] Int))
-- [10,14,15,21]
tensorProduct :: forall s t a. (S.KnownNats s, S.KnownNats t, S.KnownNats (S.Eval ((S.++) s t)), Multiplicative a) => F.Array s a -> F.Array t a -> F.Array (S.Eval ((S.++) s t)) a
tensorProduct = F.expand (*)

type family SumShapes s t where
  SumShapes '[] '[] = '[]
  SumShapes (n ': ns) (m ': ms) = (n + m) ': SumShapes ns ms

data Coherent = BlockA [Int] | BlockB [Int] | Mixed

coherent :: [(Int, Int)] -> [Int] -> Coherent
coherent dims is
  | and (zipWith (\(n, _) i -> i < n) dims is) = BlockA is
  | and (zipWith (\(n, _) i -> i >= n) dims is) = BlockB (zipWith (\(n, _) i -> i - n) dims is)
  | otherwise = Mixed

-- | Place two tensors in separate local blocks at every site.
--
-- >>> toList (directSum (F.array @'[2] [1, 2] :: F.Array '[2] Int) (F.array @'[1] [3] :: F.Array '[1] Int))
-- [1,2,3]
directSum :: forall s t a. (S.KnownNats s, S.KnownNats t, S.KnownNats (SumShapes s t), Additive a) => F.Array s a -> F.Array t a -> F.Array (SumShapes s t) a
directSum a b = F.tabulate entry
  where
    entry s = case coherent (zip (S.valuesOf @s) (S.valuesOf @t)) (S.fromFins s) of
      BlockA is -> F.index a (S.UnsafeFins is)
      BlockB is -> F.index b (S.UnsafeFins is)
      Mixed -> zero

-- | Ordinary entrywise sum on the same sites.
ordinarySum :: (S.KnownNats s, Additive a) => F.Array s a -> F.Array s a -> F.Array s a
ordinarySum = F.zipWith (+)

-- | Multiply two tensors and sum over their aligned dimensions.
contract :: forall a s0 s1 so0 so1 si st ds0 ds1. (Additive a, Multiplicative a, S.KnownNats so0, S.KnownNats so1, S.KnownNats si, S.KnownNats s0, S.KnownNats s1, S.KnownNats st, S.KnownNats ds0, S.KnownNats ds1, so0 ~ S.Eval (S.DeleteDims ds0 s0), so1 ~ S.Eval (S.DeleteDims ds1 s1), si ~ S.Eval (S.GetDims ds0 s0), si ~ S.Eval (S.GetDims ds1 s1), st ~ S.Eval ((S.++) so0 so1)) => F.Dims ds0 -> F.Dims ds1 -> F.Array s0 a -> F.Array s1 a -> F.Array st a
contract ds0 ds1 = F.prod ds0 ds1 sum (*)

-- | Regroup sites by a permutation schedule.
regroup :: forall ds s a. (S.KnownNats s, S.KnownNats (S.Eval (S.Reorder s ds))) => F.Dims ds -> F.Array s a -> F.Array (S.Eval (S.Reorder s ds)) a
regroup = F.reorder

-- | Flatten or regroup local dimensions without changing entry order.
flatten :: forall s' s a. (S.Eval (S.Size s) ~ S.Eval (S.Size s'), S.KnownNats s, S.KnownNats s') => F.Array s a -> F.Array s' a
flatten = F.reshape
