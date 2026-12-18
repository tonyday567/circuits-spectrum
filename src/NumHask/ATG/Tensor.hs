{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Independent local restriction and diagonal direct sums for fixed-shape tensors.
module NumHask.ATG.Tensor
  ( LocalMaps (..),
    restrict,
    sharedLabel,
    ProductShapes,
    tensorProduct,
    PowerShape,
    tensorPower,
    flattenCut,
    frobeniusSquared,
    frobeniusNorm,
    directSum,
  )
where

import Data.List (nub, sortOn)
import GHC.TypeNats (KnownNat, type (+))
import GHC.TypeNats qualified as TN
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
-- >>> import NumHask.ATG.Tensor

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

-- | A shared label on all sites. For unequal site dimensions its dimension is
-- the smallest site dimension; a scalar shape carries the unit tensor.
--
-- >>> toList (sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Int)
-- [1,0,0,0,0,0,0,1]
sharedLabel :: forall s a. (S.KnownNats s, Additive a, Multiplicative a) => F.Array s a
sharedLabel = F.tabulate entry
  where
    entry indices = case S.fromFins indices of
      [] -> one
      first : rest -> bool zero one (all (== first) rest)

type family ProductShapes s t where
  ProductShapes '[] '[] = '[]
  ProductShapes (n ': ns) (m ': ms) = (n TN.* m) ': ProductShapes ns ms

-- | Tensor product at the same sites, grouping each pair of local dimensions.
--
-- >>> toList (tensorProduct (F.array @'[2] [1, 2] :: F.Array '[2] Int) (F.array @'[3] [3, 4, 5] :: F.Array '[3] Int))
-- [3,4,5,6,8,10]
-- >>> tensorProduct (F.ident @[2, 2]) (F.ident @[3, 3]) == (F.ident @[6, 6] :: F.Array '[6, 6] Int)
-- True
tensorProduct :: forall s t a. (S.KnownNats s, S.KnownNats t, S.KnownNats (ProductShapes s t), Multiplicative a) => F.Array s a -> F.Array t a -> F.Array (ProductShapes s t) a
tensorProduct left right = F.tabulate entry
  where
    dimensions = S.valuesOf @t
    entry indices =
      let (leftIndices, rightIndices) = unzip (zipWith split dimensions (S.fromFins indices))
          split dimension index = index `P.quotRem` dimension
       in F.index left (S.UnsafeFins leftIndices) * F.index right (S.UnsafeFins rightIndices)

type family PowerShape s n where
  PowerShape '[] _ = '[]
  PowerShape (d ': ds) n = (d TN.^ n) ': PowerShape ds n

-- | Tensor power with independent copies grouped at each site. The zeroth
-- power is the unit tensor on one-dimensional sites.
--
-- >>> tensorPower @2 (F.array @'[2] [2, 3] :: F.Array '[2] Int) == (F.array @'[4] [4, 6, 6, 9] :: F.Array '[4] Int)
-- True
-- >>> tensorPower @0 (F.array @'[2] [2, 3] :: F.Array '[2] Int) == (F.array @'[1] [1] :: F.Array '[1] Int)
-- True
tensorPower :: forall n s a. (KnownNat n, S.KnownNats s, S.KnownNats (PowerShape s n), Multiplicative a) => F.Array s a -> F.Array (PowerShape s n) a
tensorPower tensor = F.tabulate entry
  where
    dimensions = S.valuesOf @s
    copies = S.valueOf @n
    flatIndices = S.fromFins
    entry indices = product [F.index tensor (S.UnsafeFins (zipWith (digit copyNumber) dimensions (flatIndices indices))) | copyNumber <- [0 .. copies - 1]]
    digit copyNumber dimension index = (index `P.quot` (dimension P.^ copyNumber)) `P.rem` dimension

-- | Flatten a tensor across a cut. Axes are zero-based and may be supplied in
-- any order; rows and columns use canonical site order. Returns 'Nothing' for
-- repeated or missing-axis errors, or output dimensions that do not match the cut.
--
-- >>> let Just cut = flattenCut @2 @4 [0] (sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Int)
-- >>> toList cut
-- [1,0,0,0,0,0,0,1]
-- >>> flattenCut @3 @4 [0] (sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Int)
-- Nothing
-- >>> flattenCut @2 @4 [0, 0] (sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Int)
-- Nothing
flattenCut :: forall m n s a. (KnownNat m, KnownNat n, S.KnownNats s) => [Int] -> F.Array s a -> Maybe (F.Array '[m, n] a)
flattenCut axes tensor
  | not validAxes || S.valueOf @m /= product rowDimensions || S.valueOf @n /= product columnDimensions = Nothing
  | otherwise = Just (F.tabulate entry)
  where
    dimensions = S.valuesOf @s
    siteCount = length dimensions
    validAxes = length (nub axes) == length axes && all (\axis -> axis >= 0 && axis < siteCount) axes
    rowAxes = filter (`elem` axes) [0 .. siteCount - 1]
    columnAxes = filter (`notElem` axes) [0 .. siteCount - 1]
    rowDimensions = (dimensions !!) <$> rowAxes
    columnDimensions = (dimensions !!) <$> columnAxes
    entry indices = case S.fromFins indices of
      [row, column] ->
        let rowIndices = zip rowAxes (S.shapenL rowDimensions row)
            columnIndices = zip columnAxes (S.shapenL columnDimensions column)
            sourceIndices = snd <$> sortOn fst (rowIndices <> columnIndices)
         in F.index tensor (S.UnsafeFins sourceIndices)
      _ -> error "flattenCut: expected a matrix index"

-- | Sum of squared entry magnitudes.
frobeniusSquared :: (Additive a, Multiplicative a, Absolute a) => F.Array s a -> a
frobeniusSquared = sum . fmap (\x -> abs x * abs x)

-- | Frobenius norm of all tensor entries.
--
-- >>> frobeniusNorm (F.array @'[2] [3, 4] :: F.Array '[2] Double)
-- 5.0
frobeniusNorm :: (Absolute a, ExpField a) => F.Array s a -> a
frobeniusNorm = sqrt . frobeniusSquared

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
