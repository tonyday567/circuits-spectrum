{-# LANGUAGE RebindableSyntax #-}

-- | Finite rank observations with independent exact factorization certificates.
module Circuit.ATG.Rank
  ( fullRank,
    certifyRank,
    certifyCutRank,
    geometricMeanRank,
  )
where

import Circuit.ATG.Tensor (flattenCut)
import GHC.TypeNats (KnownNat)
import Harpie.Fixed qualified as F
import Harpie.Fixed.Field (luM)
import Harpie.Shape qualified as S
import NumHask.Prelude

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> :set -XTypeApplications
-- >>> import Harpie.Fixed qualified as F
-- >>> import NumHask.Prelude
-- >>> import Circuit.ATG.Rank

-- | Witness full rank through a nonzero LU diagonal.
--
-- >>> fullRank (F.ident @[2, 2] :: F.Array '[2, 2] Rational)
-- True
-- >>> fullRank (F.konst @[2, 2] one :: F.Array '[2, 2] Rational)
-- False
fullRank :: forall n a. (KnownNat n, Subtractive a, Divisive a, Absolute a, Ord a) => F.Array '[n, n] a -> Bool
fullRank a = zero `notElem` F.diag u
  where
    (_, _, u) = luM a

-- | Certify rank @r@ exactly through @A = L R@ and nonsingular Gram matrices for both factors.
certifyRank :: forall m r n. (KnownNat m, KnownNat r, KnownNat n, S.KnownNats '[m, n], S.KnownNats '[m, r], S.KnownNats '[r, n]) => F.Array '[m, n] Integer -> F.Array '[m, r] Integer -> F.Array '[r, n] Integer -> Bool
certifyRank a l r = F.mult l r == a && fullRank (fmap (fromInteger :: Integer -> Rational) (F.mult (F.transpose l) l)) && fullRank (fmap (fromInteger :: Integer -> Rational) (F.mult r (F.transpose r)))

-- | Certify the exact rank of a tensor flattening through integer factors.
--
-- >>> let tensor = F.ident @[2, 2, 2] :: F.Array '[2, 2, 2] Integer
-- >>> let left = F.ident @[2, 2]
-- >>> let right = F.array @[2, 4] [1, 0, 0, 0, 0, 0, 0, 1]
-- >>> certifyCutRank [0] tensor left right
-- True
-- >>> certifyCutRank [0] tensor left (F.konst @[2, 4] zero)
-- False
certifyCutRank :: forall m n r s. (KnownNat m, KnownNat n, KnownNat r, S.KnownNats s, S.KnownNats '[m, n], S.KnownNats '[m, r], S.KnownNats '[r, n]) => [Int] -> F.Array s Integer -> F.Array '[m, r] Integer -> F.Array '[r, n] Integer -> Bool
certifyCutRank axes tensor left right = maybe False (\matrix -> certifyRank matrix left right) (flattenCut @m @n axes tensor)

-- | Geometric mean of two finite cut-rank observations.
--
-- >>> geometricMeanRank 3 3
-- 3.0
geometricMeanRank :: Int -> Int -> Double
geometricMeanRank a b = sqrt (fromIntegral a * fromIntegral b)
