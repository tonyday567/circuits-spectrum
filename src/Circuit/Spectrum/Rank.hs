{-# LANGUAGE RebindableSyntax #-}

-- | Finite rank observations with independent exact factorization certificates.
module Circuit.Spectrum.Rank
  ( fullRank,
    certifyRank,
    geometricMeanRank,
  )
where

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
-- >>> import Circuit.Spectrum.Rank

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

-- | Geometric mean of two finite cut-rank observations.
--
-- >>> geometricMeanRank 3 3
-- 3.0
geometricMeanRank :: Int -> Int -> Double
geometricMeanRank a b = sqrt (fromIntegral a * fromIntegral b)
