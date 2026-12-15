{-# LANGUAGE RebindableSyntax #-}

-- | Exact restriction-and-sum compressions and their spectral price bounds.
module Circuit.Spectrum.Compression
  ( Restricted (..),
    CompressionTerm (..),
    Compression (..),
    reconstruct,
    certifyCompression,
    compressionBound,
  )
where

import Circuit.Spectrum.Tensor (LocalMaps, ordinarySum, restrict)
import Data.List.NonEmpty (NonEmpty (..))
import Harpie.Fixed qualified as F
import Harpie.Shape qualified as S
import NumHask.Prelude
import NumHask.Space.Convex (convexHull, meanWidthPlanar)
import NumHask.Space.Point (Point)

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> :set -XTypeApplications
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import Harpie.Fixed qualified as F
-- >>> import NumHask.Prelude
-- >>> import NumHask.Space.Point (Point (..))
-- >>> import Circuit.Spectrum.Compression
-- >>> import Circuit.Spectrum.Tensor (LocalMaps (..), matArray)

-- | A supply tensor and independent local maps producing a common demand shape.
data Restricted s a where
  Restricted :: (S.KnownNats t) => LocalMaps t s a -> F.Array t a -> Restricted s a

-- | One restricted supply term and an upper bound on its logarithmic spectral price.
data CompressionTerm s a = CompressionTerm
  { termRestriction :: Restricted s a,
    termPrice :: Double
  }

-- | A nonempty exact expansion of a demand tensor.
data Compression s a = Compression
  { compressionDemand :: F.Array s a,
    compressionTerms :: NonEmpty (CompressionTerm s a)
  }

evaluateTerm :: (S.KnownNats s, Eq a, Additive a, Multiplicative a) => CompressionTerm s a -> F.Array s a
evaluateTerm (CompressionTerm (Restricted maps supply) _) = restrict maps supply

-- | Evaluate the restricted terms and add them entrywise.
reconstruct :: (S.KnownNats s, Eq a, Additive a, Multiplicative a) => Compression s a -> F.Array s a
reconstruct (Compression _ (term :| terms)) = foldl ordinarySum (evaluateTerm term) (evaluateTerm <$> terms)

-- | Check exact demand reconstruction.
--
-- >>> let embed0 = matArray (F.array @'[2, 1] [1, 0] :: F.Array '[2, 1] Int)
-- >>> let embed1 = matArray (F.array @'[2, 1] [0, 1] :: F.Array '[2, 1] Int)
-- >>> let term0 = CompressionTerm (Restricted (embed0 :& embed0 :& NoMaps) (F.array @'[1, 1] [3])) 0
-- >>> let term1 = CompressionTerm (Restricted (embed1 :& embed1 :& NoMaps) (F.array @'[1, 1] [5])) 0
-- >>> let compression = Compression (F.array [3, 0, 0, 5]) (term0 :| [term1])
-- >>> certifyCompression compression
-- True
-- >>> certifyCompression (compression {compressionDemand = F.array [3, 0, 0, 6]})
-- False
certifyCompression :: (S.KnownNats s, Eq a, Additive a, Multiplicative a) => Compression s a -> Bool
certifyCompression compression = compressionDemand compression == reconstruct compression

-- | Bound a sum of restricted terms by the largest term price plus the direct-sum overhead.
--
-- The term prices must bound the same compatible spectral system at the given placement.
--
-- >>> let embed0 = matArray (F.array @'[2, 1] [1, 0] :: F.Array '[2, 1] Int)
-- >>> let embed1 = matArray (F.array @'[2, 1] [0, 1] :: F.Array '[2, 1] Int)
-- >>> let term0 = CompressionTerm (Restricted (embed0 :& embed0 :& NoMaps) (F.array @'[1, 1] [3])) 0
-- >>> let term1 = CompressionTerm (Restricted (embed1 :& embed1 :& NoMaps) (F.array @'[1, 1] [5])) 0
-- >>> let compression = Compression (F.array [3, 0, 0, 5]) (term0 :| [term1])
-- >>> compressionBound (Point 0 0 :| [Point 2 0]) compression
-- 2.0
compressionBound :: NonEmpty (Point Double) -> Compression s a -> Double
compressionBound sites (Compression _ terms) = maximum (termPrice <$> terms) + meanWidthPlanar (convexHull sites) * logBase 2 (fromIntegral (length terms))
