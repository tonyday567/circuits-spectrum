{-# LANGUAGE RebindableSyntax #-}

-- | Exact restriction-and-sum compressions and their spectral price bounds.
module NumHask.ATG.Compression
  ( Restricted (..),
    CompressionTerm (..),
    Compression (..),
    reconstruct,
    certifyCompression,
    compressionBound,
  )
where

import Data.List.NonEmpty (NonEmpty (..))
import NumHask.ATG.Planar (placementWidth)
import NumHask.ATG.Spectral (smoothMaximum)
import NumHask.ATG.Tensor (LocalMaps, restrict)
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import NumHask.Space.Point (Point)

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> :set -XTypeApplications
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Array.Fixed qualified as F
-- >>> import NumHask.Prelude
-- >>> import NumHask.Space.Point (Point (..))
-- >>> import NumHask.ATG.Compression
-- >>> import NumHask.ATG.Tensor (LocalMaps (..))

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

evaluateTerm :: (Additive a, Multiplicative a) => CompressionTerm s a -> F.Array s a
evaluateTerm (CompressionTerm (Restricted maps supply) _) = restrict maps supply

-- | Evaluate the restricted terms and add them entrywise.
reconstruct :: (S.KnownNats s, Additive a, Multiplicative a) => Compression s a -> F.Array s a
reconstruct (Compression _ (term :| terms)) = foldl (F.zipWith (+)) (evaluateTerm term) (evaluateTerm <$> terms)

-- | Check exact demand reconstruction.
--
-- >>> let embed0 = (F.array @'[2, 1] [1, 0] :: F.Array '[2, 1] Int)
-- >>> let embed1 = (F.array @'[2, 1] [0, 1] :: F.Array '[2, 1] Int)
-- >>> let term0 = CompressionTerm (Restricted (embed0 :& embed0 :& NoMaps) (F.array @'[1, 1] [3])) 0
-- >>> let term1 = CompressionTerm (Restricted (embed1 :& embed1 :& NoMaps) (F.array @'[1, 1] [5])) 0
-- >>> let compression = Compression (F.array [3, 0, 0, 5]) (term0 :| [term1])
-- >>> certifyCompression compression
-- True
-- >>> certifyCompression (compression {compressionDemand = F.array [3, 0, 0, 6]})
-- False
certifyCompression :: (S.KnownNats s, Eq a, Additive a, Multiplicative a) => Compression s a -> Bool
certifyCompression compression = compressionDemand compression == reconstruct compression

-- | Bound a sum of restricted terms by the smooth maximum of their prices.
--
-- The term prices must bound the same compatible spectral system at the given placement.
--
-- >>> let embed0 = (F.array @'[2, 1] [1, 0] :: F.Array '[2, 1] Int)
-- >>> let embed1 = (F.array @'[2, 1] [0, 1] :: F.Array '[2, 1] Int)
-- >>> let term0 = CompressionTerm (Restricted (embed0 :& embed0 :& NoMaps) (F.array @'[1, 1] [3])) 0
-- >>> let term1 = CompressionTerm (Restricted (embed1 :& embed1 :& NoMaps) (F.array @'[1, 1] [5])) 0
-- >>> let compression = Compression (F.array [3, 0, 0, 5]) (term0 :| [term1])
-- >>> compressionBound (Point 0 0 :| [Point 2 0]) compression
-- Just 2.0
-- >>> compressionBound (Point 0 0 :| []) compression
-- Nothing
compressionBound :: forall s a. (S.KnownNats s, Eq a, Additive a, Multiplicative a) => NonEmpty (Point Double) -> Compression s a -> Maybe Double
compressionBound sites compression@(Compression _ terms)
  | length sites /= S.rankOf @s || not (certifyCompression compression) = Nothing
  | otherwise = smoothMaximum (placementWidth sites) (termPrice <$> terms)
