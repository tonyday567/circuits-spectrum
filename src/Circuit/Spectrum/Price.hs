{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Placed tensors, wire-network prices and normalized asymptotic bounds.
module Circuit.Spectrum.Price
  ( Placed (..),
    restrictPlaced,
    Wire (..),
    wirePrice,
    networkPrice,
    PriceBound (..),
    wireBound,
    networkBound,
    normalizedPrice,
  )
where

import Circuit.Spectrum.Tensor (LocalMaps, restrict)
import Data.List.NonEmpty (NonEmpty)
import Harpie.Fixed qualified as F
import Harpie.Shape qualified as S
import NumHask.Prelude
import NumHask.Space.Convex (convexHull, meanWidthPlanar)
import NumHask.Space.Point (Point)

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Prelude
-- >>> import NumHask.Space.Point (Point (..))
-- >>> import Circuit.Spectrum.Price

-- | A tensor with one planar point for each site.
data Placed s a = Placed
  { placedSites :: F.Array '[S.Eval (S.Rank s)] (Point Double),
    placedTensor :: F.Array s a
  }
  deriving (Eq)

-- | Restrict every tensor site while retaining its placement.
restrictPlaced :: (S.KnownNats s, S.KnownNats t, S.Eval (S.Rank s) ~ S.Eval (S.Rank t), Eq a, Additive a, Multiplicative a) => LocalMaps s t a -> Placed s a -> Placed t a
restrictPlaced maps (Placed sites a) = Placed sites (restrict maps a)

-- | A shared finite label on a nonempty set of sites.
data Wire = Wire
  { wireSites :: NonEmpty (Point Double),
    wireDimension :: Int
  }
  deriving (Eq, Show)

-- | Log-base-two wire price: planar mean width times the label dimension's logarithm.
--
-- >>> wirePrice (Wire (Point 0 0 :| [Point 3 4]) 2)
-- 5.0
wirePrice :: Wire -> Double
wirePrice (Wire sites dimension) = meanWidthPlanar (convexHull sites) * logBase 2 (fromIntegral dimension)

-- | Sum the prices of independent wires.
networkPrice :: [Wire] -> Double
networkPrice = sum . fmap wirePrice

-- | A finite-power price observation and its upper-bound interpretation.
data PriceBound = PriceBound
  { boundPower :: Int,
    boundPrice :: Double
  }
  deriving (Eq, Show)

-- | Price a wire at a tensor power.
wireBound :: Int -> Wire -> PriceBound
wireBound power wire = PriceBound power (fromIntegral power * wirePrice wire)

-- | Price a network at a tensor power.
networkBound :: Int -> [Wire] -> PriceBound
networkBound power wires = PriceBound power (fromIntegral power * networkPrice wires)

-- | Normalize a finite-power price to its per-power bound.
--
-- >>> normalizedPrice (wireBound 4 (Wire (Point 0 0 :| [Point 3 4]) 2))
-- 5.0
normalizedPrice :: PriceBound -> Double
normalizedPrice (PriceBound power price) = price / fromIntegral power
