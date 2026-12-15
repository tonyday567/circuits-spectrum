{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Placed tensors and wire-network prices.
module Circuit.Spectrum.Price
  ( Placed (..),
    restrictPlaced,
    Wire (..),
    wirePrice,
    networkPrice,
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
