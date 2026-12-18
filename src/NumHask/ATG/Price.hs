{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Placed tensors and wire-network prices.
module NumHask.ATG.Price
  ( Placed (..),
    restrictPlaced,
    Wire,
    wire,
    wireSites,
    wireDimension,
    wirePrice,
    networkPrice,
  )
where

import Data.List.NonEmpty (NonEmpty)
import NumHask.ATG.Planar (placementWidth, validPlacement)
import NumHask.ATG.Tensor (LocalMaps, restrict)
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import NumHask.Space.Point (Point)

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Prelude
-- >>> import NumHask.Space.Point (Point (..))
-- >>> import NumHask.ATG.Price

-- | A tensor with one planar point for each site.
data Placed s a = Placed
  { placedSites :: F.Array '[S.Eval (S.Rank s)] (Point Double),
    placedTensor :: F.Array s a
  }
  deriving (Eq)

-- | Restrict every tensor site while retaining its placement.
restrictPlaced :: (S.Eval (S.Rank s) ~ S.Eval (S.Rank t), Additive a, Multiplicative a) => LocalMaps s t a -> Placed s a -> Placed t a
restrictPlaced maps (Placed sites a) = Placed sites (restrict maps a)

-- | A shared finite label on a nonempty set of sites.
data Wire = Wire
  { wireSites :: NonEmpty (Point Double),
    wireDimension :: Int
  }
  deriving (Eq, Show)

-- | Construct a wire with a positive label dimension.
--
-- >>> wire (Point 0 0 :| [Point 3 4]) 0
-- Nothing
wire :: NonEmpty (Point Double) -> Int -> Maybe Wire
wire sites dimension
  | dimension <= 0 || not (validPlacement sites) = Nothing
  | otherwise = Just (Wire sites dimension)

-- | Log-base-two wire price: planar mean width times the label dimension's logarithm.
--
-- >>> let Just w = wire (Point 0 0 :| [Point 3 4]) 2
-- >>> wirePrice w
-- 5.0
wirePrice :: Wire -> Double
wirePrice (Wire sites dimension) = placementWidth sites * logBase 2 (fromIntegral dimension)

-- | Sum the prices of independent wires.
networkPrice :: [Wire] -> Double
networkPrice = sum . fmap wirePrice
