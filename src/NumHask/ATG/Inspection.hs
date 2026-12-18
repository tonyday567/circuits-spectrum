{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Bitwise inspection, repeated station blocks and parity tests.
module NumHask.ATG.Inspection
  ( InspectionShape,
    inspectionTensor,
    inspectionCost,
    inspectionSaving,
    midpointSaving,
    tensorPowerNetSaving,
    stationBlock,
    paritySource,
    parityMap,
    parityTensor,
  )
where

import GHC.TypeNats (KnownNat)
import GHC.TypeNats qualified as TN
import NumHask.ATG.Tensor (LocalMaps (..), restrict, tensorProduct)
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
-- >>> import NumHask.Array.Shape qualified as S
-- >>> import NumHask.Prelude
-- >>> import NumHask.ATG.Inspection

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

type family InspectionStations n where
  InspectionStations 0 = '[]
  InspectionStations n = 2 ': InspectionStations (n TN.- 1)

-- | Endpoint dimensions carry @n@ bits and one data label; every station carries one bit.
type InspectionShape n d0 = (2 TN.^ n TN.* d0) ': (2 TN.^ n TN.* d0) ': InspectionStations n

-- | The product of @n@ three-reader bits and one direct data wire.
--
-- >>> F.index (inspectionTensor @2 @1 @Int) (S.UnsafeFins [1,1,1,0])
-- 1
-- >>> F.index (inspectionTensor @2 @1 @Int) (S.UnsafeFins [1,1,0,1])
-- 0
inspectionTensor :: forall n d0 a. (KnownNat d0, S.KnownNats (InspectionShape n d0), Additive a, Multiplicative a) => F.Array (InspectionShape n d0) a
inspectionTensor = F.tabulate entry
  where
    dataDimension = S.valueOf @d0
    entry indices = case S.fromFins indices of
      left : right : stations ->
        let (leftBits, leftData) = left `P.quotRem` dataDimension
            (rightBits, rightData) = right `P.quotRem` dataDimension
            stationMatches = and (zipWith (\station position -> station == (leftBits `P.quot` (2 P.^ position)) `P.rem` 2) stations positions)
            positions = [0 ..] :: [Int]
         in bool zero one (leftData == rightData && leftBits == rightBits && stationMatches)
      _ -> error "inspectionTensor: expected two endpoint indices"

-- | Unit-equilateral inspection cost @3n/2 + log2 d0@.
--
-- >>> inspectionCost 4 16
-- Just 10.0
inspectionCost :: Int -> Int -> Maybe Double
inspectionCost inspected dataDimension
  | inspected < 0 || dataDimension <= 0 || not (finite result) = Nothing
  | otherwise = Just result
  where
    result = 1.5 * fromIntegral inspected + logBase 2 (fromIntegral dataDimension)

-- | Saving from replacing @k@ inspected bits by straight binary wires.
inspectionSaving :: Int -> Maybe Double
inspectionSaving replaced
  | replaced < 0 = Nothing
  | otherwise = Just (fromIntegral replaced / 2)

-- | Midpoint detour saving @sqrt(1+h^2)-1@.
--
-- >>> let Just saving = midpointSaving 0.5
-- >>> saving >= 0.25 / 3 && saving < 0.25 / 2
-- True
midpointSaving :: Double -> Maybe Double
midpointSaving height
  | not (finite height) || height < 0 || not (finite result) = Nothing
  | otherwise = Just result
  where
    result = sqrt (1 + height * height) - 1

-- | Net saving after tensor copies and a @12U^3@ overhead, using
-- @floor(U^a) U^-7 - 12U^3@.
--
-- >>> fmap (< 0) (tensorPowerNetSaving 100 10)
-- Just True
-- >>> fmap (> 0) (tensorPowerNetSaving 100 11)
-- Just True
tensorPowerNetSaving :: Double -> Double -> Maybe Double
tensorPowerNetSaving parameter powerExponent
  | not (all finite [parameter, powerExponent]) || parameter <= 0 || powerExponent <= 0 = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    copies = fromIntegral (P.floor (parameter ** powerExponent) :: Integer)
    result = copies * parameter ** (-7) - 12 * parameter ** 3

-- | The repeated station block @I_r tensor B@.
stationBlock :: forall r n a. (S.KnownNats '[r, r], S.KnownNats '[n, n], S.KnownNats '[r TN.* n, r TN.* n], Additive a, Multiplicative a) => F.Array '[n, n] a -> F.Array '[r TN.* n, r TN.* n] a
stationBlock matrix = tensorProduct @'[r, r] F.ident matrix

-- | A shared bit @p@ at three sites and an endpoint-only bit @b@.
paritySource :: F.Array '[4, 4, 2] Int
paritySource = F.tabulate entry
  where
    entry indices = case S.fromFins indices of
      [left, right, station] ->
        let (leftParity, leftBit) = left `P.quotRem` 2
            (rightParity, rightBit) = right `P.quotRem` 2
         in bool 0 1 (leftParity == rightParity && rightParity == station && leftBit == rightBit)
      _ -> error "paritySource: expected three indices"

-- | The invertible relabelling @(p,b) ↦ (b,p xor b)@ used independently at both endpoints.
--
-- >>> F.mult parityMap (F.mult parityMap parityMap) == F.ident
-- True
parityMap :: F.Array '[4, 4] Int
parityMap = F.tabulate entry
  where
    entry indices = case S.fromFins indices of
      [row, column] ->
        let (bit, parity) = row `P.quotRem` 2
            (oldParity, oldBit) = column `P.quotRem` 2
         in bool 0 1 (oldBit == bit && parity == (oldParity + oldBit) `P.rem` 2)
      _ -> error "parityMap: expected a matrix index"

-- | The parity-output tensor obtained by invertible local relabelling.
-- Its unit-equilateral price is @3/2+1 = 5/2@.
parityTensor :: F.Array '[4, 4, 2] Int
parityTensor = restrict (parityMap :& parityMap :& F.ident :& NoMaps) paritySource
