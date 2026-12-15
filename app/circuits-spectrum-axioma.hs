{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | Exact deterministic witnesses for spectral tensor operations.
module Main (main) where

import Circuit.Spectrum
import Data.List.NonEmpty (NonEmpty (..))
import Harpie.Fixed qualified as F
import NumHask.Prelude
import NumHask.Space.Point (Point (..))
import System.Exit (exitFailure)

data Check = Check String Bool

tensor :: F.Array '[2, 2] Int
tensor = F.array [1, 2, 3, 4]

scaleArray :: F.Array '[2, 2] Int
scaleArray = F.array [2, 0, 0, 2]

swapArray :: F.Array '[2, 2] Int
swapArray = F.array [0, 1, 1, 0]

maps :: LocalMaps '[2, 2] '[2, 2] Int
maps = matArray scaleArray :& matArray swapArray :& NoMaps

expectedRestriction :: F.Array '[2, 2] Int
expectedRestriction = F.array [4, 2, 8, 6]

fusedRestriction :: F.Array '[2, 2] Int
fusedRestriction = F.transpose $ contract (F.Dims @'[1]) (F.Dims @'[1]) swapArray scaled
  where
    scaled = contract (F.Dims @'[1]) (F.Dims @'[0]) scaleArray tensor

placedExample :: Placed '[2, 2] Int
placedExample = Placed (F.array [Point 0 0, Point 1 1]) tensor

pairCompression :: Compression '[2, 2] Int
pairCompression = Compression (F.array [3, 0, 0, 5]) (term0 :| [term1])
  where
    embed0 = matArray (F.array @'[2, 1] [1, 0])
    embed1 = matArray (F.array @'[2, 1] [0, 1])
    term0 = CompressionTerm (Restricted (embed0 :& embed0 :& NoMaps) (F.array @'[1, 1] [3])) 0
    term1 = CompressionTerm (Restricted (embed1 :& embed1 :& NoMaps) (F.array @'[1, 1] [5])) 0

triangle :: Wire
triangle = Wire (Point 0 0 :| [Point 0.5 (sqrt 3 / 2), Point 1 0]) 2

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

checks :: [Check]
checks =
  [ Check "independent Mat restriction agrees with fused Harpie evaluation" (restrict maps tensor == expectedRestriction && fusedRestriction == expectedRestriction),
    Check "identity local maps preserve the tensor" (restrict (identityMap :& identityMap :& NoMaps) tensor == tensor),
    Check "placed restriction retains sites and restricts the tensor" (case restrictPlaced maps placedExample of Placed sites a -> sites == placedSites placedExample && a == expectedRestriction),
    Check "tensor product places entries independently" (toList (tensorProduct (F.array @'[2] [2, 3] :: F.Array '[2] Int) (F.array @'[2] [5, 7] :: F.Array '[2] Int)) == [10, 14, 15, 21]),
    Check "direct sum creates separate local blocks" (directSum (F.ident @[2, 2]) (F.array @[1, 1] [7] :: F.Array '[1, 1] Int) == F.array [1, 0, 0, 0, 1, 0, 0, 0, 7]),
    Check "ordinary sum is entrywise" (ordinarySum tensor tensor == fmap (2 *) tensor),
    Check "contraction sums the shared index" (F.fromScalar (contract (F.Dims @'[0]) (F.Dims @'[0]) (F.array @'[2] [2, 3] :: F.Array '[2] Int) (F.array @'[2] [5, 7] :: F.Array '[2] Int)) == 31),
    Check "regrouping and flattening preserve the scheduled entries" (toList (flatten (regroup (F.Dims @'[1, 0]) tensor) :: F.Array '[4] Int) == [1, 3, 2, 4]),
    Check "restricted supply terms reconstruct their demand exactly" (certifyCompression pairCompression && reconstruct pairCompression == F.array [3, 0, 0, 5]),
    Check "compression certification detects a changed demand" (not (certifyCompression (pairCompression {compressionDemand = F.array [3, 0, 0, 6]}))),
    Check "compression bound prices the direct-sum overhead" (near (compressionBound (Point 0 0 :| [Point 2 0]) pairCompression) 2),
    Check "full rank rejects a singular matrix" (fullRank (F.ident @[2, 2] :: F.Array '[2, 2] Rational) && not (fullRank (F.konst @[2, 2] one :: F.Array '[2, 2] Rational))),
    Check "rank certificate accepts exact factors and rejects wrong factors" (certifyRank (F.ident @[2, 2]) (F.ident @[2, 2]) (F.ident @[2, 2]) && not (certifyRank (F.ident @[2, 2]) (F.ident @[2, 2]) (F.konst @[2, 2] zero))),
    Check "direct-sum rank mean is three rather than two sqrt two" (near (geometricMeanRank 3 3) 3 && not (near 3 (2 * sqrt 2))),
    Check "triangle wire price is three halves" (near (wirePrice triangle) 1.5),
    Check "independent wire prices add" (near (networkPrice [triangle, Wire (Point 0 0 :| [Point 1 0]) 4]) 3.5),
    Check "power normalization recovers the per-power bound" (near (normalizedPrice (wireBound 4 triangle)) 1.5 && near (normalizedPrice (networkBound 3 [triangle])) 1.5)
  ]

main :: IO ()
main = do
  results <- traverse (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name) >> pure ok) checks
  if and results
    then putStrLn "circuits-spectrum witnesses passed"
    else putStrLn "circuits-spectrum witnesses failed" >> exitFailure
