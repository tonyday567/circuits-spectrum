{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | Exact deterministic witnesses for spectral tensor operations.
module Main (main) where

import Circuit.Spectrum
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (isNothing)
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
maps = scaleArray :& swapArray :& NoMaps

expectedRestriction :: F.Array '[2, 2] Int
expectedRestriction = F.array [4, 2, 8, 6]

fusedRestriction :: F.Array '[2, 2] Int
fusedRestriction = F.transpose $ F.prod (F.Dims @'[1]) (F.Dims @'[1]) sum (*) swapArray scaled
  where
    scaled = F.prod (F.Dims @'[1]) (F.Dims @'[0]) sum (*) scaleArray tensor

placedExample :: Placed '[2, 2] Int
placedExample = Placed (F.array [Point 0 0, Point 1 1]) tensor

pairCompression :: Compression '[2, 2] Int
pairCompression = Compression (F.array [3, 0, 0, 5]) (term0 :| [term1])
  where
    embed0 = F.array @'[2, 1] [1, 0]
    embed1 = F.array @'[2, 1] [0, 1]
    term0 = CompressionTerm (Restricted (embed0 :& embed0 :& NoMaps) (F.array @'[1, 1] [3])) 0
    term1 = CompressionTerm (Restricted (embed1 :& embed1 :& NoMaps) (F.array @'[1, 1] [5])) 0

triangle :: Wire
triangle = Wire (Point 0 0 :| [Point 0.5 (sqrt 3 / 2), Point 1 0]) 2

measurementProfile :: Profile
measurementProfile = Profile (Window 1 3 one :| [])

uniformWeights :: Triple Double
uniformWeights = Triple (1 / 3) (1 / 3) (1 / 3)

wTensor :: F.Array '[2, 2, 2] Int
wTensor = F.array [0, 0, 0, 1, 0, 1, 1, 0]

intervalPolytope :: MomentPolytope Double
intervalPolytope = MomentPolytope (Marginals (Triple [1, 0] [1] [1]) :| [Marginals (Triple [0, 1] [1] [1])]) facets
  where
    facets =
      [ Halfspace (Marginals (Triple [-1, 0] [0] [0])) 0,
        Halfspace (Marginals (Triple [1, 0] [0] [0])) 1
      ]

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

checks :: [Check]
checks =
  [ Check "independent local restriction agrees with fused Harpie evaluation" (restrict maps tensor == expectedRestriction && fusedRestriction == expectedRestriction),
    Check "identity local maps preserve the tensor" (restrict (F.ident :& F.ident :& NoMaps) tensor == tensor),
    Check "placed restriction retains sites and restricts the tensor" (case restrictPlaced maps placedExample of Placed sites a -> sites == placedSites placedExample && a == expectedRestriction),
    Check "direct sum creates separate local blocks" (directSum (F.ident @[2, 2]) (F.array @[1, 1] [7] :: F.Array '[1, 1] Int) == F.array [1, 0, 0, 0, 1, 0, 0, 0, 7]),
    Check "restricted supply terms reconstruct their demand exactly" (certifyCompression pairCompression && reconstruct pairCompression == F.array [3, 0, 0, 5]),
    Check "compression certification detects a changed demand" (not (certifyCompression (pairCompression {compressionDemand = F.array [3, 0, 0, 6]}))),
    Check "compression bound prices the direct-sum overhead" (near (compressionBound (Point 0 0 :| [Point 2 0]) pairCompression) 2),
    Check "full rank rejects a singular matrix" (fullRank (F.ident @[2, 2] :: F.Array '[2, 2] Rational) && not (fullRank (F.konst @[2, 2] one :: F.Array '[2, 2] Rational))),
    Check "rank certificate accepts exact factors and rejects wrong factors" (certifyRank (F.ident @[2, 2]) (F.ident @[2, 2]) (F.ident @[2, 2]) && not (certifyRank (F.ident @[2, 2]) (F.ident @[2, 2]) (F.konst @[2, 2] zero))),
    Check "direct-sum rank mean is three rather than two sqrt two" (near (geometricMeanRank 3 3) 3 && not (near 3 (2 * sqrt 2))),
    Check "triangle wire price is three halves" (near (wirePrice triangle) 1.5),
    Check "independent wire prices add" (near (networkPrice [triangle, Wire (Point 0 0 :| [Point 1 0]) 4]) 3.5),
    Check "profile mass integrates reading order against dR" (profileMass measurementProfile == 2 / 3),
    Check "scalar contact detects the shifted overlap and misses other primes" (scalarContact 2 measurementProfile == 1 / 6 && scalarContact 3 measurementProfile == zero),
    Check "isolated pivots attain exact first and second layer bounds" (firstPivot 4 4 == 2 && secondPivot 4 1 4 == one),
    Check "height offset combines both kernels with finite scalar contact" (near (heightOffset (0.5772156649015329 + log (2 * pi)) [2] measurementProfile) (-0.21303095417660312)),
    Check "marginal polytope validates weights normalization and facets" (validMomentPolytope 1e-12 (Triple 1 0 0) intervalPolytope && supportFunction (Marginals (Triple [1, 0] [0] [0])) intervalPolytope == 1),
    Check "W fixed support reaches the binary entropy value" (case fixedSupportEntropy uniformWeights wTensor of Just result -> near (entropyValue (supportResult result)) (logBase 2 3 - 2 / 3) && supportClaim result == FixedBasisUpperBound && entropyGap (supportResult result) < 1e-5; Nothing -> False),
    Check "tight W support carries the Strassen value tag" (case tightStrassenEntropy TightBasis uniformWeights wTensor of Just result -> near (entropyValue (supportResult result)) (logBase 2 3 - 2 / 3) && supportClaim result == TightStrassenValue; Nothing -> False),
    Check "quantum entropy uses the supplied moment polytope" (case supportPolytope wTensor of Just polytope -> validMomentPolytope 1e-12 uniformWeights polytope && near (entropyValue (quantumResult (quantumEntropy uniformWeights polytope))) (logBase 2 3 - 2 / 3); Nothing -> False),
    Check "prime factorization and scalar scaling satisfy the product formula" (primeExponents 360 == [(2, 3), (3, 2), (5, 1)] && case scalarLocals 360 of Just locals -> near (scalarProductSum locals) 0 && near (scalarProductSum (scaleScalarLocals 2.5 locals)) 0; Nothing -> False),
    Check "diagonal adelic gap grows and respects its height bound" (case (diagonalAdelic 2 1 1, diagonalAdelic 2 5 1) of (Just small, Just large) -> near (diagonalLocalLog small) (log 1.5) && diagonalGap large > diagonalGap small && diagonalGap large <= diagonalHeightBound large && isNothing (diagonalAdelic 4 1 1) && isNothing (scalarLocals 0); _ -> False),
    Check "restriction screening detects obstructions in both directions" (pairClassification (screenPair 1e-9 [FunctionalPair "first weight" (\(Triple a _ _) -> a) (const 0.5)] [Triple 1 0 0, Triple 0 1 0]) == Incomparable),
    Check "rational simplex and crossing refinement preserve the sign bracket" (elem (Triple 0 (1 / 2) (1 / 2)) (simplexWeights 2) && let pair = FunctionalPair "first weight" (\(Triple a _ _) -> a) (const 0.5); (left, right) = refineCrossing 8 pair (Triple 1 0 0) (Triple 0 1 0) in functionalDifference pair left * functionalDifference pair right <= 0 && sum (fmap abs (liftA2 (-) right left)) < 0.01)
  ]

main :: IO ()
main = do
  results <- traverse (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name) >> pure ok) checks
  if and results
    then putStrLn "circuits-spectrum witnesses passed"
    else putStrLn "circuits-spectrum witnesses failed" >> exitFailure
