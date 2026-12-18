{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE TypeApplications #-}

-- | Exact deterministic witnesses for spectral tensor operations.
module Main (main) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (fromMaybe, isNothing)
import NumHask.ATG
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import NumHask.Space.Point (Point (..))
import Numeric.Natural (Natural)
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
triangle = fromMaybe (error "invalid triangle witness") (wire (Point 0 0 :| [Point 0.5 (sqrt 3 / 2), Point 1 0]) 2)

measurementProfile :: Profile
measurementProfile = fromMaybe (error "invalid measurement profile") (profile (Window 1 3 one :| []))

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

poly2 :: [(Natural, Int)] -> PolyA 2 Int
poly2 = fromMaybe (error "invalid two-term polynomial witness") . fromTermsA

polyP, polyQ, polyLinear :: PolyA 2 Int
polyP = poly2 [(0, 1), (2, 3)]
polyQ = poly2 [(1, 4), (2, -3)]
polyLinear = poly2 [(0, 1), (1, 1)]

interpolationPoints :: F.Array '[3] Rational
interpolationPoints = F.array [0, 1, -1]

interpolationBasis :: F.Array '[3] (PolyA 3 Rational)
interpolationBasis = fromMaybe (error "invalid interpolation points") (lagrangeBasisA interpolationPoints)

evaluationMap :: F.Array '[2, 3] Rational
evaluationMap = F.array [evaluateA (monomialA degree one) point | degree <- [0, 1], point <- toList interpolationPoints]

interpolationMap :: F.Array '[3, 3] Rational
interpolationMap = F.array [coefficientA basisPolynomial degree | degree <- [0, 1, 2], basisPolynomial <- toList interpolationBasis]

interpolationAddition :: F.Array '[2, 2, 3] Rational
interpolationAddition = restrict (evaluationMap :& evaluationMap :& interpolationMap :& NoMaps) sharedLabel

additionTensor :: F.Array '[2, 2, 3] Rational
additionTensor = F.array [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]

impostor :: TwoError '[4, 4]
impostor = fromMaybe (error "invalid two-error impostor") (rankOneImpostor @4 3)

expectedImpostor :: F.Array '[4, 4] Rational
expectedImpostor = F.expand (*) (F.array @'[4] [1, 8, 64, 512]) (F.array @'[4] [1, 1 / 8, 1 / 64, 1 / 512])

modTwoTarget, modTwoApproximation :: F.Array '[3, 3] Rational
modTwoTarget = F.ident
modTwoApproximation = F.array [1, 2, 0, 0, 1, 2, 0, 0, 1]

near :: Double -> Double -> Bool
near x y = abs (x - y) < 1e-10

largeDimension :: Integer
largeDimension = 1099511627776

sliceWitness :: Maybe SliceRankBound
sliceWitness = sliceRankBound largeDimension (1 / 18)

conjugateWitness :: Maybe (TwoError '[1])
conjugateWitness = conjugateTransfer 1 3 0.5 (F.array [1]) (F.array [4]) (F.array [15 / 2]) (F.array [1 / 4]) (F.array [1 / 4])

encodedWitness :: Maybe (EncodedDiagonal 2)
encodedWitness = encodedDiagonal

heightExample :: [Rational]
heightExample = [6 / 7, 9 / 7, 12 / 7]

choiceWitness :: PlacewiseChoice
choiceWitness = PlacewiseChoice 1 1.5 3 (-3) 30 30 (1 :| [2])

stationB, stationC :: F.Array '[2, 2] Int
stationB = F.array [1, 1, 0, 1]
stationC = F.array [1, 0, 1, 1]

applicationChoice :: PositionChoice
applicationChoice = fromMaybe (error "invalid position choice") (positionChoice 100)

applicationAbc :: AbcTriple
applicationAbc = fromMaybe (error "invalid application abc triple") (abcTriple 3 125 128)

maskedValueTerms :: [((Integer, Integer, Integer), [Integer])]
maskedValueTerms = appendOutput (\(u, v, _) -> u + 2 * v) (valueTensor inputs [\(u, _, _) -> u, \(_, v, b) -> if v == b then 0 else 1])
  where
    inputs = [(u, v, b) | u <- [0, 1], v <- [0, 1], b <- [0, 1]]

lineOrbitMultiple :: Bivariate
lineOrbitMultiple = fromMaybe (error "invalid line-orbit multiple") (bivariate [((1, 1), 1), ((2, 0), -2), ((0, 1), 1), ((1, 0), -2)])

lineOrbitNonMultiple :: Bivariate
lineOrbitNonMultiple = fromMaybe (error "invalid line-orbit witness") (bivariate [((1, 0), 1), ((0, 0), 1)])

checks :: [Check]
checks =
  [ Check "independent local restriction agrees with fused NumHask.Array evaluation" (restrict maps tensor == expectedRestriction && fusedRestriction == expectedRestriction),
    Check "identity local maps preserve the tensor" (restrict (F.ident :& F.ident :& NoMaps) tensor == tensor),
    Check "placed restriction retains sites and restricts the tensor" (case restrictPlaced maps placedExample of Placed sites a -> sites == placedSites placedExample && a == expectedRestriction),
    Check "direct sum creates separate local blocks" (directSum (F.ident @[2, 2]) (F.array @[1, 1] [7] :: F.Array '[1, 1] Int) == F.array [1, 0, 0, 0, 1, 0, 0, 0, 7]),
    Check "shared labels multiply dimensions and tensor powers group copies locally" (let binary = sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Int; ternary = sharedLabel @[3, 3, 3] :: F.Array '[3, 3, 3] Int in tensorProduct binary ternary == sharedLabel @[6, 6, 6] && tensorPower @2 binary == sharedLabel @[4, 4, 4] && tensorPower @0 binary == F.array @[1, 1, 1] [1]),
    Check "diagonal flattening has exact rank two and valid Frobenius norms" (let diagonalTensor = sharedLabel @[2, 2, 2] :: F.Array '[2, 2, 2] Integer; left = F.ident @[2, 2]; right = F.array @[2, 4] [1, 0, 0, 0, 0, 0, 0, 1] in certifyCutRank [0] diagonalTensor left right && flattenCut @3 @4 [0] diagonalTensor == Nothing && flattenCut @2 @4 [0, 0] diagonalTensor == Nothing && frobeniusSquared diagonalTensor == 2 && frobeniusNorm (F.array @'[2] [3, 4] :: F.Array '[2] Double) == 5),
    Check "restricted supply terms reconstruct their demand exactly" (certifyCompression pairCompression && reconstruct pairCompression == F.array [3, 0, 0, 5]),
    Check "compression certification detects a changed demand" (not (certifyCompression (pairCompression {compressionDemand = F.array [3, 0, 0, 6]}))),
    Check "compression bound prices certified direct-sum overhead at the right arity" (compressionBound (Point 0 0 :| [Point 2 0]) pairCompression == Just 2 && compressionBound (Point 0 0 :| []) pairCompression == Nothing && compressionBound (Point 0 0 :| [Point 2 0]) (pairCompression {compressionDemand = F.array [3, 0, 0, 6]}) == Nothing),
    Check "full rank rejects a singular matrix" (fullRank (F.ident @[2, 2] :: F.Array '[2, 2] Rational) && not (fullRank (F.konst @[2, 2] one :: F.Array '[2, 2] Rational))),
    Check "rank certificate accepts exact factors and rejects wrong factors" (certifyRank (F.ident @[2, 2]) (F.ident @[2, 2]) (F.ident @[2, 2]) && not (certifyRank (F.ident @[2, 2]) (F.ident @[2, 2]) (F.konst @[2, 2] zero))),
    Check "direct-sum rank mean is three rather than two sqrt two" (near (geometricMeanRank 3 3) 3 && not (near 3 (2 * sqrt 2))),
    Check "triangle wire price is three halves" (near (wirePrice triangle) 1.5),
    Check "independent wire prices add and dimensions are positive" (near (networkPrice [triangle, fromMaybe (error "invalid unit wire") (wire (Point 0 0 :| [Point 1 0]) 4)]) 3.5 && wire (Point 0 0 :| [Point 1 0]) 0 == Nothing),
    Check "profile mass integrates reading order against dR" (profileMass measurementProfile == 2 / 3),
    Check "scalar contact detects shifted overlap and rejects nonprimes" (scalarContact 2 measurementProfile == Just (1 / 6) && scalarContact 3 measurementProfile == Just zero && scalarContact 1 measurementProfile == Nothing && profile (Window 1 2 1 :| [Window 1 2 1]) == Nothing),
    Check "isolated pivots attain exact first and second layer bounds" (firstPivot 4 4 == 2 && secondPivot 4 1 4 == one),
    Check "height offset combines both kernels with finite scalar contact" (fmap (near (-0.21303095417660312)) (heightOffset (0.5772156649015329 + log (2 * pi)) [2] measurementProfile) == Just True),
    Check "marginal polytope validates weights normalization and facets" (validMomentPolytope 1e-12 (Triple 1 0 0) intervalPolytope && supportFunction (Marginals (Triple [1, 0] [0] [0])) intervalPolytope == 1),
    Check "W fixed support reaches the binary entropy value" (case fixedSupportEntropy uniformWeights wTensor of Just result -> near (entropyValue (supportResult result)) (logBase 2 3 - 2 / 3) && supportClaim result == FixedBasisApproximation && entropyGap (supportResult result) < 1e-5; Nothing -> False),
    Check "tight W support carries the approximation tag" (case tightStrassenEntropy TightBasis uniformWeights wTensor of Just result -> near (entropyValue (supportResult result)) (logBase 2 3 - 2 / 3) && supportClaim result == TightBasisApproximation; Nothing -> False),
    Check "quantum entropy uses the supplied moment polytope" (case supportPolytope wTensor of Just polytope -> validMomentPolytope 1e-12 uniformWeights polytope && near (entropyValue (quantumResult (quantumEntropy uniformWeights polytope))) (logBase 2 3 - 2 / 3); Nothing -> False),
    Check "prime factorization and scalar scaling satisfy the product formula" (primeExponents 360 == [(2, 3), (3, 2), (5, 1)] && case scalarLocals 360 of Just locals -> near (scalarProductSum locals) 0 && near (scalarProductSum (scaleScalarLocals 2.5 locals)) 0; Nothing -> False),
    Check "diagonal adelic gap grows and respects its height bound" (case (diagonalAdelic 2 1 1, diagonalAdelic 2 5 1) of (Just small, Just large) -> near (diagonalLocalLog small) (log 1.5) && diagonalGap large > diagonalGap small && diagonalGap large <= diagonalHeightBound large && isNothing (diagonalAdelic 4 1 1) && isNothing (scalarLocals 0); _ -> False),
    Check "abc radicals count each prime once" (radical 360 == Just 30 && radical 12 == Just 6 && radical 0 == Nothing),
    Check "the Reyssat triple has its exact radical and independent quality" (case abcTriple 2 6436341 6436343 of Just triple -> abcRadical triple == 15042 && near (abcQuality triple) 1.6299116841270482; Nothing -> False),
    Check "abc validation rejects noncoprime and nonsum inputs" (isNothing (abcTriple 2 4 6) && isNothing (abcTriple 1 2 4)),
    Check "effective abc thresholds retain the exact symbolic tower" (effectiveThreshold 1 == Just (Tower 6 2000000000000000) && effectiveThreshold (1 / 3) == Just (Tower 6 4000000000000000) && isNothing (effectiveThreshold 0)),
    Check "free exponentials normalize sums products and zero exactly" (let x = generator 'x'; y = generator 'y' in exponential (x + y) == exponential x * exponential y && exponential (x - x) == one && exponential x * exponential (negate x) == one),
    Check "free exponential arithmetic combines ring terms and generator powers" (let x = generator 'x'; y = generator 'y' in x * y + y * x == 2 * x * y && freeTerms (x * x) == [ExpTerm 1 [('x', 2)] Nothing]),
    Check "the free ring keeps Terza's quotient relations nonzero" (let p = generator "pi"; i = generator "i" in i * i + one /= zero && exponential (i * p) + one /= zero),
    Check "NumHask evaluation interprets the initial exponential tower" (let e = exponential (one :: FreeExp Char) in near (evalExp (const 0) e) 2.718281828459045 && near (evalExp (const 0) (exponential e)) 15.154262241479262),
    Check "PolyA normalizes ordered terms and rejects insufficient capacity" (termsA polyP == [(0, 1), (2, 3)] && degreeA polyP == Just 2 && coefficientA polyP 1 == 0 && isNothing (fromTermsA [(0, 1), (1, 1)] :: Maybe (PolyA 1 Int))),
    Check "PolyA ordered addition removes cancellations and negatives" (termsA (addA polyP polyQ) == [(0, 1), (1, 4)] && termsA (addA polyP (negateA polyP)) == []),
    Check "PolyA convolution and differentiation retain exact coefficients" (termsA (multiplyA polyLinear polyLinear) == [(0, 1), (1, 2), (2, 1)] && termsA (derivativeA (multiplyA polyLinear polyLinear)) == [(0, 2), (1, 2)]),
    Check "PolyA zero one and zero-capacity multiplication are canonical" (termsA (zeroA :: PolyA 0 Int) == [] && degreeA (zeroA :: PolyA 0 Int) == Nothing && termsA (oneA :: PolyA 1 Int) == [(0, 1)] && termsA (multiplyA (zeroA :: PolyA 0 Int) polyLinear) == []),
    Check "PolyA dense conversion checks bounds and round-trips sparse terms" (densifyA @4 polyP == Just (F.array [1, 0, 3, 0]) && densifyA @2 polyP == Nothing && fmap (termsA . sparsifyA) (densifyA @4 polyP) == Just (termsA polyP)),
    Check "PolyA evaluation shares powers and agrees with multiplication" (evaluateA polyP 2 == 13 && evaluateA (multiplyA polyLinear polyLinear) 3 == 16 && evaluateA (zeroA :: PolyA 0 Int) 3 == 0),
    Check "Lagrange bases match the book's three samples and reject duplicates" ((termsA <$> toList interpolationBasis) == [[(0, 1), (2, -1)], [(1, 1 / 2), (2, 1 / 2)], [(1, (-1) / 2), (2, 1 / 2)]] && isNothing (lagrangeBasisA (F.array [0, 0] :: F.Array '[2] Rational))),
    Check "interpolation recovers coefficients and builds the addition tensor" (interpolateA interpolationPoints (F.array [1, 6, 2]) == fromTermsA [(0, 1), (1, 2), (2, 3)] && interpolationAddition == additionTensor),
    Check "smooth maxima are stable bounded and scale aware" (smoothMaximum 2 (20 :| [20]) == Just 22 && smoothMaximum 0 (20 :| [4]) == Just 20 && maybe False (\value -> value >= 20 && value < 22) (smoothMaximum 2 (20 :| [4])) && isNothing (smoothMaximum (-1) (20 :| [4]))),
    Check "entropy weights attain the smooth maximum and validate distributions" (case (entropyWeights 2 (20 :| [4]), smoothMaximum 2 (20 :| [4])) of (Just probabilities, Just value) -> fmap (near value) (readableEntropyBound 1e-12 2 probabilities (20 :| [4])) == Just True; _ -> False),
    Check "transport copying and detour bounds match the book's placements" (fmap (near 0.4) (transportBound ((Point 0 0, Point 0.1 0, 16) :| [])) == Just True && fmap (near 1) (copyingBound (Point 0 0 :| [Point 3 4]) [Point 0 4] 2) == Just True && fmap (near 1) (detourGain (Point 0 0) (Point 3 4) (Point 0 4)) == Just True),
    Check "normalized heavy-wire placements are feasible and attain their optima" (case (oneHeavyPlacement 2, twoHeavyPlacement 1.5, twoHeavyPlacement 3) of (Just oneBound, Just twoBound, Just flat) -> near (placementMaxCost oneBound) 0.8 && near (placementMaxCost twoBound) (6 / 7) && near (halfPerimeter (placementSides oneBound)) 1 && all (feasibleTriangle . placementSides) [oneBound, twoBound, flat] && placementSides flat == Triangle 0.5 0.5 1 && feasibleTriangle (Triangle 1 1 2) && not (feasibleTriangle (Triangle 1 1 2.1)); _ -> False),
    Check "the triangle smooth maximum separates equal-cut-rank supplies" (case smoothMaximum 1.5 (logBase 2 63 :| [logBase 2 63, logBase 2 63]) of Just upper -> near (1.5 * logBase 2 64) 9 && upper < 9; Nothing -> False),
    Check "wire construction rejects nonfinite placements" (isNothing (wire (Point (0 / 0) 0 :| []) 1)),
    Check "restriction screening detects obstructions in both directions" (pairClassification (screenPair 1e-9 [FunctionalPair "first weight" (\(Triple a _ _) -> a) (const 0.5)] [Triple 1 0 0, Triple 0 1 0]) == Incomparable),
    Check "rational simplex and crossing refinement preserve the sign bracket" (elem (Triple 0 (1 / 2) (1 / 2)) (simplexWeights 2) && let pair = FunctionalPair "first weight" (\(Triple a _ _) -> a) (const 0.5); (left, right) = refineCrossing 8 pair (Triple 1 0 0) (Triple 0 1 0) in functionalDifference pair left * functionalDifference pair right <= 0 && sum (fmap abs (liftA2 (-) right left)) < 0.01),
    Check "the scalar two-error decomposition validates its grids and norm exactly" (fmap (\result -> (twoErrorDenominatorBits result, twoErrorDivisibleBits result, twoErrorEpsilon result)) (twoError 2 3 0.25 (F.array @'[1] [1]) (F.array [(-27) / 4]) (F.array [8]) (F.array [(-1) / 4])) == Just (2, 3, 0.25) && isNothing (twoError 1 3 0.25 (F.array @'[1] [1]) (F.array [(-27) / 4]) (F.array [8]) (F.array [(-1) / 4])) && isNothing (twoError 2 3 0.01 (F.array @'[1] [1]) (F.array [(-27) / 4]) (F.array [8]) (F.array [(-1) / 4]))),
    Check "the rank-one impostor matches its exact outer product and denominator price" (twoErrorApproximation impostor == expectedImpostor && twoErrorTarget impostor == F.ident && twoErrorDenominatorBits impostor == 9 && twoErrorEpsilon impostor < 1 / 7 && isNothing (rankOneImpostor @4 0)),
    Check "Chapter 8's numerical rank bounds are 99 and 88" (rankBound 100 1 9 0.1 == Just (RankBound 99 88) && rankBound 3 0 1 0.5 == Just (RankBound 3 1) && isNothing (rankBound 100 1 9 1)),
    Check "reduction modulo two retains full rational rank" (fmap (const (fullRank modTwoApproximation && rankBound 3 0 1 0 == Just (RankBound 3 3))) (twoError 0 1 0 modTwoTarget modTwoApproximation (modTwoTarget - modTwoApproximation) zero) == Just True),
    Check "nearest divisible rounding and shared error rates match Chapter 9" (nearestDivisible 5 ((-64) - 1 / 8) == Just (-64) && fmap denominatorPenalty (errorRates 1 99 0.001) == Just 0.01 && fmap (\rates -> survivingFraction rates > 0 && survivingFraction rates < 1) (errorRates 1 99 0.001) == Just True),
    Check "the finite planar capacity bound exceeds 1418 wires" (case errorRates 1 99 0.001 of Just rates -> fmap (\bound -> bound > 1418 && bound < 1419) (wireCapacityBound rates (PlanarData 1500 1 3000 1.5) 1024) == Just True && isNothing (wireCapacityBound rates (PlanarData 1500 1 3000 1.5) 0); Nothing -> False),
    Check "modular tail rates divisibility exponents and strict cutoffs agree" (let alpha = logBase 2 (1 + 3 * 0.001); rates = fromMaybe (error "invalid rates") (errorRates 1 99 0.001) in fmap (\rate -> abs rate < 1e-12) (normTailRate 2 alpha 0.001) == Just True && fmap (< 0) (normTailRate 2 (alpha + 0.01) 0.001) == Just True && divisibilityExponent 2 6 8 2 == Just 0 && divisibilityExponent 2 6 8 3 == Just 8 && fmap (\fraction -> abs (fraction - 0.984) < 1e-12) (survivingTerms rates 0.005 0.011) == Just True && isNothing (survivingTerms rates 0.005 0.01)),
    Check "signed permutations and boundary propagation have exact modular witnesses" (signedPermutationGram [[2, 0], [1, 1]] == Just [[3, 0], [0, 3]] && modularGrid 2 [1, 0, 1] [0, 1, 1] == Just [[1, 0, 1], [1, 1, 0], [0, 1, 1]] && isNothing (signedPermutationGram [[1, 2], [3]])),
    Check "the refined planar estimate reduces to the exact mod-two bound" (refinedPlanarBound (ErrorRates 0 0 1) 1.5 0 0 1.5 == Just 1.5),
    Check "quadratic units traces and transfer preserve exact arithmetic" (let quadraticUnit = fromMaybe (error "invalid unit") (powerQuadratic 2 (Quadratic 1 1 :: Quadratic Int)); transfer = quadraticTransfer (F.array @'[1] [1]) (F.array [1]) (F.array [1]) in normQuadratic quadraticUnit == 1 && traceQuadratic quadraticUnit == 6 && fmap (\result -> twoErrorDenominatorBits result == 0 && twoErrorDivisibleBits result == 1 && twoErrorEpsilon result == 0) transfer == Just True && cubicTrace (F.array @'[2] [1, 2] :: F.Array '[2] Int) zero zero == F.array [3, 6]),
    Check "certificate and Minkowski budgets retain their precision tradeoffs" (certificateDenominatorBits 2 3 == Just 6 && fmap (\value -> abs (value - 2.4) < 1e-12) (certificateVariationBound 2 6 2 0.1) == Just True && fmap (> 0) (minkowskiVolumeBudget (TraceBudget 0.9 0.1 10 1000 1 1)) == Just True && isNothing (certificateVariationBound 2 6 0.5 0.1)),
    Check "Chapter 12 forces 38 slices at dimension two to the forty" (fmap sliceIntegerBound sliceWitness == Just 38 && fmap sliceIntegerBound (sliceRankBound largeDimension (1 / 8)) == Just 1 && fmap sliceIntegerBound (naiveSliceRankBound largeDimension (1 / 18)) == Just 34),
    Check "orientation grouping beats naive wiring and matches the planar comparison" (case (sliceWitness, groupedSliceCost largeDimension 38, naiveSliceCost largeDimension 38, slicePlanarBound largeDimension (1 / 18)) of (Just bound, Just grouped, Just naive, Just planar) -> sliceRealBound bound > 37 && sliceRealBound bound < 38 && grouped < naive && planar <= grouped; _ -> False),
    Check "conjugate transfer checks the second grid and target-scale error" (fmap (\result -> (twoErrorDenominatorBits result, twoErrorDivisibleBits result, twoErrorEpsilon result)) conjugateWitness == Just (1, 3, 0.5) && isNothing (conjugateTransfer 1 3 0.5 (F.array @'[1] [1]) (F.array [1]) (F.array [15 / 2]) (F.array [1 / 4]) (F.array [1 / 4]))),
    Check "the encoded diagonal is exact only with its quadratic denominator price" (case encodedWitness of Just encoded -> encodedBits encoded == 2 && encodedBase encoded == 4 && encodedDenominatorBits encoded == 6 && encodedErrorRatio encoded <= 1 / 2 && twoErrorTarget (encodedDecomposition encoded) == sharedLabel; Nothing -> False),
    Check "primitive and local tensor heights agree and remain scale invariant" (primitiveEntries heightExample == Just [2, 3, 4] && primitiveFrobeniusSquared heightExample == Just 29 && tensorHeightBits [5 / 6] == Just 0 && tensorHeightBits heightExample == tensorHeightBits [2, 3, 4] && case tensorLocals heightExample of Just locals -> near (tensorLocalHeight locals) (logBase 2 (sqrt 29)) && fmap tensorPlace (toList locals) == [Infinity, Finite 3, Finite 7]; Nothing -> False),
    Check "p-adic cancellation and local advantages match Chapter 13" (pAdicValuation 2 (1 / 8) == Just (-3) && pAdicValuation 2 8 == Just 3 && fmap (near 0 . scalarProductSumBits) (scalarRatioLocals (-45) 28) == Just True && fmap (near (-logBase 2 30)) (localAdvantageSum (2 :| [3, 5])) == Just True && isNothing (localAdvantageSum (2 :| [2, 3]))),
    Check "Smith comparison and diagonal infinite gaps respect their global budgets" (fmap (\result -> near (matrixLocalSum result) (-logBase 2 6) && near (matrixHeightBound result) (logBase 2 6)) (smithComparison (6 :| []) 6 1) == Just True && fmap (\result -> matrixLocalSum result <= matrixHeightBound result) (smithComparison (1 :| [4]) (sqrt 17) 1) == Just True && case diagonalAdelic 2 2 1 of Just diagonal -> diagonalInfiniteGap diagonal >= 0 && diagonalGap diagonal + diagonalInfiniteGap diagonal <= diagonalHeightBound diagonal + 1e-12 && diagonalInfiniteLog diagonal - diagonalGeometricLog diagonal + diagonalLocalLog diagonal - diagonalGeometricLog diagonal >= 0; Nothing -> False),
    Check "simultaneous gaps and placewise choice validate their numerical hypotheses" (simultaneousGapWeight 0.5 0.25 [1, 2] == Just 6 && gapBudgetHolds 1 (logBase 2 (sqrt 17)) [WeightedGap 1 0.6781, WeightedGap 1 0.3205] == Just True && fmap (\bound -> bound > 2 && bound < 15) (placewiseChoiceBound choiceWitness) == Just True && isNothing (placewiseChoiceBound (choiceWitness {choiceErrorLogSum = 0}))),
    Check "inspection tensors preserve the selected word and data wire" (F.index (inspectionTensor @2 @1 @Int) (S.UnsafeFins [1, 1, 1, 0]) == 1 && F.index (inspectionTensor @2 @1 @Int) (S.UnsafeFins [1, 1, 0, 1]) == 0 && inspectionCost 4 16 == Just 10 && inspectionSaving 3 == Just 1.5),
    Check "parity relabelling is invertible and retains the station parity" (F.mult parityMap (F.mult parityMap parityMap) == F.ident && F.index parityTensor (S.UnsafeFins [1, 1, 1]) == 1 && F.index parityTensor (S.UnsafeFins [1, 1, 0]) == 0 && inspectionCost 1 2 == Just 2.5),
    Check "repeated station blocks multiply through the inactive identity factor" (F.mult (stationBlock @2 stationB) (stationBlock @2 stationC) == stationBlock @2 (F.mult stationB stationC)),
    Check "inspection savings and tensor powers have the book's asymptotic thresholds" (fmap (\saving -> saving >= 0.25 / 3 && saving < 0.25 / 2) (midpointSaving 0.5) == Just True && fmap (< 0) (tensorPowerNetSaving 100 10) == Just True && fmap (> 0) (tensorPowerNetSaving 100 11) == Just True),
    Check "position tests retain exactly the guessed register and erasure leaves the guess wire" (positionTest @3 0 == Just (F.array [1, 0, 0]) && positionTest @3 1 == Just (F.array [0, 1, 0]) && positionTest @3 2 == Just (F.array [0, 0, 1]) && isNothing (positionTest @3 3) && erasedPosition @3 == F.ident),
    Check "position gains pair counts and parameter choices match Chapter 15" (positionGain 65536 == Just 8 && pairLabelSize 3 == Just 3 && pairLabelSize 4 == Just 6 && positionChoiceContradiction applicationChoice && upperOverhead applicationChoice < 6 && lowerOverhead applicationChoice == 7),
    Check "abc margins and three-probe local minima match the application ledger" (abcRadical applicationAbc == 30 && abcHeightRatio applicationAbc > 0.7 && abcHeightRatio applicationAbc < 0.702 && abcMargin applicationAbc > 0.298 && abcMargin applicationAbc < 0.3 && fmap (near (-logBase 2 72)) (placewiseMinimumNorms (1 :| [8, 9])) == Just True),
    Check "rational and prime-field elimination distinguish powers from labels" (rationalRank [[1, 0], [1, 2]] == Just 2 && modularRank 2 [[1, 0], [1, 2]] == Just 1 && modularRank 2 [[1, 0, 0], [0, 0, 1]] == Just 2 && isNothing (rationalRank [[1], [2, 3]])),
    Check "masked value tensors gain one digit while direct digits gain nothing" (valueCutRank False [0, 1] maskedValueTerms == Just 4 && valueCutRank False [0, 1, 2] maskedValueTerms == Just 8 && fmap digitGainBits (digitRanks 2 1 1 DirectDigit) == Just 0 && fmap digitGainBits (digitRanks 2 1 1 DifferenceDigit) == Just 1 && fmap digitGainBits (digitRanks 2 1 2 DifferenceDigit) == Just 1),
    Check "separate auxiliary recovery and normalized excess match Chapter 16" (jointRecoveryGains 2 1 == Just (1, 1, 0) && normalizedExcess 2 12 8 2 == Just 1 && isNothing (normalizedExcess 0 12 8 2)),
    Check "degree and pressure bounds expose all three affine slopes" (degreeRatioBound 2 == Just 1 && pressureSlope 0 0 == Just 0 && pressureSlope 0 2 == Just 3 && pressureSlope 4 2.5 == Just 1 && pressureCrossover 4 == Just 3 && isNothing (pressureSlope 4 3)),
    Check "order filtrations and truncation have the exact worked means" (filtrationDimensions [0, 0, 1, 3, 6] == Just [3, 2, 2, 1, 1, 1] && meanOrder [0, 0, 1, 3, 6] == Just 2 && cappedMeanOrder 3 [0, 0, 1, 3, 6] == Just (7 / 5) && survivingLineBound 5 6 == Just (6 / 5)),
    Check "line and hyperbola orbits have exact polynomial remainder tests" (vanishesOnLineOrbit 2 lineOrbitMultiple && not (vanishesOnLineOrbit 2 lineOrbitNonMultiple) && vanishesOnHyperbolaOrbit hyperbolaOrbitFactor && null (lineOrbitRemainder 2 (lineOrbitFactor 2))),
    Check "bidegree evaluation rows and grids detect their full polynomial space" (evaluationRow 2 1 2 3 == Just [1, 3, 2, 6, 4, 12] && gridEvaluationCount 2 2 == Just 9 && gridEvaluationRank 2 2 (gridPoints 2 2) == Just 9 && gridEvaluationRank 2 2 (drop 1 (gridPoints 2 2)) == Just 8)
  ]

main :: IO ()
main = do
  results <- traverse (\(Check name ok) -> putStrLn ((if ok then "PASS " else "FAIL ") <> name) >> pure ok) checks
  if and results
    then putStrLn "numhask-atg witnesses passed"
    else putStrLn "numhask-atg witnesses failed" >> exitFailure
