{-# LANGUAGE RebindableSyntax #-}

-- | Elementary modular-comparison constructions from Chapter 10.
-- Geometric extension and modular spectral planes remain cited inputs.
module Circuit.ATG.Modular
  ( normTailRate,
    divisibilityExponent,
    survivingTerms,
    signedPermutationGram,
    modularGrid,
    refinedPlanarBound,
  )
where

import Circuit.ATG.Functional (shannonEntropy)
import Circuit.ATG.TwoError (ErrorRates (..), validErrorRates)
import Control.Monad (replicateM)
import Data.List (permutations)
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import NumHask.Prelude
-- >>> import Circuit.ATG.Modular
-- >>> import Circuit.ATG.TwoError

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

-- | Base-two logarithm of the generalized norm-tail bound per tensor factor.
-- The tail decays when this rate is negative.
--
-- >>> let alpha = logBase 2 (1 + 3 * 0.001)
-- >>> fmap (\rate -> abs rate < 1e-12) (normTailRate 2 alpha 0.001)
-- Just True
-- >>> fmap (< 0) (normTailRate 2 (alpha + 0.01) 0.001)
-- Just True
normTailRate :: Double -> Double -> Double -> Maybe Double
normTailRate scale cutoff eps
  | not (all finite [scale, cutoff, eps]) || scale <= 1 || cutoff < 0 || eps < 0 = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    result = logBase 2 (1 + (1 + scale) * eps) - cutoff * logBase 2 scale

-- | Guaranteed dyadic divisibility exponent @q*j-b*(n-j)@, computed without
-- machine-integer overflow.
--
-- >>> divisibilityExponent 2 6 8 2
-- Just 0
-- >>> divisibilityExponent 2 6 8 3
-- Just 8
divisibilityExponent :: Int -> Int -> Int -> Int -> Maybe Integer
divisibilityExponent denominatorBits divisibleBits copies divisibleCopies
  | denominatorBits < 0 || divisibleBits < 1 || copies < 0 || divisibleCopies < 0 || divisibleCopies > copies = Nothing
  | otherwise = Just (q * j - b * (n - j))
  where
    b = P.toInteger denominatorBits
    q = P.toInteger divisibleBits
    n = P.toInteger copies
    j = P.toInteger divisibleCopies

-- | The surviving fraction after strict norm and divisibility cutoffs.
--
-- >>> let Just rates = errorRates 1 99 0.001
-- >>> fmap (\fraction -> fraction > 0.98 && fraction < 0.99) (survivingTerms rates 0.005 0.011)
-- Just True
survivingTerms :: ErrorRates -> Double -> Double -> Maybe Double
survivingTerms rates normCutoff divisibleCutoff
  | not (validErrorRates rates) || not (all finite [normCutoff, divisibleCutoff]) = Nothing
  | normCutoff <= normPenalty rates || divisibleCutoff <= denominatorPenalty rates || normCutoff + divisibleCutoff >= 1 = Nothing
  | otherwise = Just (1 - normCutoff - divisibleCutoff)

-- | Average @(VQ)^T(VQ)@ over every column sign and permutation of a finite
-- rational matrix. This enumerates the exact finite distribution.
--
-- >>> signedPermutationGram [[2,0],[1,1]]
-- Just [[3 :% 1,0 :% 1],[0 :% 1,3 :% 1]]
-- >>> signedPermutationGram [[1,2],[3]]
-- Nothing
signedPermutationGram :: [[Rational]] -> Maybe [[Rational]]
signedPermutationGram [] = Nothing
signedPermutationGram rows@(first : _)
  | null first || any ((/= columns) . length) rows = Nothing
  | otherwise = Just [[sum (fmap (entry row column) transforms) / fromIntegral (length transforms) | column <- indices] | row <- indices]
  where
    columns = length first
    indices = [0 .. columns - 1]
    transforms = [(order, signs) | order <- permutations indices, signs <- replicateM columns [1, -1]]
    entry row column (order, signs) = sum [(value !! row) * (value !! column) | value <- transformed]
      where
        transformed = [[source !! (order !! index) * (signs !! index) | index <- indices] | source <- rows]

-- | Complete a square grid with @z = -u-v (mod d)@ from its west and south
-- boundaries. Rows run northward and columns run eastward.
--
-- >>> modularGrid 2 [1,0,1] [0,1,1]
-- Just [[1,0,1],[1,1,0],[0,1,1]]
-- >>> modularGrid 0 [1] [0]
-- Nothing
modularGrid :: Int -> [Int] -> [Int] -> Maybe [[Int]]
modularGrid modulus west south
  | modulus <= 0 || size == 0 || length west /= size || length south /= size = Nothing
  | otherwise = Just grid
  where
    size = length west
    indices = [0 .. size - 1]
    grid = [[cell row column | column <- indices] | row <- indices]
    cell row column = negate (incomingWest + incomingSouth) `P.mod` modulus
      where
        incomingWest = if column == 0 then west !! row else grid !! row !! (column - 1)
        incomingSouth = if row == 0 then south !! column else grid !! (row - 1) !! column

-- | Evaluate Chapter 10's refined estimate as a lower bound on @P(Z)@.
-- The two excess arguments are the nonnegative @K_L@ and @K_G@ inputs.
--
-- >>> refinedPlanarBound (ErrorRates 0 0 1) 1.5 0 0 1.5
-- Just 1.5
refinedPlanarBound :: ErrorRates -> Double -> Double -> Double -> Double -> Maybe Double
refinedPlanarBound rates width normExcess divisibleExcess sumScale
  | not (validErrorRates rates) = Nothing
  | not (all finite [width, normExcess, divisibleExcess, sumScale]) = Nothing
  | any (< 0) [width, normExcess, divisibleExcess, sumScale] = Nothing
  | not (finite result) = Nothing
  | otherwise = Just result
  where
    result = width - (normPenalty rates * normExcess + denominatorPenalty rates * divisibleExcess + sumScale * entropy) / survivingFraction rates
    entropy = shannonEntropy [survivingFraction rates, normPenalty rates, denominatorPenalty rates]
