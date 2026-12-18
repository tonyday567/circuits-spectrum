{-# LANGUAGE RebindableSyntax #-}

-- | Stable smooth maxima and entropy bounds for logarithmic spectral values.
module NumHask.ATG.Spectral
  ( smoothMaximum,
    entropyWeights,
    readableEntropyBound,
  )
where

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NE
import NumHask.ATG.Functional (shannonEntropy)
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> import Data.List.NonEmpty (NonEmpty (..))
-- >>> import NumHask.Prelude
-- >>> import NumHask.ATG.Spectral

finite :: Double -> Bool
finite value = not (P.isNaN value || P.isInfinite value)

validCosts :: Double -> NonEmpty Double -> Bool
validCosts scale values = finite scale && all finite values

softmax :: Double -> NonEmpty Double -> NonEmpty Double
softmax scale values = fmap (\value -> 2 ** ((value - peak) / scale)) values
  where
    peak = maximum values

-- | The exact direct-sum rule @a log(sum 2^(value/a))@, evaluated around the
-- largest value to avoid overflow. Scale zero is the limiting ordinary maximum.
--
-- >>> smoothMaximum 2 (20 :| [20])
-- Just 22.0
-- >>> fmap (\x -> x >= 20 && x <= 22) (smoothMaximum 2 (20 :| [4]))
-- Just True
-- >>> smoothMaximum 0 (20 :| [4])
-- Just 20.0
-- >>> smoothMaximum (-1) (20 :| [4])
-- Nothing
smoothMaximum :: Double -> NonEmpty Double -> Maybe Double
smoothMaximum scale values
  | not (validCosts scale values) || scale < 0 = Nothing
  | scale == 0 = Just (maximum values)
  | otherwise = Just (maximum values + scale * logBase 2 (sum (softmax scale values)))

-- | Probability weights maximizing geometric entropy plus expected block cost.
-- The scale must be positive.
--
-- >>> entropyWeights 2 (20 :| [20])
-- Just (0.5 :| [0.5])
-- >>> entropyWeights 0 (20 :| [20])
-- Nothing
entropyWeights :: Double -> NonEmpty Double -> Maybe (NonEmpty Double)
entropyWeights scale values
  | not (validCosts scale values) || scale <= 0 = Nothing
  | otherwise = Just (fmap (/ normalizer) weights)
  where
    weights = softmax scale values
    normalizer = sum weights

-- | The readable-label lower bound @a h(p) + sum p_j b_j@. Probabilities must
-- be normalized to the supplied tolerance and have one entry per block cost.
--
-- >>> readableEntropyBound 1e-12 1 (0.5 :| [0.5]) (3 :| [3])
-- Just 4.0
-- >>> readableEntropyBound 1e-12 1 (1 :| [0]) (3 :| [])
-- Nothing
readableEntropyBound :: Double -> Double -> NonEmpty Double -> NonEmpty Double -> Maybe Double
readableEntropyBound tolerance scale probabilities blockCosts
  | not (finite tolerance) || tolerance < 0 = Nothing
  | not (validCosts scale blockCosts) || scale < 0 = Nothing
  | length probabilities /= length blockCosts = Nothing
  | any (not . finite) probabilities || any (< -tolerance) probabilities = Nothing
  | abs (sum probabilities - 1) > tolerance = Nothing
  | otherwise = Just (scale * shannonEntropy (NE.toList probabilities) + sum (NE.zipWith (*) probabilities blockCosts))
