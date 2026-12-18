{-# LANGUAGE DataKinds #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Fixed-basis support polytopes and Strassen marginal-entropy approximations.
module NumHask.ATG.Support
  ( SupportClaim (..),
    SupportEvaluation (..),
    TightBasis (..),
    supportPolytope,
    fixedSupportEntropy,
    tightStrassenEntropy,
  )
where

import Data.List.NonEmpty qualified as NE
import Data.Proxy (Proxy (..))
import GHC.Natural (naturalToInteger)
import GHC.TypeNats (KnownNat, natVal)
import NumHask.ATG.Functional
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Shape qualified as S
import NumHask.Prelude

data SupportIndex = SupportIndex Int Int Int

data SupportClaim = FixedBasisApproximation | TightBasisApproximation
  deriving (Eq, Show)

data SupportEvaluation = SupportEvaluation
  { supportClaim :: SupportClaim,
    supportResult :: EntropyResult
  }
  deriving (Eq, Show)

-- | A caller-supplied theorem witness for a tight tensor in an optimal basis.
data TightBasis = TightBasis
  deriving (Eq, Show)

oneHot :: Int -> Int -> [Double]
oneHot n i = fmap (\j -> if i == j then 1 else 0) [0 .. n - 1]

-- | One-hot marginal vertices for every nonzero tensor entry. Nothing denotes the zero tensor.
supportPolytope :: forall n m k a. (KnownNat n, KnownNat m, KnownNat k, Eq a, Additive a) => F.Array '[n, m, k] a -> Maybe (MomentPolytope Double)
supportPolytope tensor = do
  support <- NE.nonEmpty $ filter nonzero indices
  pure $ MomentPolytope (fmap vertex support) []
  where
    n = fromInteger $ naturalToInteger (natVal (Proxy @n))
    m = fromInteger $ naturalToInteger (natVal (Proxy @m))
    k = fromInteger $ naturalToInteger (natVal (Proxy @k))
    indices = [SupportIndex i j l | i <- [0 .. n - 1], j <- [0 .. m - 1], l <- [0 .. k - 1]]
    nonzero (SupportIndex i j l) = F.index tensor (S.UnsafeFins [i, j, l]) /= zero
    vertex (SupportIndex i j l) = Marginals (Triple (oneHot n i) (oneHot m j) (oneHot k l))

-- | Approximate Strassen's logarithmic support functional in a fixed basis.
fixedSupportEntropy :: (KnownNat n, KnownNat m, KnownNat k, Eq a, Additive a) => Triple Double -> F.Array '[n, m, k] a -> Maybe SupportEvaluation
fixedSupportEntropy weights tensor = evaluateSupport FixedBasisApproximation weights tensor

-- | Approximate the Strassen value when tightness makes the supplied basis optimal.
tightStrassenEntropy :: (KnownNat n, KnownNat m, KnownNat k, Eq a, Additive a) => TightBasis -> Triple Double -> F.Array '[n, m, k] a -> Maybe SupportEvaluation
tightStrassenEntropy TightBasis = evaluateSupport TightBasisApproximation

evaluateSupport :: (KnownNat n, KnownNat m, KnownNat k, Eq a, Additive a) => SupportClaim -> Triple Double -> F.Array '[n, m, k] a -> Maybe SupportEvaluation
evaluateSupport claim weights tensor = do
  polytope <- supportPolytope tensor
  pure $ SupportEvaluation claim (maximumEntropy weights (polytopeVertices polytope))
