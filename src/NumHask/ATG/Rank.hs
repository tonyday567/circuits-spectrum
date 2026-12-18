{-# LANGUAGE RebindableSyntax #-}

-- | Finite rank observations with independent exact factorization certificates.
module NumHask.ATG.Rank
  ( fullRank,
    certifyRank,
    certifyCutRank,
    rationalRank,
    modularRank,
    geometricMeanRank,
  )
where

import Data.List (delete, find)
import GHC.TypeNats (KnownNat)
import NumHask.ATG.Adelic (primeExponents)
import NumHask.ATG.Tensor (flattenCut)
import NumHask.Array.Fixed qualified as F
import NumHask.Array.Fixed.Field (luM)
import NumHask.Array.Shape qualified as S
import NumHask.Prelude
import Prelude qualified as P

-- $setup
-- >>> :m -Prelude
-- >>> :set -XRebindableSyntax
-- >>> :set -XDataKinds
-- >>> :set -XTypeApplications
-- >>> import NumHask.Array.Fixed qualified as F
-- >>> import NumHask.Prelude
-- >>> import NumHask.ATG.Rank

-- | Witness full rank through a nonzero LU diagonal.
--
-- >>> fullRank (F.ident @[2, 2] :: F.Array '[2, 2] Rational)
-- True
-- >>> fullRank (F.konst @[2, 2] one :: F.Array '[2, 2] Rational)
-- False
fullRank :: forall n a. (KnownNat n, Subtractive a, Divisive a, Absolute a, Ord a) => F.Array '[n, n] a -> Bool
fullRank a = zero `notElem` F.diag u
  where
    (_, _, u) = luM a

-- | Certify rank @r@ exactly through @A = L R@ and nonsingular Gram matrices for both factors.
certifyRank :: forall m r n. (KnownNat m, KnownNat r, KnownNat n, S.KnownNats '[m, n], S.KnownNats '[m, r], S.KnownNats '[r, n]) => F.Array '[m, n] Integer -> F.Array '[m, r] Integer -> F.Array '[r, n] Integer -> Bool
certifyRank a l r = F.mult l r == a && fullRank (fmap (fromInteger :: Integer -> Rational) (F.mult (F.transpose l) l)) && fullRank (fmap (fromInteger :: Integer -> Rational) (F.mult r (F.transpose r)))

-- | Certify the exact rank of a tensor flattening through integer factors.
--
-- >>> let tensor = F.ident @[2, 2, 2] :: F.Array '[2, 2, 2] Integer
-- >>> let left = F.ident @[2, 2]
-- >>> let right = F.array @[2, 4] [1, 0, 0, 0, 0, 0, 0, 1]
-- >>> certifyCutRank [0] tensor left right
-- True
-- >>> certifyCutRank [0] tensor left (F.konst @[2, 4] zero)
-- False
certifyCutRank :: forall m n r s. (KnownNat m, KnownNat n, KnownNat r, S.KnownNats s, S.KnownNats '[m, n], S.KnownNats '[m, r], S.KnownNats '[r, n]) => [Int] -> F.Array s Integer -> F.Array '[m, r] Integer -> F.Array '[r, n] Integer -> Bool
certifyCutRank axes tensor left right = maybe False (\matrix -> certifyRank matrix left right) (flattenCut @m @n axes tensor)

matrixColumns :: [[a]] -> Maybe Int
matrixColumns [] = Just 0
matrixColumns rows@(first : _)
  | all ((== length first) . length) rows = Just (length first)
  | otherwise = Nothing

rankWith :: (Eq a) => (a -> Bool) -> (a -> a) -> (a -> a -> a) -> (a -> a -> a) -> [[a]] -> Maybe Int
rankWith isZero inverse subtractEntry multiplyEntry rows = do
  columns <- matrixColumns rows
  pure (go columns 0 rows)
  where
    go columns column current
      | column >= columns = 0
      | otherwise = case find (not . isZero . (!! column)) current of
          Nothing -> go columns (column + 1) current
          Just pivotRow ->
            let pivot = pivotRow !! column
                inversePivot = inverse pivot
                eliminate row = zipWith (\x y -> subtractEntry x (multiplyEntry (multiplyEntry (row !! column) inversePivot) y)) row pivotRow
                remaining = delete pivotRow current
             in 1 + go columns (column + 1) (fmap eliminate remaining)

-- | Exact rank of a rectangular rational matrix by Gaussian elimination.
-- Empty matrices have rank zero; ragged matrices are rejected.
--
-- >>> rationalRank [[1,0],[1,2]]
-- Just 2
-- >>> rationalRank [[1,2],[2,4]]
-- Just 1
-- >>> rationalRank [[1],[2,3]]
-- Nothing
rationalRank :: [[Rational]] -> Maybe Int
rationalRank = rankWith (== 0) recip (-) (*)

powerMod :: Integer -> Integer -> Integer -> Integer
powerMod _ 0 _ = 1
powerMod base power modulus
  | even power = powerMod ((base * base) `P.mod` modulus) (power `P.div` 2) modulus
  | otherwise = (base * powerMod base (power - 1) modulus) `P.mod` modulus

-- | Exact rank over the prime field with the supplied modulus.
--
-- >>> modularRank 2 [[1,0],[1,2]]
-- Just 1
-- >>> modularRank 3 [[1,0],[1,2]]
-- Just 2
-- >>> modularRank 4 [[1]]
-- Nothing
modularRank :: Integer -> [[Integer]] -> Maybe Int
modularRank modulus rows
  | not prime = Nothing
  | otherwise = rankWith (== 0) inverse subtractEntry multiplyEntry reduced
  where
    prime = case primeExponents modulus of
      [(factor, 1)] -> factor == modulus
      _ -> False
    reduced = fmap (fmap (`P.mod` modulus)) rows
    inverse value = powerMod value (modulus - 2) modulus
    subtractEntry x y = (x - y) `P.mod` modulus
    multiplyEntry x y = (x * y) `P.mod` modulus

-- | Geometric mean of two finite cut-rank observations.
--
-- >>> geometricMeanRank 3 3
-- 3.0
geometricMeanRank :: Int -> Int -> Double
geometricMeanRank a b = sqrt (fromIntegral a * fromIntegral b)
