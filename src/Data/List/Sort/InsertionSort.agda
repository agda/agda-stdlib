------------------------------------------------------------------------
-- The Agda standard library
--
-- An implementation of insertion sort and its properties
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

open import Relation.Binary.Bundles using (DecLinearOrder)

module Data.List.Sort.InsertionSort
  {a ℓ₁ ℓ₂}
  (O : DecLinearOrder a ℓ₁ ℓ₂)
  where

open import Data.List.Sort.InsertionSort.Base O public
open import Data.List.Sort.InsertionSort.Properties O using (insertionSort) public
