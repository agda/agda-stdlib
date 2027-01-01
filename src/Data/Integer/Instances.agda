------------------------------------------------------------------------
-- The Agda standard library
--
-- Instances for integers
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

module Data.Integer.Instances where

open import Data.Integer.Properties using (_≡?_; ≤-isDecLinearOrder)
open import Relation.Binary.PropositionalEquality.Properties
  using (isDecEquivalence)

instance
  ℤ-≡-isDecEquivalence = isDecEquivalence _≡?_
  ℤ-≤-isDecLinearOrder = ≤-isDecLinearOrder
