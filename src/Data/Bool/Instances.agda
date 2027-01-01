------------------------------------------------------------------------
-- The Agda standard library
--
-- Instances for booleans
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

module Data.Bool.Instances where

open import Data.Bool.Properties using (_≡?_; ≤-isDecLinearOrder)
open import Relation.Binary.PropositionalEquality.Properties
  using (isDecEquivalence)

instance
  Bool-≡-isDecEquivalence = isDecEquivalence _≡?_
  Bool-≤-isDecLinearOrder = ≤-isDecLinearOrder
