------------------------------------------------------------------------
-- The Agda standard library
--
-- Instances for finite sets
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

module Data.Fin.Instances where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (≡-isDecEquivalence; ≤-isDecLinearOrder)

instance
  Fin-≡-isDecEquivalence = ≡-isDecEquivalence
  Fin-≤-isDecLinearOrder = ≤-isDecLinearOrder
