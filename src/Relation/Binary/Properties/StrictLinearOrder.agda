------------------------------------------------------------------------
-- The Agda standard library
--
-- Properties satisfied by strict linear orders
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

open import Relation.Binary.Bundles using (StrictLinearOrder; DecLinearOrder)

module Relation.Binary.Properties.StrictLinearOrder
       {s₁ s₂ s₃} (STO : StrictLinearOrder s₁ s₂ s₃)
       where

open StrictLinearOrder STO

open import Relation.Binary.Construct.StrictToNonStrict _≈_ _<_
import Relation.Binary.Properties.StrictPartialOrder as SPO

------------------------------------------------------------------------
-- _<_ - the strict version is a decidable linear order

decLinearOrder : DecLinearOrder _ _ _
decLinearOrder = record
  { isDecLinearOrder = isDecLinearOrder isStrictLinearOrder
  }

open DecLinearOrder decLinearOrder public
