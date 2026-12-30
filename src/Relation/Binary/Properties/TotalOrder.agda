------------------------------------------------------------------------
-- The Agda standard library
--
-- Properties satisfied by total orders
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

open import Relation.Binary.Bundles
  using (TotalOrder; StrictTotalOrder; DecTotalOrder)

module Relation.Binary.Properties.TotalOrder
  {t₁ t₂ t₃} (T : TotalOrder t₁ t₂ t₃) where

open import Data.Product.Base using (proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.Construct.Flip.EqAndOrd as EqAndOrd
open import Relation.Binary.Core using (_⇒_)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.Structures
  using (IsTotalOrder; IsStrictTotalOrder; IsDecTotalOrder)
open import Relation.Binary.Consequences using (total∧dec⇒dec)

open TotalOrder T

import Relation.Binary.Properties.Poset poset as PosetProperties

------------------------------------------------------------------------
-- Total orders are almost decidable total orders

module _ (≈? : Decidable _≈_) where

  isDecTotalOrder : IsDecTotalOrder _≈_ _≤_
  isDecTotalOrder  = record
    { isTotalOrder = isTotalOrder
    ; _≈?_         = ≈?
    ; _≤?_         = total∧dec⇒dec reflexive antisym total ≈?
    }

  decTotalOrder : DecTotalOrder _ _ _
  decTotalOrder = record { isDecTotalOrder = isDecTotalOrder }

------------------------------------------------------------------------
-- _≥_ - the flipped relation is also a total order

open PosetProperties public
  using
  ( ≥-refl
  ; ≥-reflexive
  ; ≥-trans
  ; ≥-antisym
  ; ≥-isPreorder
  ; ≥-isPartialOrder
  ; ≥-preorder
  ; ≥-poset
  )

≥-isTotalOrder : IsTotalOrder _≈_ _≥_
≥-isTotalOrder = EqAndOrd.isTotalOrder isTotalOrder

≥-totalOrder : TotalOrder _ _ _
≥-totalOrder = record
  { isTotalOrder = ≥-isTotalOrder
  }

open TotalOrder ≥-totalOrder public
  using () renaming (total to ≥-total)

------------------------------------------------------------------------
-- _<_ - the strict version is a strict partial order

-- Note that total orders can NOT be turned into strict total orders as
-- in order to distinguish between the _≤_ and _<_ cases we must have
-- decidable equality _≈_.

open PosetProperties public
  using
  ( _<_
  ; <-resp-≈
  ; <-respʳ-≈
  ; <-respˡ-≈
  ; <-irrefl
  ; <-asym
  ; <-trans
  ; <-isStrictPartialOrder
  ; <-strictPartialOrder
  ; <⇒≉
  ; <⇒≤
  ; ≤∧≉⇒<
  ; <⇒≱
  ; ≤⇒≯
  )

module _ (≤? : Decidable _≤_) where

  <-isStrictTotalOrder : IsStrictTotalOrder _≈_ _<_
  <-isStrictTotalOrder =
    PosetProperties.<-isStrictTotalOrder ≤? isTotalOrder

  <-strictTotalOrder : StrictTotalOrder _ _ _
  <-strictTotalOrder = record { isStrictTotalOrder = <-isStrictTotalOrder }

------------------------------------------------------------------------
-- _≰_ - the negated order

open PosetProperties public
  using
  ( _>_; _≮_
  ; ≰-respʳ-≈
  ; ≰-respˡ-≈
  )

≰⇒> : _≰_ ⇒ _>_
≰⇒> = PosetProperties.≰⇒> total

≰⇒≥ : _≰_ ⇒ _≥_
≰⇒≥ = PosetProperties.≰⇒≥ total

≮⇒≥ : Decidable _≈_ → _≮_ ⇒ _≥_
≮⇒≥ = PosetProperties.≮⇒≥ total
