------------------------------------------------------------------------
-- The Agda standard library
--
-- Properties satisfied by linear orders
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

open import Relation.Binary.Bundles using (LinearOrder; DecLinearOrder)

module Relation.Binary.Properties.LinearOrder
  {t₁ t₂ t₃} (T : LinearOrder t₁ t₂ t₃) where

open import Data.Product.Base using (proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.Construct.Flip.EqAndOrd as EqAndOrd
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.Structures using (IsLinearOrder)
open import Relation.Binary.Consequences using (linear∧dec⇒dec)

open LinearOrder T

import Relation.Binary.Construct.NonStrictToStrict _≈_ _≤_ as ToStrict
import Relation.Binary.Properties.Poset poset as PosetProperties

------------------------------------------------------------------------
-- Linear orders are almost decidable linear orders

decLinearOrder : Decidable _≈_ → DecLinearOrder _ _ _
decLinearOrder ≈? = record
  { isDecLinearOrder = record
    { isLinearOrder = isLinearOrder
    ; _≈?_         = ≈?
    ; _≤?_         = linear∧dec⇒dec reflexive antisym linear ≈?
    }
  }

------------------------------------------------------------------------
-- _≥_ - the flipped relation is also a linear order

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

≥-isLinearOrder : IsLinearOrder _≈_ _≥_
≥-isLinearOrder = EqAndOrd.isLinearOrder isLinearOrder

≥-linearOrder : LinearOrder _ _ _
≥-linearOrder = record
  { isLinearOrder = ≥-isLinearOrder
  }

open LinearOrder ≥-linearOrder public
  using () renaming (linear to ≥-linear)

------------------------------------------------------------------------
-- _<_ - the strict version is a strict partial order

-- Note that linear orders can NOT be turned into strict linear orders as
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
  ; ≤∧≉⇒<
  ; <⇒≱
  ; ≤⇒≯
  )

------------------------------------------------------------------------
-- _≰_ - the negated order

open PosetProperties public
  using
  ( ≰-respʳ-≈
  ; ≰-respˡ-≈
  )

≰⇒> : ∀ {x y} → x ≰ y → y < x
≰⇒> = ToStrict.≰⇒> Eq.sym reflexive linear

≰⇒≥ : ∀ {x y} → x ≰ y → y ≤ x
≰⇒≥ x≰y = proj₁ (≰⇒> x≰y)
