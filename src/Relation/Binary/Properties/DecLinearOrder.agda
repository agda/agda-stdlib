------------------------------------------------------------------------
-- The Agda standard library
--
-- Properties satisfied by decidable linear orders
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

open import Relation.Binary.Bundles using (DecLinearOrder; StrictLinearOrder)

module Relation.Binary.Properties.DecLinearOrder
  {d₁ d₂ d₃} (DTO : DecLinearOrder d₁ d₂ d₃) where

import Relation.Binary.Construct.Flip.EqAndOrd as EqAndOrd
  using (isDecLinearOrder)
open import Relation.Binary.Structures
  using (IsDecLinearOrder; IsStrictLinearOrder)
open import Relation.Nullary.Negation.Core using (¬_)

open DecLinearOrder DTO hiding (trans)

import Relation.Binary.Properties.LinearOrder linearOrder as LinearOrderProperties
import Relation.Binary.Construct.NonStrictToStrict _≈_ _≤_ as ToStrict

------------------------------------------------------------------------
-- _≥_ - the flipped relation is also a linear order

open LinearOrderProperties public
  using
  ( ≥-refl
  ; ≥-reflexive
  ; ≥-trans
  ; ≥-antisym
  ; ≥-linear
  ; ≥-isPreorder
  ; ≥-isPartialOrder
  ; ≥-isLinearOrder
  ; ≥-preorder
  ; ≥-poset
  ; ≥-linearOrder
  )

≥-isDecLinearOrder : IsDecLinearOrder _≈_ _≥_
≥-isDecLinearOrder = EqAndOrd.isDecLinearOrder isDecLinearOrder

≥-decLinearOrder : DecLinearOrder _ _ _
≥-decLinearOrder = record
  { isDecLinearOrder = ≥-isDecLinearOrder
  }

open DecLinearOrder ≥-decLinearOrder public
  using () renaming (_≤?_ to _≥?_)

------------------------------------------------------------------------
-- _<_ - the strict version is a strict linear order

open LinearOrderProperties public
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

<-isStrictLinearOrder : IsStrictLinearOrder _≈_ _<_
<-isStrictLinearOrder = ToStrict.<-isStrictLinearOrder₂ isDecLinearOrder

<-strictLinearOrder : StrictLinearOrder _ _ _
<-strictLinearOrder = record
  { isStrictLinearOrder = <-isStrictLinearOrder
  }

open StrictLinearOrder <-strictLinearOrder public
  using (_≮_) renaming (compare to <-compare)

------------------------------------------------------------------------
-- _≰_ - the negated order

open LinearOrderProperties public
  using
  ( ≰-respʳ-≈
  ; ≰-respˡ-≈
  ; ≰⇒>
  ; ≰⇒≥
  )

≮⇒≥ : ∀ {x y} → x ≮ y → y ≤ x
≮⇒≥ = ToStrict.≮⇒≥ Eq.sym _≈?_ reflexive linear

