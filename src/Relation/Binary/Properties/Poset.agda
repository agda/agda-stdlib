------------------------------------------------------------------------
-- The Agda standard library
--
-- Properties satisfied by posets
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

open import Relation.Binary.Bundles using (Poset; StrictPartialOrder)

module Relation.Binary.Properties.Poset
   {p₁ p₂ p₃} (P : Poset p₁ p₂ p₃) where

open import Data.Product.Base using (_,_)
open import Function.Base using (flip; _∘_)
open import Relation.Binary.Core using (Rel; _⇒_)
import Relation.Binary.Consequences as Consequences
  using (mono⇒cong; antimono⇒cong)
open import Relation.Binary.Definitions
  using (Asymmetric; _Respectsˡ_; _Respectsʳ_; Decidable
        ; Monotonic₁; Total; LeftTrans; RightTrans)
open import Relation.Binary.Structures
  using (IsPartialOrder; IsStrictPartialOrder; IsDecPartialOrder
        ; IsTotalOrder; IsStrictTotalOrder)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open Poset P renaming (Carrier to A)

import Relation.Binary.Construct.NonStrictToStrict _≈_ _≤_ as NonStrictToStrict
import Relation.Binary.Properties.Preorder preorder as PreorderProperties


------------------------------------------------------------------------
-- The _≥_ relation is also a poset.

open PreorderProperties public
  using () renaming
  ( converse-isPreorder to ≥-isPreorder
  ; converse-preorder   to ≥-preorder
  )

≥-isPartialOrder : IsPartialOrder _≈_ _≥_
≥-isPartialOrder = record
  { isPreorder   = ≥-isPreorder
  ; antisym      = flip antisym
  }

≥-poset : Poset p₁ p₂ p₃
≥-poset = record
  { isPartialOrder = ≥-isPartialOrder
  }

open Poset ≥-poset public
  using () renaming
  ( refl      to ≥-refl
  ; reflexive to ≥-reflexive
  ; trans     to ≥-trans
  ; antisym   to ≥-antisym
  )

------------------------------------------------------------------------
-- Negated order

≰-respˡ-≈ : _≰_ Respectsˡ _≈_
≰-respˡ-≈ x≈y = _∘ ≤-respˡ-≈ (Eq.sym x≈y)

≰-respʳ-≈ : _≰_ Respectsʳ _≈_
≰-respʳ-≈ x≈y = _∘ ≤-respʳ-≈ (Eq.sym x≈y)

------------------------------------------------------------------------
-- Partial orders can be turned into strict partial orders

open NonStrictToStrict public
  using (_<_; <⇒≤; <⇒≉; ≤∧≉⇒<)

<⇒≱ : _<_ ⇒ _≱_
<⇒≱ = NonStrictToStrict.<⇒≱ antisym

<-asym : Asymmetric _<_
<-asym = NonStrictToStrict.<-asym antisym

<-isStrictPartialOrder : IsStrictPartialOrder _≈_ _<_
<-isStrictPartialOrder = NonStrictToStrict.<-isStrictPartialOrder isPartialOrder

<-strictPartialOrder : StrictPartialOrder _ _ _
<-strictPartialOrder = record
  { isStrictPartialOrder = <-isStrictPartialOrder
  }

open StrictPartialOrder <-strictPartialOrder public
  using (_>_; _≮_; _≯_; <-resp-≈; <-respʳ-≈; <-respˡ-≈)
  renaming
  ( irrefl to <-irrefl
  ; trans  to <-trans
  )

≤-<-trans : LeftTrans _≤_ _<_
≤-<-trans = NonStrictToStrict.≤-<-trans trans antisym ≤-respˡ-≈

<-≤-trans : RightTrans _<_ _≤_
<-≤-trans = NonStrictToStrict.<-≤-trans Eq.sym trans antisym ≤-respʳ-≈

≤⇒≯ : _≤_ ⇒ _≯_
≤⇒≯ = NonStrictToStrict.≤⇒≯ antisym

≰⇒> : Total _≤_ → _≰_ ⇒ _>_
≰⇒> = NonStrictToStrict.≰⇒> Eq.sym reflexive

≰⇒≥ : Total _≤_ → _≰_ ⇒ _≥_
≰⇒≥ = NonStrictToStrict.≰⇒≥ Eq.sym reflexive

≮⇒≥ : Total _≤_ → Decidable _≈_ → _≮_ ⇒ _≥_
≮⇒≥ = NonStrictToStrict.≮⇒≥ Eq.sym reflexive

------------------------------------------------------------------------
-- If ≤ is decidable then so is ≈

module _ (_≤?_ : Decidable _≤_) where

  ≤-dec⇒≈-dec : Decidable _≈_
  ≤-dec⇒≈-dec x y with x ≤? y | y ≤? x
  ... | yes x≤y | yes y≤x = yes (antisym x≤y y≤x)
  ... | yes x≤y | no  y≰x = no λ x≈y → contradiction (reflexive (Eq.sym x≈y)) y≰x
  ... | no  x≰y | _       = no λ x≈y → contradiction (reflexive x≈y) x≰y

  ≤-dec⇒isDecPartialOrder : IsDecPartialOrder _≈_ _≤_
  ≤-dec⇒isDecPartialOrder = record
    { isPartialOrder = isPartialOrder
    ; _≈?_           = ≤-dec⇒≈-dec
    ; _≤?_           = _≤?_
    }

  <-isStrictTotalOrder : IsTotalOrder _≈_ _≤_ → IsStrictTotalOrder _≈_ _<_
  <-isStrictTotalOrder = NonStrictToStrict.<-isStrictTotalOrder₁ ≤-dec⇒≈-dec


------------------------------------------------------------------------
-- Other properties

mono⇒cong : ∀ {f} → Monotonic₁ _≤_ _≤_ f → Monotonic₁ _≈_ _≈_ f
mono⇒cong = Consequences.mono⇒cong _≈_ _≈_ Eq.sym reflexive antisym

antimono⇒cong : ∀ {f} → Monotonic₁ _≤_ _≥_ f → Monotonic₁ _≈_ _≈_ f
antimono⇒cong = Consequences.antimono⇒cong _≈_ _≈_ Eq.sym reflexive antisym
