------------------------------------------------------------------------
-- The Agda standard library
--
-- Properties of the polymorphic unit type
-- Defines Decidable Equality and Decidable Ordering as well
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

module Data.Unit.Polymorphic.Properties where

open import Level using (Level)
open import Function.Bundles using (_↔_; mk↔)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base renaming (⊤ to ⊤*)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Nullary.Decidable using (yes)
open import Relation.Binary.Bundles
  using (Setoid; DecSetoid; Preorder; Poset; LinearOrder; DecLinearOrder)
open import Relation.Binary.Structures
  using (IsPreorder; IsPartialOrder; IsLinearOrder; IsDecLinearOrder)
open import Relation.Binary.Definitions
  using (DecidableEquality; Antisymmetric; Linear)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; trans)
open import Relation.Binary.PropositionalEquality.Properties
  using (decSetoid; setoid; isEquivalence)

private
  variable
    ℓ : Level

------------------------------------------------------------------------
-- Equality
------------------------------------------------------------------------

infix 4 _≡?_

_≡?_ : DecidableEquality (⊤ {ℓ})
_ ≡? _ = yes refl

≡-setoid : ∀ ℓ → Setoid ℓ ℓ
≡-setoid _ = setoid ⊤

≡-decSetoid : ∀ ℓ → DecSetoid ℓ ℓ
≡-decSetoid _ = decSetoid _≡?_

------------------------------------------------------------------------
-- Ordering
------------------------------------------------------------------------

≡-linear : Linear {A = ⊤ {ℓ}} _≡_
≡-linear _ _ = inj₁ refl

≡-antisym : Antisymmetric {A = ⊤ {ℓ}} _≡_ _≡_
≡-antisym p _ = p

------------------------------------------------------------------------
-- Structures

≡-isPreorder : ∀ ℓ → IsPreorder {ℓ} {_} {⊤} _≡_ _≡_
≡-isPreorder ℓ = record
  { isEquivalence = isEquivalence
  ; reflexive     = λ x → x
  ; trans         = trans
  }

≡-isPartialOrder : ∀ ℓ → IsPartialOrder {ℓ} _≡_ _≡_
≡-isPartialOrder ℓ = record
  { isPreorder = ≡-isPreorder ℓ
  ; antisym    = ≡-antisym
  }

≡-isLinearOrder : ∀ ℓ → IsLinearOrder {ℓ} _≡_ _≡_
≡-isLinearOrder ℓ = record
  { isPartialOrder = ≡-isPartialOrder ℓ
  ; linear          = ≡-linear
  }

≡-isDecLinearOrder : ∀ ℓ → IsDecLinearOrder {ℓ} _≡_ _≡_
≡-isDecLinearOrder ℓ = record
  { isLinearOrder = ≡-isLinearOrder ℓ
  ; _≈?_         = _≡?_
  ; _≤?_         = _≡?_
  }

------------------------------------------------------------------------
-- Bundles

≡-preorder : ∀ ℓ → Preorder ℓ ℓ ℓ
≡-preorder ℓ = record
  { isPreorder = ≡-isPreorder ℓ
  }

≡-poset : ∀ ℓ → Poset ℓ ℓ ℓ
≡-poset ℓ = record
  { isPartialOrder = ≡-isPartialOrder ℓ
  }

≡-linearOrder : ∀ ℓ → LinearOrder ℓ ℓ ℓ
≡-linearOrder ℓ = record
  { isLinearOrder = ≡-isLinearOrder ℓ
  }

≡-decLinearOrder : ∀ ℓ → DecLinearOrder ℓ ℓ ℓ
≡-decLinearOrder ℓ = record
  { isDecLinearOrder = ≡-isDecLinearOrder ℓ
  }

⊤↔⊤* : ⊤ {ℓ} ↔ ⊤*
⊤↔⊤* = mk↔ ((λ _ → refl) , (λ _ → refl))


------------------------------------------------------------------------
-- DEPRECATED NAMES
------------------------------------------------------------------------
-- Please use the new names as continuing support for the old names is
-- not guaranteed.

-- Version 3.0

infix 4 _≟_
_≟_ = _≡?_
{-# WARNING_ON_USAGE _≟_
"Warning: _≟_ was deprecated in v3.0.
Please use _≡?_ instead."
#-}
