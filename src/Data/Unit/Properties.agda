------------------------------------------------------------------------
-- The Agda standard library
--
-- Properties of the unit type
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

module Data.Unit.Properties where

open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (⊤)
open import Level using (0ℓ)
open import Relation.Binary.Bundles
  using (Setoid; DecSetoid; Poset; DecLinearOrder)
open import Relation.Binary.Structures
  using (IsPreorder; IsPartialOrder; IsLinearOrder; IsDecLinearOrder)
open import Relation.Binary.Definitions
  using (DecidableEquality; Linear; Antisymmetric)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; trans)
open import Relation.Binary.PropositionalEquality.Properties
  using (setoid; decSetoid; isEquivalence)
open import Relation.Nullary.Decidable.Core using (yes)
open import Relation.Nullary.Irrelevant using (Irrelevant)


------------------------------------------------------------------------
-- Irrelevancy

⊤-irrelevant : Irrelevant ⊤
⊤-irrelevant _ _ = refl

------------------------------------------------------------------------
-- Equality

infix 4 _≡?_

_≡?_ : DecidableEquality ⊤
_ ≡? _ = yes refl

≡-setoid : Setoid 0ℓ 0ℓ
≡-setoid = setoid ⊤

≡-decSetoid : DecSetoid 0ℓ 0ℓ
≡-decSetoid = decSetoid _≡?_

------------------------------------------------------------------------
-- Relational properties

≡-linear : Linear {A = ⊤} _≡_
≡-linear _ _ = inj₁ refl

≡-antisym : Antisymmetric {A = ⊤} _≡_ _≡_
≡-antisym eq _ = eq

------------------------------------------------------------------------
-- Structures

≡-isPreorder : IsPreorder {A = ⊤} _≡_ _≡_
≡-isPreorder = record
  { isEquivalence = isEquivalence
  ; reflexive     = λ x → x
  ; trans         = trans
  }

≡-isPartialOrder : IsPartialOrder _≡_ _≡_
≡-isPartialOrder = record
  { isPreorder = ≡-isPreorder
  ; antisym    = ≡-antisym
  }

≡-isLinearOrder : IsLinearOrder _≡_ _≡_
≡-isLinearOrder = record
  { isPartialOrder = ≡-isPartialOrder
  ; linear          = ≡-linear
  }

≡-isDecLinearOrder : IsDecLinearOrder _≡_ _≡_
≡-isDecLinearOrder = record
  { isLinearOrder = ≡-isLinearOrder
  ; _≈?_         = _≡?_
  ; _≤?_         = _≡?_
  }

------------------------------------------------------------------------
-- Bundles

≡-poset : Poset 0ℓ 0ℓ 0ℓ
≡-poset = record
  { isPartialOrder = ≡-isPartialOrder
  }

≡-decLinearOrder : DecLinearOrder 0ℓ 0ℓ 0ℓ
≡-decLinearOrder = record
  { isDecLinearOrder = ≡-isDecLinearOrder
  }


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
