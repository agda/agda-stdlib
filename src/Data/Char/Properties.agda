------------------------------------------------------------------------
-- The Agda standard library
--
-- Properties of operations on characters
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

module Data.Char.Properties where

open import Data.Bool.Base using (Bool)
open import Data.Char.BaseALT as Char using (Char; _≈_; _≉_; _<_; _≤_; toℕ)
import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_)
import Data.Nat.Properties as ℕ
  using (_<?_; <-cmp; <-isStrictPartialOrder; <-isStrictTotalOrder
        ; <-strictPartialOrder; <-strictTotalOrder; <-irrefl; <-trans; <-asym
        ; _≡?_)
open import Data.Product.Base using (_,_)
open import Function.Base using (const; _∘′_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (map′; isYes)
open import Relation.Binary.Core using (_⇒_)
open import Relation.Binary.Bundles
  using (Setoid; DecSetoid; StrictPartialOrder; DecStrictPartialOrder; StrictTotalOrder; Preorder
        ; Poset; DecPoset)
open import Relation.Binary.Structures
  using (IsDecEquivalence; IsStrictPartialOrder; IsDecStrictPartialOrder; IsStrictTotalOrder
        ; IsPreorder; IsPartialOrder; IsDecPartialOrder; IsEquivalence)
open import Relation.Binary.Definitions
  using (Decidable; DecidableEquality; Trichotomous; Irreflexive
        ; Transitive; Asymmetric; Antisymmetric; Symmetric; Substitutive
        ; Reflexive; tri<; tri≈; tri>)
import Relation.Binary.Construct.On as On
  using (setoid; decSetoid
        ; decidable; transitive; asymmetric; isStrictPartialOrder
        ; isStrictTotalOrder; strictPartialOrder; strictTotalOrder)
import Relation.Binary.Construct.Closure.ReflexiveALT as Refl
  using (reflexive)
import Relation.Binary.Construct.Closure.Reflexive.PropertiesALT as Refl
  using (trans; antisym; decidable; isDecPartialOrder)
open import Relation.Binary.PropositionalEquality.Core as ≡
  using (_≡_; _≢_; refl; cong; sym; trans; subst)
import Relation.Binary.PropositionalEquality.Properties as ≡ using
  (isDecEquivalence; setoid; decSetoid; isEquivalence)

------------------------------------------------------------------------
-- Primitive properties

open import Agda.Builtin.Char.Properties
  renaming ( primCharToNatInjective to toℕ-injective)
  public

------------------------------------------------------------------------
-- Properties of _≈_

≈⇒≡ : _≈_ ⇒ _≡_
≈⇒≡ = toℕ-injective _ _

≉⇒≢ : _≉_ ⇒ _≢_
≉⇒≢ p refl = p refl

≈-reflexive : _≡_ ⇒ _≈_
≈-reflexive = cong toℕ

infix 4 _≈?_
_≈?_ : Decidable _≈_
x ≈? y = toℕ x ℕ.≡? toℕ y

------------------------------------------------------------------------
-- Properties of _≡_

infix 4 _≡?_
_≡?_ : DecidableEquality Char
x ≡? y = map′ ≈⇒≡ ≈-reflexive (x ≈? y)

decSetoid : DecSetoid _ _
decSetoid = ≡.decSetoid _≡?_

-- re-export sub-bundles/structures

open DecSetoid decSetoid public
  using (setoid; isDecEquivalence)

------------------------------------------------------------------------
-- Boolean equality test.
--
-- Why is the definition _≡ᵇ_ = primCharEquality not used? One reason
-- is that the present definition can sometimes improve type
-- inference, at least with the version of Agda that is current at the
-- time of writing: see unit-test below.

infix 4 _≡ᵇ_
_≡ᵇ_ : Char → Char → Bool
c₁ ≡ᵇ c₂ = isYes (c₁ ≡? c₂)

private

  -- The following unit test does not type-check (at the time of
  -- writing) if _≡ᵇ_ is replaced by primCharEquality.

  data P : (Char → Bool) → Set where
    MkP : (c : Char) → P (c ≡ᵇ_)

  unit-test : P ('x' ≡ᵇ_)
  unit-test = MkP _


------------------------------------------------------------------------
-- Properties of _≈ᵢ_

≈ᵢ-decSetoid : DecSetoid _ _
≈ᵢ-decSetoid = On.decSetoid decSetoid Char.toLower

-- re-export sub-bundles/structures
open DecSetoid ≈ᵢ-decSetoid public
  using ()
  renaming (setoid to ≈ᵢ-setoid)

------------------------------------------------------------------------
-- Properties of _<_

infix 4 _<?_
_<?_ : Decidable _<_
_<?_ = On.decidable toℕ ℕ._<_ ℕ._<?_

<-cmp : Trichotomous _≡_ _<_
<-cmp c d with ℕ.<-cmp (toℕ c) (toℕ d)
... | tri< lt ¬eq ¬gt = tri< lt (≉⇒≢ ¬eq) ¬gt
... | tri≈ ¬lt eq ¬gt = tri≈ ¬lt (≈⇒≡ eq) ¬gt
... | tri> ¬lt ¬eq gt = tri> ¬lt (≉⇒≢ ¬eq) gt

<-irrefl : Irreflexive _≡_ _<_
<-irrefl = ℕ.<-irrefl ∘′ cong toℕ

<-trans : Transitive _<_
<-trans {c} {d} {e} = On.transitive toℕ ℕ._<_ ℕ.<-trans {c} {d} {e}

<-asym : Asymmetric _<_
<-asym {c} {d} = On.asymmetric toℕ ℕ._<_ ℕ.<-asym {c} {d}

<-isStrictPartialOrder : IsStrictPartialOrder _≡_ _<_
<-isStrictPartialOrder = record
  { isEquivalence = ≡.isEquivalence
  ; irrefl        = <-irrefl
  ; trans         = λ {a} {b} {c} → <-trans {a} {b} {c}
  ; <-resp-≈      = (λ {c} → ≡.subst (_< c))
                  , (λ {c} → ≡.subst (c <_))
  }

<-isDecStrictPartialOrder : IsDecStrictPartialOrder _≡_ _<_
<-isDecStrictPartialOrder = record
  { isStrictPartialOrder = <-isStrictPartialOrder
  ; _≈?_ = _≡?_
  ; _<?_ = _<?_
  }

<-isStrictTotalOrder : IsStrictTotalOrder _≡_ _<_
<-isStrictTotalOrder = record
  { isStrictPartialOrder = <-isStrictPartialOrder
  ; compare              = <-cmp
  }

<-strictPartialOrder : StrictPartialOrder _ _ _
<-strictPartialOrder = record
  { isStrictPartialOrder = <-isStrictPartialOrder
  }

<-decStrictPartialOrder : DecStrictPartialOrder _ _ _
<-decStrictPartialOrder = record
  { isDecStrictPartialOrder = <-isDecStrictPartialOrder
  }

<-strictTotalOrder : StrictTotalOrder _ _ _
<-strictTotalOrder = record
  { isStrictTotalOrder = <-isStrictTotalOrder
  }

------------------------------------------------------------------------
-- Properties of _≤_

≤-isDecPartialOrder : IsDecPartialOrder _≡_ _≤_
≤-isDecPartialOrder = Refl.isDecPartialOrder <-isDecStrictPartialOrder

≤-decPoset : DecPoset _ _ _
≤-decPoset = record { isDecPartialOrder = ≤-isDecPartialOrder }

-- re-export sub-bundles/structures

open DecPoset ≤-decPoset public
  using (_≤?_)
  renaming (poset to ≤-poset; preorder to ≤-preorder
           ; isPartialOrder to ≤-isPartialOrder
           ; isPreorder to ≤-isPreorder
           ; antisym to ≤-antisym
           ; trans to ≤-trans
           ; reflexive to ≤-reflexive
           )

------------------------------------------------------------------------
-- DEPRECATED NAMES
------------------------------------------------------------------------
-- Please use the new names as continuing support for the old names is
-- not guaranteed.

-- Version 3.0

infix 4 _≟_ _==_
_≟_ = _≡?_
{-# WARNING_ON_USAGE _≟_
"Warning: _≟_ was deprecated in v3.0.
Please use _≡?_ instead."
#-}

_==_ : Char → Char → Bool
_==_ = _≡ᵇ_
{-# WARNING_ON_USAGE _==_
"Warning: _==_ was deprecated in v3.0.
Please use _≡ᵇ_ instead."
#-}
