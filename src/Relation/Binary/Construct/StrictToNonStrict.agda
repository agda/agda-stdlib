------------------------------------------------------------------------
-- The Agda standard library
--
-- Conversion of < to ≤, along with a number of properties
------------------------------------------------------------------------

-- Possible TODO: Prove that a conversion ≤ → < → ≤ returns a
-- relation equivalent to the original one (and similarly for
-- < → ≤ → <).

{-# OPTIONS --without-K --safe #-}

open import Relation.Binary.Core using (Rel; _⇒_)

module Relation.Binary.Construct.StrictToNonStrict
  {a ℓ₁ ℓ₂} {A : Set a}
  (_≈_ : Rel A ℓ₁) (_<_ : Rel A ℓ₂)
  where

open import Data.Product.Base using (_,_)
open import Data.Sum.Base as Sum using (inj₁; inj₂; [_,_])
open import Function.Base using (_∘_; flip; _$_)
open import Level using (_⊔_)
open import Relation.Binary.Construct.Union using (_∪_)
open import Relation.Binary.Structures
  using (IsEquivalence; IsPreorder; IsDecPreorder
        ; IsStrictPartialOrder; IsPartialOrder; IsDecPartialOrder
        ; IsStrictTotalOrder; IsTotalOrder; IsDecTotalOrder)
open import Relation.Binary.Definitions
  using (Reflexive; Irreflexive; Trans; Transitive; Symmetric; Antisymmetric
        ; _Respects₂_; _Respectsʳ_; _Respectsˡ_
        ; Decidable; Total; Trichotomous; tri<; tri≈; tri>)
  using (Trans; Transitive; Symmetric; Irreflexive; Acyclic; Antisymmetric; Decidable
        ; Total; _Respects₂_; _Respectsʳ_; _Respectsˡ_; Trichotomous; tri<; tri≈; tri>)
open import Relation.Nullary.Decidable.Core using (_⊎?_; yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

private
  variable
    x y : A
  infix 4  _≤′_
  _≤′_ = _<_ ∪ _≈_


------------------------------------------------------------------------
-- Conversion

-- _<_ can be turned into _≤_ as follows:
infix 4  _≤_

record _≤_ (x y : A) : Set (ℓ₁ ⊔ ℓ₂) where
  constructor lesseq
  pattern; no-eta-equality
  field
    lesseq⁻¹ : x ≤′ y

-- introducing these avoids having `public` re-export `inj₁`, `inj₂` from `Sum`
pattern ≤-strict p = lesseq (inj₁ p)
pattern ≤-reflexive q = lesseq (inj₂ q)

------------------------------------------------------------------------
-- The converted relations have certain properties
-- (if the original relations have certain other properties)

<⇒≤ : _<_ ⇒ _≤_
<⇒≤ = ≤-strict

reflexive : _≈_ ⇒ _≤_
reflexive = ≤-reflexive

refl : Reflexive _≈_ → Reflexive _≤_
refl rfl = reflexive rfl

module _ (≈-trans : Transitive _≈_) where
antisym′ : Symmetric _≈_ → Transitive _<_ → Acyclic _<_ →
           Antisymmetric _≈_ _≤_
antisym′ sym trans acyc = as
  where
  as : Antisymmetric _≈_ _≤_
  as (inj₂ x≈y) _          = x≈y
  as (inj₁ _)   (inj₂ y≈x) = sym y≈x
  as (inj₁ x<y) (inj₁ y<x) = contradiction y<x (acyc ∘ trans x<y)

antisym : IsEquivalence _≈_ → Transitive _<_ → Irreflexive _≈_ _<_ →
          Antisymmetric _≈_ _≤_
antisym eq trans irrefl = antisym′ Eq.sym trans (irrefl Eq.refl)
  where
  module Eq = IsEquivalence eq

trans : IsEquivalence _≈_ → _<_ Respects₂ _≈_ → Transitive _<_ →
        Transitive _≤_
trans eq (respˡ , respʳ) <-trans = tr
  where
  module Eq = IsEquivalence eq

  ≤-respʳ-≈ : _<_ Respectsʳ _≈_ → _≤_ Respectsʳ _≈_
  ≤-respʳ-≈ respʳ y′≈y (lesseq x≤y) =
    lesseq $ Sum.map (respʳ y′≈y) (flip ≈-trans y′≈y) x≤y

  ≤-respˡ-≈ : Symmetric _≈_ → _<_ Respectsˡ _≈_ → _≤_ Respectsˡ _≈_
  ≤-respˡ-≈ sym respˡ x′≈x (lesseq x≤y) =
    lesseq $ Sum.map (respˡ x′≈x) (≈-trans (sym x′≈x)) x≤y

≤-resp-≈ : IsEquivalence _≈_ → _<_ Respects₂ _≈_ → _≤_ Respects₂ _≈_
≤-resp-≈ eq (respˡ , respʳ) = ≤-respˡ-≈ Eq.trans Eq.sym respˡ , ≤-respʳ-≈ Eq.trans respʳ
  where module Eq = IsEquivalence eq

module _ (<-trans : Transitive _<_) where

  private
    <-≤′-trans : _<_ Respectsʳ _≈_ → Trans _<_ _≤′_ _<_
    <-≤′-trans respʳ x<y = [ <-trans x<y , flip respʳ x<y ]

  <-≤-trans : _<_ Respectsʳ _≈_ → Trans _<_ _≤_ _<_
  <-≤-trans respʳ x<y (lesseq x≤y) = <-≤′-trans respʳ x<y x≤y

  ≤-<-trans : _<_ Respectsˡ _≈_ → Symmetric _≈_ → Trans _≤_ _<_ _<_
  ≤-<-trans respˡ sym (lesseq x≤y) = [ <-trans , respˡ ∘ sym ] x≤y

  module _  (eq : IsEquivalence _≈_) where
    private module Eq = IsEquivalence eq

    antisym : Irreflexive _≈_ _<_ → Antisymmetric _≈_ _≤_
    antisym irrefl (lesseq x≤y) (lesseq y≤x) = as x≤y y≤x
      where
      as : Antisymmetric _≈_ _≤′_
      as (inj₂ x≈y) _          = x≈y
      as (inj₁ _)   (inj₂ y≈x) = Eq.sym y≈x
      as (inj₁ x<y) (inj₁ y<x) =
        contradiction y<x (irrefl Eq.refl ∘ <-trans x<y)

    trans : _<_ Respects₂ _≈_ → Transitive _≤_
    trans (respˡ , respʳ) (lesseq x≤y) (lesseq y≤x) = lesseq $ tr x≤y y≤x
      where
      <-≤-≤-trans : Trans _<_ _≤′_ _≤′_
      <-≤-≤-trans x<y = inj₁ ∘ <-≤′-trans respʳ x<y
      ≈-≤-trans : Trans _≈_ _≤′_ _≤′_
      ≈-≤-trans x≈y = Sum.map (respˡ (Eq.sym x≈y)) (Eq.trans x≈y)
      tr : Transitive _≤′_
      tr = [ <-≤-≤-trans , ≈-≤-trans ]

module _ (compare : Trichotomous _≈_ _<_) where

  total : Total _≤_
  total x y with compare x y
  ... | tri< x<y x≉y x≯y = inj₁ (<⇒≤ x<y)
  ... | tri≈ x≮y x≈y x≯y = inj₁ (reflexive x≈y)
  ... | tri> x≮y x≉y x>y = inj₂ (<⇒≤ x>y)

  decidable′ : Decidable _≤_
  decidable′ x y with compare x y
  ... | tri< x<y _   _ = yes (<⇒≤ x<y)
  ... | tri≈ _   x≈y _ = yes (reflexive x≈y)
  ... | tri> x≮y x≉y _ = no λ where (lesseq x≤y) → [ x≮y , x≉y ] x≤y

decidable : Decidable _≈_ → Decidable _<_ → Decidable _≤_
decidable ≈-dec <-dec x y with <-dec x y ⊎? ≈-dec x y
... | yes x≤y = yes (lesseq x≤y)
... | no x≰y = no λ where (lesseq x≤y) → x≰y x≤y


------------------------------------------------------------------------
-- Converting structures

isPreorder₁ : IsPreorder _≈_ _<_ → IsPreorder _≈_ _≤_
isPreorder₁ PO = record
  { isEquivalence = S.isEquivalence
  ; reflexive     = reflexive
  ; trans         = trans S.trans S.isEquivalence S.≲-resp-≈
  }
  where module S = IsPreorder PO

isPreorder₂ : IsStrictPartialOrder _≈_ _<_ → IsPreorder _≈_ _≤_
isPreorder₂ SPO = record
  { isEquivalence = S.isEquivalence
  ; reflexive     = reflexive
  ; trans         = trans S.trans S.isEquivalence S.<-resp-≈
  }
  where module S = IsStrictPartialOrder SPO

isDecPreorder : IsDecPreorder _≈_ _<_ → IsDecPreorder _≈_ _≤_
isDecPreorder DPO = record
  { isPreorder = isPreorder₁ S.isPreorder
  ; _≈?_ = S._≈?_
  ; _≲?_ = decidable S._≈?_ S._≲?_
  }
  where module S = IsDecPreorder DPO

isPartialOrder : IsStrictPartialOrder _≈_ _<_ → IsPartialOrder _≈_ _≤_
isPartialOrder SPO = record
  { isPreorder = isPreorder₂ SPO
  ; antisym    = antisym′ S.Eq.sym S.trans S.acyclic
  }
  where module S = IsStrictPartialOrder SPO

isTotalOrder : IsStrictTotalOrder _≈_ _<_ → IsTotalOrder _≈_ _≤_
isTotalOrder STO = record
  { isPartialOrder = isPartialOrder S.isStrictPartialOrder
  ; total          = total S.compare
  }
  where module S = IsStrictTotalOrder STO

isDecTotalOrder : IsStrictTotalOrder _≈_ _<_ → IsDecTotalOrder _≈_ _≤_
isDecTotalOrder STO = record
  { isTotalOrder = isTotalOrder STO
  ; _≈?_         = S._≈?_
  ; _≤?_         = decidable′ S.compare
  }
  where module S = IsStrictTotalOrder STO
