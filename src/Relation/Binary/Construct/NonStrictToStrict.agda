------------------------------------------------------------------------
-- The Agda standard library
--
-- Conversion of _≤_ to _<_
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

open import Relation.Binary.Core using (Rel; _⇒_)

module Relation.Binary.Construct.NonStrictToStrict
  {a ℓ₁ ℓ₂} {A : Set a} (_≈_ : Rel A ℓ₁) (_≤_ : Rel A ℓ₂) where

open import Data.Product.Base as Product using (_×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (_∘_; flip; const)
open import Level using (_⊔_)
open import Relation.Binary.Definitions
  using (Antisymmetric; Asymmetric; Symmetric; Irreflexive
        ; Transitive; Trans; LeftTrans; RightTrans; Total; Decidable
        ; _Respectsʳ_; _Respectsˡ_; _Respects₂_; Trichotomous; tri≈; tri<; tri>)
open import Relation.Binary.Structures _≈_
  using (IsEquivalence; IsPartialOrder; IsStrictPartialOrder
        ; IsDecPartialOrder; IsDecStrictPartialOrder
        ; IsTotalOrder; IsStrictTotalOrder; IsDecTotalOrder)
open import Relation.Nullary.Decidable.Core as Dec using (yes; no; _×?_; ¬?)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

private
  variable
    x y : A

  infix 4  _≉_ _<′_
  _≉_ : Rel A ℓ₁
  x ≉ y = ¬ (x ≈ y)

  _<′_ : Rel A (ℓ₁ ⊔ ℓ₂)
  x <′ y = x ≤ y × x ≉ y


------------------------------------------------------------------------
-- _≤_ can be turned into _<_ as follows:

infix 4  _<_

record _<_ (x y : A) : Set (ℓ₁ ⊔ ℓ₂) where
  constructor <′⇒<
  pattern; no-eta-equality
  field
    <⇒<′ : x <′ y

open _<_ using (<⇒<′)

infixr 4 _,_
pattern _,_ x≤y x≉y = <′⇒< (x≤y Product., x≉y)

------------------------------------------------------------------------
-- Relationship between relations

<⇒≤ : _<_ ⇒ _≤_
<⇒≤ = proj₁ ∘ <⇒<′

<⇒≉ : x < y → x ≉ y
<⇒≉ = proj₂ ∘ <⇒<′

≤∧≉⇒< : x ≤ y → x ≉ y → x < y
≤∧≉⇒< = _,_

module _ (antisym : Antisymmetric _≈_ _≤_) where

  <⇒≱ : x < y → ¬ (y ≤ x)
  <⇒≱ (x≤y , x≉y) = x≉y ∘ antisym x≤y

  ≤⇒≯ : x ≤ y → ¬ (y < x)
  ≤⇒≯ = flip <⇒≱

module _ (sym : Symmetric _≈_) (reflexive : _≈_ ⇒ _≤_) where

  private
    lemma : y ≈ x → x ≤ y
    lemma = reflexive ∘ sym

  module _ (total : Total _≤_) where

    ≰⇒> :  ¬ (x ≤ y) → y < x
    ≰⇒> {x} {y} x≰y with total x y
    ... | inj₁ x≤y = contradiction x≤y x≰y
    ... | inj₂ y≤x = y≤x , x≰y ∘ lemma

    ≰⇒≥ :  ¬ (x ≤ y) → y ≤ x
    ≰⇒≥ = <⇒≤ ∘ ≰⇒>

    module _ (_≈?_ : Decidable _≈_) where

      ≮⇒≥ : ¬ (x < y) → y ≤ x
      ≮⇒≥ {x} {y} with total y x
      ... | inj₁ y≤x = const y≤x
      ... | inj₂ x≤y with x ≈? y
      ...   | yes x≈y = const (lemma x≈y)
      ...   | no  x≉y = contradiction (x≤y , x≉y)

------------------------------------------------------------------------
-- Relational properties

<-irrefl : Irreflexive _≈_ _<_
<-irrefl x≈y (_ , x≉y) = x≉y x≈y

<-trans : IsPartialOrder _≤_ → Transitive _<_
<-trans po x<y@(x≤y , _) (y≤z , _) =
  trans x≤y y≤z , <⇒≱ antisym x<y ∘ trans y≤z ∘ reflexive ∘ Eq.sym
  where open IsPartialOrder po

<-≤-trans : Symmetric _≈_ → Transitive _≤_ → Antisymmetric _≈_ _≤_ →
           _≤_ Respectsʳ _≈_ → RightTrans _<_ _≤_
<-≤-trans sym trans antisym respʳ x<y@(x≤y , _) y≤z =
  trans x≤y y≤z , <⇒≱ antisym x<y ∘ flip respʳ y≤z ∘ sym

≤-<-trans : Transitive _≤_ → Antisymmetric _≈_ _≤_ →
           _≤_ Respectsˡ _≈_ → LeftTrans _≤_ _<_
≤-<-trans trans antisym respʳ x≤y y<z@(y≤z , _) =
  trans x≤y y≤z , <⇒≱ antisym y<z ∘ flip respʳ x≤y

<-asym : Antisymmetric _≈_ _≤_ → Asymmetric _<_
<-asym antisym x<y (y≤x , _) = <⇒≱ antisym x<y y≤x

<-respˡ-≈ : Transitive _≈_ → _≤_ Respectsˡ _≈_ → _<_ Respectsˡ _≈_
<-respˡ-≈ trans respˡ y≈z (y≤x , y≉x) = respˡ y≈z y≤x , y≉x ∘ trans y≈z

<-respʳ-≈ : Symmetric _≈_ → Transitive _≈_ →
            _≤_ Respectsʳ _≈_ → _<_ Respectsʳ _≈_
<-respʳ-≈ sym trans respʳ y≈z (x≤y , x≉y) =
  respʳ y≈z x≤y , x≉y ∘ flip trans (sym y≈z)

<-resp-≈ : IsEquivalence → _≤_ Respects₂ _≈_ → _<_ Respects₂ _≈_
<-resp-≈ eq (respˡ Product., respʳ) =
  <-respˡ-≈ trans respˡ Product., <-respʳ-≈ sym trans respʳ
  where open IsEquivalence eq using (sym; trans)

<-trichotomous : Symmetric _≈_ → Decidable _≈_ →
                 Antisymmetric _≈_ _≤_ → Total _≤_ →
                 Trichotomous _≈_ _<_
<-trichotomous sym _≈?_ antisym total x y with x ≈? y
... | yes x≈y = tri≈ (<-irrefl x≈y) x≈y (<-irrefl (sym x≈y))
... | no  x≉y with total x y
...   | inj₁ x≤y = tri< (x≤y , x≉y) x≉y (x≉y ∘ antisym x≤y ∘ <⇒≤)
...   | inj₂ y≤x = tri> (x≉y ∘ flip antisym y≤x ∘ <⇒≤) x≉y (y≤x , x≉y ∘ sym)

<-decidable : Decidable _≈_ → Decidable _≤_ → Decidable _<_
<-decidable _≈?_ _≤?_ x y = Dec.map′ <′⇒< <⇒<′ (x ≤? y ×? ¬? (x ≈? y))

------------------------------------------------------------------------
-- Structures

<-isStrictPartialOrder : IsPartialOrder _≤_ →
                         IsStrictPartialOrder _<_
<-isStrictPartialOrder po = record
  { isEquivalence = isEquivalence
  ; irrefl        = <-irrefl
  ; trans         = <-trans po
  ; <-resp-≈      = <-resp-≈ isEquivalence ≤-resp-≈
  } where open IsPartialOrder po

<-isDecStrictPartialOrder : IsDecPartialOrder _≤_ →
                            IsDecStrictPartialOrder _<_
<-isDecStrictPartialOrder dpo = record
  { isStrictPartialOrder = <-isStrictPartialOrder isPartialOrder
  ; _≈?_ = _≈?_
  ; _<?_ = <-decidable _≈?_ _≤?_
  } where open IsDecPartialOrder dpo

<-isStrictTotalOrder₁ : Decidable _≈_ → IsTotalOrder _≤_ →
                        IsStrictTotalOrder _<_
<-isStrictTotalOrder₁ ≈? tot = record
  { isStrictPartialOrder = <-isStrictPartialOrder isPartialOrder
  ; compare              = <-trichotomous Eq.sym ≈? antisym total
  } where open IsTotalOrder tot

<-isStrictTotalOrder₂ : IsDecTotalOrder _≤_ →
                        IsStrictTotalOrder _<_
<-isStrictTotalOrder₂ dtot = <-isStrictTotalOrder₁ _≈?_ isTotalOrder
  where open IsDecTotalOrder dtot
