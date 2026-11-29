------------------------------------------------------------------------
-- The Agda standard library
--
-- Reflexive closures
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

module Relation.Binary.Construct.Closure.Reflexive where

open import Data.Unit.Base
open import Level
open import Function.Base using (_∋_)
open import Relation.Binary.Core using (Rel; _=[_]⇒_; _⇒_)
open import Relation.Binary.Definitions using (Reflexive)
open import Relation.Binary.Construct.Constant.Core using (Const)
import Relation.Binary.Construct.StrictToNonStrict
  as StrictToNonStrict
open import Relation.Binary.PropositionalEquality.Core as ≡
  using (_≡_)

private
  variable
    a ℓ ℓ₁ ℓ₂ : Level
    A B : Set a


------------------------------------------------------------------------
-- Definition

module _ {A : Set a} (R : Rel A ℓ) where

  open StrictToNonStrict (_≡_ {A = A}) R public
    using ()
    renaming (_≤_ to ReflClosure; ≤-strict to [_]; ≤-reflexive to reflexive)
  -- The reflexive closure is now `reflexive` *by definition*.

  pattern refl = reflexive ≡.refl

------------------------------------------------------------------------
-- Operations

map : ∀ {R : Rel A ℓ₁} {S : Rel B ℓ₂} {f : A → B} →
      R =[ f ]⇒ S → ReflClosure R =[ f ]⇒ ReflClosure S

map R⇒S [ xRy ] = [ R⇒S xRy ]
map R⇒S refl    = refl

------------------------------------------------------------------------
-- Properties

module _ {R : Rel A ℓ} where

  private
    variable
      x y : A
      p q : R x y

-- The reflexive closure has no effect on reflexive relations.
  drop-refl : Reflexive R → ReflClosure R ⇒ R
  drop-refl rfl [ xRy ] = xRy
  drop-refl rfl refl    = rfl

-- [_] preserves and reflects equality on proofs of R x y
  []-injective : (ReflClosure R x y ∋ [ p ]) ≡ [ q ] → p ≡ q
  []-injective ≡.refl = ≡.refl

------------------------------------------------------------------------
-- Example usage

private
  module Maybe where
    Maybe : Set a → Set a
    Maybe A = ReflClosure (Const A) tt tt

    nothing : Maybe A
    nothing = refl

    just : A → Maybe A
    just = [_]
