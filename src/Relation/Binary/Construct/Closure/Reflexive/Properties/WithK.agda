------------------------------------------------------------------------
-- The Agda standard library
--
-- Some properties of reflexive closures which rely on the K rule
------------------------------------------------------------------------

{-# OPTIONS --safe --with-K #-}

module Relation.Binary.Construct.Closure.Reflexive.Properties.WithK where

open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions
  using (Irrelevant; Irreflexive; Acyclic)
open import Relation.Binary.Construct.Closure.Reflexive
  using (ReflClosure; [_]; refl)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; cong)
open import Relation.Nullary.Negation.Core using (contradiction)

open import Relation.Binary.Construct.Closure.Reflexive.Properties public

module _ {a ℓ} {A : Set a} {_~_ : Rel A ℓ} (irr : Irrelevant _~_) where

  acyc-irrel :  Acyclic _~_ → Irrelevant (ReflClosure _~_)
  acyc-irrel acyc [ x∼y₁ ] [ x∼y₂ ] = cong [_] (irr x∼y₁ x∼y₂)
  acyc-irrel acyc [ x∼y ]  refl     = contradiction x∼y acyc
  acyc-irrel acyc refl     [ x∼y ]  = contradiction x∼y acyc
  acyc-irrel acyc refl     refl     = ≡.refl

  irrel : Irreflexive _≡_ _~_ → Irrelevant (ReflClosure _~_)
  irrel irrefl = acyc-irrel (irrefl ≡.refl)
