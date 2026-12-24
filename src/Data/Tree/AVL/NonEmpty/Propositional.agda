------------------------------------------------------------------------
-- The Agda standard library
--
-- Non-empty AVL trees, where equality for keys is propositional equality
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsStrictLinearOrder)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)

module Data.Tree.AVL.NonEmpty.Propositional
  {k r} {Key : Set k} {_<_ : Rel Key r}
  (isStrictLinearOrder : IsStrictLinearOrder _≡_ _<_) where

open import Level using (Level; _⊔_)
open import Relation.Binary.Bundles using (StrictLinearOrder)

private
  strictLinearOrder : StrictLinearOrder _ _ _
  strictLinearOrder = record { isStrictLinearOrder = isStrictLinearOrder}
open import Data.Tree.AVL.Value (StrictLinearOrder.Eq.setoid strictLinearOrder)
import Data.Tree.AVL.NonEmpty strictLinearOrder as AVL⁺

Tree⁺ : ∀ {v} (V : Key → Set v) → Set (k ⊔ v ⊔ r)
Tree⁺ V = AVL⁺.Tree⁺ λ where
  .Value.family          → V
  .Value.respects refl t → t

open AVL⁺ hiding (Tree⁺) public
