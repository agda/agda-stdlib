------------------------------------------------------------------------
-- The Agda standard library
--
-- Implementing Markov's Principle
------------------------------------------------------------------------

{-# OPTIONS --without-K #-}

module Axiom.MarkovsPrinciple.Unsafe where

open import Axiom.MarkovsPrinciple using (MarkovsPrinciple)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; map)
open import Function.Base using (_∘_; id; _$_)
open import Level using (Level)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Unary using (Pred)

private
  variable
    a p : Level
    A : Set a
    P : Pred ℕ p

------------------------------------------------------------------------
-- Proof

{-# TERMINATING #-}
markovsPrinciple : MarkovsPrinciple P
markovsPrinciple P? ¬∀¬P with P? zero
... | yes p₀ = zero , p₀
... | no ¬p₀ = map suc id $ markovsPrinciple (P? ∘ suc)
                 λ pₛ → ¬∀¬P λ where zero → ¬p₀; (suc n) → pₛ n
