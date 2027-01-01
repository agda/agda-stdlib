------------------------------------------------------------------------
-- The Agda standard library
--
-- Markov's Principle for Decidable predicates on ℕ
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe  #-}

module Axiom.MarkovsPrinciple where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃)
open import Level using (Level)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Unary using (Pred; Decidable)

private
  variable
    p : Level


------------------------------------------------------------------------
-- Definition

MarkovsPrinciple : Pred (Pred ℕ p) p
MarkovsPrinciple P = Decidable P → ¬ (∀ n → ¬ P n) → ∃ P

