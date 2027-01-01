------------------------------------------------------------------------
-- The Agda standard library
--
-- Typeclasses for use with instance arguments
------------------------------------------------------------------------

{-# OPTIONS --without-K --safe #-}

module Relation.Binary.TypeClasses where

open import Relation.Binary.Structures using (IsDecEquivalence; IsDecLinearOrder) public

open IsDecEquivalence {{...}} using (_≈?_) public
open IsDecLinearOrder {{...}} using (_≤?_) public
