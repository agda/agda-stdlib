# Version 3.0

The library has been tested using Agda 2.8.0 and Agda 2.9.0.

## Highlights

- Modules that previously used `--cubical-compatible` once again use
  `--without-K`.

- The notation for `Decidable` relations has been (partially) standardised: thus
  - `_≡?_` (at `infix 4`) for `DecidableEquality`
  - `_≈?_` (ditto.) for the general `IsDecEquivalence`

  At present, the old fieldname `_≟_` has been retained, in order to avoid a
  non-backwards compatible/breaking change of fieldname, which will plan to do
  in Version 3.0, with accompanying deprecation of that name, against its
  eventual removal in subsequent versions.

  The change leads to a number of (trivial) renamings/deprecations, others more
  substantive in `Data.{Nat|Fin}.Properties` for the concrete datatypes, which
  are summarised below, but are not each documented for all affected modules.

- Any v1.x deprecation has been removed entirely. This involves the removal of
  modules:
  - `Algebra.FunctionProperties.Consequences.Core`
  - `Algebra.FunctionProperties.Consequences.Propositional`
  - `Algebra.FunctionProperties.Consequences`
  - `Algebra.Operations.CommutativeMonoid`
  - `Algebra.Operations.Ring`
  - `Algebra.Operations.Semiring`
  - `Data.AVL.Indexed.WithK`
  - `Data.AVL.NonEmpty.Propositional`
  - `Data.AVL.Height`
  - `Data.AVL.Indexed`
  - `Data.AVL.IndexedMap`
  - `Data.AVL.Key`
  - `Data.AVL.Map`
  - `Data.AVL.NonEmpty`
  - `Data.AVL.Value`
  - `Data.AVL`
  - `Foreign.Haskell.Maybe`
  - `Relation.Binary.OrderMorphism`
  - `Text.Tree.Linear`
  - `Strict`

  Several Definitions from other modules have also been removed.

## Bug-fixes

- In `Algebra.Apartness.Structures`, renamed `sym` from `IsApartnessRelation` to
  `#-sym` in order to avoid overloaded projection. The field names `irrefl` and
  `cotrans` are similarly renamed for the sake of consistency.

- Removed unnecessary parameter `zero : Zero 0# *` from
  `Algebra.Structures.IsNonAssociativeRing`.

- Fix a bug in `Data.List.Base`'s `linesBy` (the last empty line would be
  dropped).

- [issue #3003](https://github.com/agda/agda-stdlib/issues/3003) Uncorrected,
  the existing axiomatisation of `Algebra.Structures.IsKleeneAlgebra` meant that
  it was possible to prove that `0# ⋆ ≈ 1#`. As a consequence, the axioms have
  been corrected so that fields `starExpansive` and `starDestructive` now refer
  to the partial order relation `_≤_`, which is defined in-place, but only
  depends on the `+-isCommutativeBand` substructure.

  As a further knock-on consequence, module `Algebra.Properties.KleeneAlgebra`
  has been completely rewritten in order to accommodate the new axiomatisation.

- [issue #3128](https://github.com/agda/agda-stdlib/issues/3128)
  `Data.Sum.Effectful.Left.Transformer.choice` corrected to choose between its
  two arguments, rather than simply copy its first argument. The PR fixing this
  also systematically makes better use of `variable`s, incorporating upstream
  changes to avoid name shadowing in argument telescopes.

- Refactored `Function.Bundles` to export `equivalence`, `toFunction`, and
  `fromFunction` from `*Inverse` with corresponding deprecations in
  `Function.Properties.Inverse`.

- [issue #3155](https://github.com/agda/agda-stdlib/issues/3155) Exposed the
  `≡-syntax` combinators for `Relation.Binary.Reasoning.MultiSetoid`.

- In `Reflection.TCM`, add `declareData` and `defineData` to the public import
  list of `Builtin`. This removes the need to import them manually from
  `Agda.Builtin.Reflection`.

## Non-backwards compatible changes

- [issue #1905](https://github.com/agda/agda-stdlib/issues/1905) The definition
  of `Algebra.Bundles.BoundedLattice` as a synonym for
  `IdempotentCommutativeMonoid` has been removed. The bundled definitions
  `BoundedMeetSemilattice` and `BoundedJoinSemilattice` have been retained under
  `Algebra.Lattice.Bundles`, along with `(Is)BoundedLattice` under
  `Relation.Binary.Lattice.{Structures|Bundles}`.

- [issue #2587](https://github.com/agda/agda-stdlib/issues/2587) The definitions
  of `Algebra.Structures.IsHeyting*` and `Algebra.Bundles.Heyting*` have been
  refactored, together with that of `Relation.Binary.Definitions.Tight` on which
  they depend. Specifically:
  - `Tight _≈_ _#_` has been redefined as `∀ x y → ¬ x # y → x ≈ y`, dropping
    the redundant second conjunct, because it is equivalent to
    `Irreflexive _≈_ _#_`.
  - new definitions: `(Is)TightApartnessRelation` structure/bundle, exploiting
    the above redefinition.
  - the definition of `IsHeytingCommutativeRing` now drops the properties of
    invertibility, `#⇒invertible` and `invertible⇒#`, in favour of moving them
    to `IsHeytingField`.
  - both `Heyting*` algebraic structure/bundles have been redefined to base off
    an underlying `TightApartnessRelation`.
  - both also further require `_+_`/`_*_` to be `StronglyExtensional` wrt `_#_`,
    definition introduced in `Algebra.Apartness.Definitions` below.

- A major overhaul of the `Function` hierarchy sees the systematic development
  and use of the theory of the left inverse `from` to a given `Surjective`
  function `to`, as a consequence of which we can achieve full symmetry of
  `Bijection`, in `Function.Properties.Bijection`/`Function.Construct.Symmetry`,
  rather than the restricted versions considered to date. NB. this is
  non-backwards compatible because the types of various properties are now
  sharper, and some previous lemmas are no longer present, due to the complexity
  their deprecation would entail. Specifically:
  - `Function.Construct.Symmetry.isBijection` no longer requires the hypothesis
    `Congruent ≈₂ ≈₁ f⁻¹` for `f⁻¹ = B.from`.
  - `Function.Construct.Symmetry.isBijection-≡` is now redundant, as an instance
    of the above lemma, so has been deleted.
  - Similarly, `Function.Construct.Symmetry.bijection` no longer requires a
    `Congruent` hypothesis, and `Function.Construct.Symmetry.bijection-≡` is now
    redundant/deleted.
  - `Function.Properties.Bijection.sym-≡` is now redundant as an instance of a
    fully general symmetry property `Function.Properties.Bijection.sym`, hence
    also deleted.

- A further minor refactoring of the `Function` hierarchy restores the division
  of `Function.Definitions`, with the relational/implicational definitions of
  `Injective` etc. which are parametetrised on source/target 'equality'
  relations remaining as `Definitions`, in line with `Algebra.Definitions` and
  `Algebra.Structures`, while the former `Strictly*` properties, defined wrt a
  _single_ relation, are factored out as `Function.Definitions.Strictly`. The
  change is not backwards compatible, as both the parametrisation of the modules
  has changed, and definitions `StrictlySurjective` should now be imported
  _qualified_ as eg `Strictly.Surjective` from an import
  `import Function.Definitions.Strictly as Strictly`.

- The notation for `Decidable` relations has been (partially) standardised: thus
  - `_≡?_` (at `infix 4`) for `DecidableEquality`
  - `_≈?_` (ditto.) for the fieldname of the general `IsDecEquivalence`

  Despite being non-backwards compatible, because a fieldname has changed, the
  old notation `_≟_` (which was used for both of the above) has been retained,
  but deprecated. This leads to a large amount of (trivial) deprecations, in
  addition to the substantive one under `Relation.Binary.Structures`, and in
  `Data.{Nat|Fin}.Properties` for the concrete datatypes. These deprecations are
  summarised below, but are not each documented for each affected module.

- [issue #1436](https://github.com/agda/agda-stdlib/issues/1436) The definitions
  of `LeftCancellative`/`RightCancellative` in `Algebra.Definitions` have been
  altered to make the quantification for each argument explicit. The definitions
  of `AlmostLeftCancellative`/`AlmostRightCancellative` have also been changed
  to rephrase them in 'positive' logical terms. These definitions have been
  propagated through the numeric types `X` in `Data.X.Properties`. As part of
  this refactoring, lemmas in
  `Algebra.Properties.CancellativeCommutativeSemiring` no longer require a
  `Decidable _≈_` hypothesis.

- [issue #2471](https://github.com/agda/agda-stdlib/issues/2471) In
  `Relation.Binary.Definitions`, the left/right order of the components of
  `_Respects₂_` have been swapped. Previously the position of the `_Respectsˡ_`
  (respects left) component was placed on the _right_ hand side of the pair and
  `_Respectsʳ_` (respects right) was placed on the _left_ hand side of the pair.
  By switching them the names are now consistent with their location.

- [issue #2547](https://github.com/agda/agda-stdlib/issues/2547) The names of
  the _implicit_ binders in the following definitions have been rectified to be
  consistent with the rest of `Relation.Binary.Definitions`: `Transitive`,
  `Antisym`, and `Antisymmetric`.

- [Issue #2548](https://github.com/agda/agda-stdlib/issues/2458) Consistent with
  other names (such as `∙-cong`, `ε-homo` etc.) in `Algebra.*`, the field name
  of the basic homomorphism property `homo` in
  `Algebra.Morphism.Structures.IsMagmaHomomorphism` has been renamed to
  `∙-homo`.

- [issue #2581](https://github.com/agda/agda-stdlib/issues/2581) The definition
  of `Adjoint` in `Relation.Binary.Definitions` has been altered to be the
  conjunction of two universally quantified `Half*Adjoint` properties, rather
  than to be a universally quantified conjunction, for better compatibility with
  `Function.Definitions`.

- [Issue #3022](https://github.com/agda/agda-stdlib/issues/3022) The previous
  development of rose trees has been refactored to make the definitions `safe`
  wrt termination checking etc. by avoiding the use of `sized-types`, at the
  cost of a little extra plumbing.

  ```
  Data.Tree.Rose
  Data.Tree.Rose.Properties
  Data.Tree.Rose.Show
  ```

- `^-semigroup-morphism` and `^-monoid-morphism` in `Data.Nat.Properties`
  deprecated below as part of removing v1.x-era deprecations, have moreover had
  their definitions and signatures updated to use `IsMagmaHomomorphism` and
  `IsMonoidHomomorphism` respectively

- In `Data.List.Base`: the function definition `[_]` has been turned into a
  `pattern` synonym, with a companion function definition `singleton` instead.
  Similarly for `Data.List.NonEmpty.Base`, `Data.List.Fresh.NonEmpty`, and also
  `Data.DifferenceList.Base`, where the notation `[_]` is introduced as
  `syntax`.

- In `Data.List.DifferenceList.Base`: `take` and `drop` are deprecated because
  they do not have a lawful relationship to their `Data.List` counterparts.
  Consider using `viaList` if you want a lawful lifting of `take` or `drop`.

- [Issue #2319](https://github.com/agda/agda-stdlib/issues/2319) The custom
  syntax for `swap` and `prep` steps in `PermutationReasoning`, defined in
  `Data.List.Relation.Binary.Permutation.{Propositional|Setoid}`, has been
  removed.

- In `Data.Tree.AVL.Indexed.Relation.Unary.Any.Properties.Insert`:
  `insertWith-just` is strengthened to prevent the possibility of `insertWith`
  ignoring the old value.

- In `Data.Product.Relation.Binary.Pointwise.Dependent`, the universe level of
  the `record POINTWISE` has been lowered to `ℓ₁ ⊔ ℓ₂` given the universe levels
  `ℓ₁`, resp. `ℓ₂` of the argument relations `_R₁_`, resp. `_R₂_`.

- [Issue #3127](https://github.com/agda/agda-stdlib/pull/3127) Following an
  upstream breaking change prompted by a proof of false
  ([Agda Issue #8557](https://github.com/agda/agda/issues/8557), `Irrelevant`
  cannot be proved to be a monad within `--safe` anymore. Correspondingly, the
  relevant definitions have been moved to the new module
  `Data.Irrelevant.Unsafe`.

- [Issue #2553](https://github.com/agda/agda-stdlib/issues/2553) The operations
  `Data.List.Base.{sum|product|and|or|all|any}` have been removed in favour of
  the corresponding definitions and properties under `Data.Nat.ListAction` and
  `Data.Bool.ListAction`.

- [Issue #2807](https://github.com/agda/agda-stdlib/issues/2807) The orientation
  of the equations `-‿distribˡ-*` and `-‿distribʳ-*` in
  `Algebra.Properties.RingWithoutOne` has been flipped, streamlining their use
  throughout the library.

- The lemma `Algebra.Morphism.Consequences.homomorphic₂-inv` has been simplified
  to remove the `Congruent` hypothesis.

## Minor improvements

- [Issue #2502](https://github.com/agda/agda-stdlib/issues/2502) The module
  `Algebra.Consequences.Base` now takes the underlying equality relation as an
  additional top-level parameter, with slightly improved ergonomics wrt
  subsequent imports by clients, as well as streamlined internals. Moreover, it
  now has the implicit parameters of its internal modules lifted out as global
  `variable`s.

- [Issue #2519](https://github.com/agda/agda-stdlib/issues/2519) The definition
  of `Data.Bool.Base._≤_` has been refactored to have an explicit `≤-reflexive`
  constructor, with `b≤b` redefined as a `pattern` synonym. This follows the
  design principle that, under the `--without-K` flag, `data` definitions should
  not have repeated indices, and thereby avoid potential stuck unification
  during pattern matching (example due to Shu-Hung You).

- The definitions in `Function.Consequences.Propositional` of the form
  `strictlyX⇒X` have been streamlined via pattern-matching on `refl`, rather
  than defined by delegation to `Function.Consequences.Setoid` and the use of
  `cong`.

- [Issue #3016](https://github.com/agda/agda-stdlib/issues/3016)
  `Data.List.Relation.Binary.Permutation.Setoid.Properties.foldr-commMonoid` now
  moves to `Data.List.Effectful.Foldable`, where it better belongs, for the sake
  both of the dependency graph, and of incorporating the refactoring of that
  module to make use of the addition of `Data.List.Base.foldMap` and its
  properties.

- The definitions in `Relation.Binary.Construct.Union` have been made more
  `Level`-polymorphic.

- In `Induction.WellFounded`, the final parameter of `Acc` has been changed to
  an index.

## Deprecated modules

## Deprecated names

- In `Algebra.Apartness.Properties.HeytingCommutativeRing`:

  ```agda
  x-0≈x  ↦   Algebra.Properties.Ring.x-0#≈x
  #-sym  ↦   Algebra.Apartness.Structures.IsHeytingCommutativeRing.#-sym
  ```

- In `Algebra.Definitions`:

  ```agda
  StarLeftExpansive     ↦  Relation.Binary.Definitions.KleeneAlgebra.StarLeftExpansive
  StarRightExpansive    ↦  Relation.Binary.Definitions.KleeneAlgebra.StarRightExpansive
  StarExpansive         ↦  Relation.Binary.Definitions.KleeneAlgebra.StarExpansive
  StarLeftDestructive   ↦  Relation.Binary.Definitions.KleeneAlgebra.StarLeftDestructive
  StarRightDestructive  ↦  Relation.Binary.Definitions.KleeneAlgebra.StarRightDestructive
  StarDestructive       ↦  Relation.Binary.Definitions.KleeneAlgebra.StarDestructive
  ```

- In `Algebra.Morphism.Structures`:

  ```agda
  homo  ↦  ∙-homo
  ```

- In `Algebra.Properties.CancellativeCommutativeSemiring`:

  ```agda
  *-almostCancelʳ  ↦  Algebra.Structures.IsCancellativeCommutativeSemiring.*-cancelʳ-nonZero
  ```

- In `Data.DifferenceList.Base`:

  ```agda
  lift ↦ _++_
  ```

- In `Data.Fin.Properties`:

  ```agda
  _≟_      ↦  _≡?_
  inj⇒≟    ↦  inj⇒≡?
  ≟-≡      ↦  ≡?-≡
  ≟-≡-refl ↦  ≡?-≡-refl
  ≟-≢      ↦  ≡?-≢
  ```

- In `Data.Integer.GCD`:

  ```agda
  gcd[0,0]≡0 ↦ gcd[i,i]≡∣i∣
  ```

- In `Data.Irrelevant`:

  ```agda
  λ∙⁻ ↦ _$⁺_
  λ∙⁺ ↦ _$⁻_
  ```

- In `Data.List.Relation.Binary.Permutation.Setoid.Properties`:

  ```agda
  foldr-commMonoid  ↦  Data.List.Effectful.Foldable.foldr-congruent
  ```

- In `Data.Nat.GCD`:

  ```agda
  gcd[0,0]≡0 ↦ gcd[n,n]≡n
  ```

- In `Data.Nat.Properties`:

  ```agda
  _≟_                  ↦   _≡?_
  ≟-diag               ↦   ≡?-≡
  ≟-≡                  ↦   ≡?-≢
  ≟?-≡-refl            ↦   ≡?-≡-refl
  ^-semigroup-morphism ↦   ^-isMagmaHomomorphism
  ^-monoid-morphism    ↦   ^-isMonoidHomomorphism
  ```

- In `Effect.Monad.Partiality`:

  ```agda
  _≟-Kind_     ↦   _≡?-Kind_
  ```

- In `Function.Bundles.Surjection`:

  ```agda
  to⁻      ↦  Function.Structures.IsSurjection.from
  to∘to⁻   ↦  Function.Structures.IsSurjection.strictlyInverseˡ
  ```

- In `Function.Properties.Bijection`:

  ```agda
  sym-≡   ↦  sym
  ```

- In `Function.Properties.Inverse`:

  ```agda
  toFunction      ↦  Function.Bundles.Inverse.toFunction
  fromFunction    ↦  Function.Bundles.Inverse.fromFunction
  ```

- In `Function.Properties.Surjection`:

  ```agda
  injective⇒to⁻-cong   ↦  Function.Bundles.Bijection.from-cong
  ```

- In `Reflection.AST.AlphaEquality`:

  ```agda
  ≟⇒α     ↦   ≡?⇒α
  ```

- In `Relation.Binary.PropositionalEquality`:

  ```agda
  ≡-≟-identity     ↦   ≡-≡?-identity
  ≢-≟-identity     ↦   ≢-≡?-identity
  ```

- In `Relation.Nary`:
  ```agda
  ≟-mapₙ     ↦   ≡?-mapₙ
  ```

## New modules

- `Algebra.Apartness.Consequences`, relationships between definitions, given
  properties of a given apartness relation, notably `Cotransitive _#_`.

- `Algebra.Apartness.Definitions`, properties of algebraic operations wrt a
  given apartness relation `_#_`.

- `Algebra.Apartness.Properties.HeytingField`, refactoring the existing
  `Algebra.Apartness.Properties.HeytingCommutativeRing`.

- `Algebra.Properties.KleeneAlgebra` has been completely rewritten.

- `Algebra.Solver.Ring.IntegralCoefficients` for a generic solver for rings with
  integral coefficients.

- `Codata.Guarded.Stream.Relation.Unary.Linked` for a proof that each pair of
  consecutive elements of a stream are related.

- `Data.Bool.ListAction.Properties` for properties of conjunction and
  disjunction of lists.

- `Data.DifferenceList` has been refactored to reexport the contents of two new
  modules:
  - `Data.DifferenceList.Base`
  - `Data.DifferenceList.Properties`

- `Data.Product.Nary.NonDependent.Properties` for properties of nondependent
  heterogeneous N-ary products.

- `Data.Rational.ListAction` for sums and products of lists of rational numbers.

- `Data.Rational.ListAction.Properties` for the properties of sums and products
  of lists of rational numbers.

- A new type of lists that grow on the right. This is typically useful to model
  contexts of typing rules or type accumulators that need to be reversed in the
  base case.

  ```
  Data.SnocList.Base
  ```

- A namespace for the (unsafe) use of `sized-types` to define rose trees and
  their associated operations, previously defined under `Data.Tree`, with the
  intention of migrating all such uses of sized datatypes here.

  ```
  Data.Sized
  Data.Sized.Tree
  ```

  Correspondingly, the previous development of rose trees has been refactored to
  make the definitions `safe` wrt termination checking etc.

  ```
  Data.Tree.Rose
  Data.Tree.Rose.Properties
  Data.Tree.Rose.Show
  ```

- `Data.Tree.AVL.Indexed.Relation.Unary.Any.Properties.ToList` adds properties
  of the AVL's operator `toList`: `toList⁺` and `toList⁻`.

- `Function.Definitions.Strictly`, factoring out the former `Strictly*`
  definitions in `Function.Definitions`, now available as

  ```
  Strictly.Surjective
  Strictly.Inverseˡ
  Strictly.Inverseʳ
  ```

- `Relation.Binary.Lattice.Properties.BooleanAlgebra` is currently a stub,
  exporting only the underlying `HeytingAlgebra` properties.

## Additions to existing modules

- In `Algebra.Apartness.Bundles.HeytingCommutativeRing`:

  ```agda
  TightApartnessRelation c ℓ₁ ℓ₂ : Set _
  ```

- In `Algebra.Apartness.Structures.IsHeytingCommutativeRing`:

  ```agda
  IsTightApartnessRelation _≈_ _#_ : Set _
  +-stronglyExtensional : StronglyExtensional _#_ _+_
  *-stronglyExtensional : StronglyExtensional _#_ _*_
  ```

- In `Algebra.Consequences.Base`:

  ```agda
  almost⇒exceptˡ : _AlmostLeftCancellative′_ _≈_ P _•_ →
                   Except_LeftCancellative_ _≈_ P _•_
  almost⇒exceptʳ : _AlmostRightCancellative′_ _≈_ P _•_ →
                   Except_RightCancellative_ _≈_ P _•_
  except⇒almostˡ : Decidable P → Except_LeftCancellative_ _≈_ P _•_ →
                   _AlmostLeftCancellative′_ _≈_ P _•_
  except⇒almostʳ : Decidable P → Except_RightCancellative_ _≈_ P _•_ →
                   _AlmostRightCancellative′_ _≈_ P _•_
  ```

- In `Algebra.Consequences.Setoid`:

  ```agda
  comm∧cancelAtˡ⇒cancelAtʳ : LeftCancellativeAt x _∙_ → RightCancellativeAt x _∙_
  comm∧cancelAtʳ⇒cancelAtˡ : RightCancellativeAt x _∙_ → LeftCancellativeAt x _∙_
  ```

- In `Algebra.Definitions`:

  ```agda
  LeftCancellativeAt           : A → Op₂ A → Set _
  RightCancellativeAt          : A → Op₂ A → Set _
  _AlmostLeftCancellative′_    : (P : Pred A p) → Op₂ A → Set _
  Provided_LeftCancellative_   : (P : Pred A p) → Op₂ A → Set _
  Except_LeftCancellative_     : (P : Pred A p) → Op₂ A → Set _
  _AlmostRightCancellative′_   : (P : Pred A p) → Op₂ A → Set _
  Provided_RightCancellative_  : (P : Pred A p) → Op₂ A → Set _
  Except_RightCancellative_    : (P : Pred A p) → Op₂ A → Set _
  ```

- In `Algebra.Lattice.Bundles.Raw`:

  ```agda
  record RawBoundedLattice c ℓ : Set (suc (c ⊔ ℓ))
  record RawHeytingAlgebra c ℓ : Set (suc (c ⊔ ℓ))
  record RawBooleanAlgebra c ℓ : Set (suc (c ⊔ ℓ))
  ```

- In `Algebra.Properties.AbelianGroup`:

  ```agda
  x-ε≈x : RightIdentity ε _-_
  ```

- In `Algebra.Properties.Monoid.Divisibility`:

  ```agda
  ∣ʳ-∥-reflexive : _∥_ ⇒ _∣ʳ_
  ∣ʳ-∥-antisym : Antisymmetric _∥_ _∣ʳ_
  ∣ʳ-∥-isPreorder : IsPreorder _∥_ _∣ʳ_
  ∣ʳ-∥-isPartialOrder : IsPartialOrder _∥_ _∣ʳ_
  ∣ʳ-∥-Poset : Poset _ _ _
  ```

- In `Algebra.Properties.RingWithoutOne`:

  ```agda
  x-0#≈x : RightIdentity 0# _-_
  ```

- In `Algebra.Structures.IsKleeneAlgebra`:

  ```agda
  _≤_            : Rel A _
  ```

- In `Algebra.Properties.KleeneAlgebra`:

  ```agda
  ≤-reflexive    : _≈_ ⇒ _≤_
  ≤-refl         : Reflexive _≤_
  ≤-trans        : Transitive _≤_
  ≤-antisym      : Antisymmetric _≈_ _≤_
  isPreorder     : IsPreorder _≈_ _≤_
  isPartialOrder : IsPartialOrder _≈_ _≤_
  preorder       : Preorder _ _
  poset          : Poset _ _
  ```

- In `Algebra.Structures.IsKleeneAlgebra`:

  ```agda
  _≤_            : Rel A _
  ```

- In `Data.Bool.Base`:

  ```agda
  infixr 5 _⇨_
  _⇨_ : Bool → Bool → Bool
  ```

- In `Data.Bool.Properties`:

  ```agda
  ¬t≤f     : ¬ true ≤ false
  ∨-monoid : Monoid 0ℓ 0ℓ
  ∧-monoid : Monoid 0ℓ 0ℓ

  x⇨y≡not[x]∨y : ∀ x y → x ⇨ y ≡ not x ∨ y
  x⇨⊥≡not[x]   : ∀ x → x ⇨ false ≡ not x

  ⇨-half-left-adjoint  : ∀ z → HalfLeftAdjoint _≤_ _≤_ (z ∧_) (z ⇨_)
  ⇨-half-right-adjoint : ∀ z → HalfRightAdjoint _≤_ _≤_ (z ∧_)(z ⇨_)
  ⇨-adjoint            : ∀ z → Adjoint _≤_ _≤_ (z ∧_) (z ⇨_)
  ```

- In `Data.Char.Base`:

  ```agda
  _≉ᵇ_ : (c d : Char) → Bool
  case-insensitive : Rel Char ℓ → Rel Char ℓ
  _≈ᵢ_ : Rel Char zero
  _≉ᵢ_ : Rel Char zero
  _<ᵇ_ : (c d : Char) → Bool
  ```

- In `Data.Char.Properties`: `_≈?_` reinstated from an earlier v1.5 deprecation

  ```agda
  infix 4 _≈?_
  _≈?_ : Decidable _≈_
  ≈ᵢ-setoid : Setoid _ _
  ≈ᵢ-decSetoid : DecSetoid _ _
  ```

- In `Data.DifferenceList.Base`:

  ```agda
  viaList : (List A → List B) → (DiffList A → DiffList B)
  ```

- In `Data.Bool.Properties`:

  ```agda
  T-to-≡     : ∀ {x} → T x       → x ≡ true
  ≡-to-T     : ∀ {x} → x ≡ true  → T x
  T-not-to-≡ : ∀ {x} → T (not x) → x ≡ false
  ≡-to-T-not : ∀ {x} → x ≡ false → T (not x)
  ```

- In `Data.DifferenceList.Properties`:

  ```agda
  fromList-++ : ∀ xs ys → fromList (xs List.++ ys) ≗ fromList xs ++ fromList ys
  toList-++ : ListLike dxs → (dys : DiffList A) →
              toList dxs List.++ toList dys ≡ toList (dxs ++ dys)
  viaList⁺ : (f : List A → List B) → xs ∼ dxs → f xs ∼ viaList f dxs
  ```

- In `Data.Integer.Base`:

  ```
  _<ᵇ_ : ℤ → ℤ → Bool
  -≤-⁻¹ : ∀ {m} {n} → -[1+ m ] ≤ -[1+ n ] → n ℕ.≤ m
  +≤+⁻¹ : ∀ {m} {n} → + m      ≤ + n      → m ℕ.≤ n
  -<-⁻¹ : ∀ {m} {n} → -[1+ m ] < -[1+ n ] → n ℕ.< m
  +<+⁻¹ : ∀ {m} {n} → + m      < + n      → m ℕ.< n
  ```

- In `Data.Integer.DivMod`:

  ```agda
  sn%d≡0⇒-[1+n]/ℕd≡-[1+n/d] : ∀ n d .{{_ : ℕ.NonZero d}} →
                              ℕ.suc n ℕ.% d ≡ 0 → -[1+ n ] /ℕ d ≡ -[1+ n ℕ./ d ]
  n<0⇒n/ℕd<0 : ∀ n d .{{_ : ℕ.NonZero d}} → n < 0ℤ → (n /ℕ d) < 0ℤ
  0/ℕd≡0 : ∀ d .{{_ : ℕ.NonZero d}} → + 0 /ℕ d ≡ + 0
  0/d≡0 : ∀ d .{{_ : NonZero d}} → + 0 / d ≡ + 0
  n/ℕ1≡n : ∀ n → n /ℕ 1 ≡ n
  n/1≡n : ∀ n → n / + 1 ≡ n
  n/ℕd≡0⇒∣n∣<d : ∀ n d .{{_ : ℕ.NonZero d}} → n /ℕ d ≡ 0ℤ → ∣ n ∣ ℕ.< d
  n/d≡0⇒n<∣d∣ : ∀ n d .{{_ : NonZero d}} → n / d ≡ 0ℤ → n < + ∣ d ∣
  n/d≡0⇒nonNeg-n : ∀ n d .{{_ : NonZero d}} → n / d ≡ 0ℤ → NonNegative n
  0≤n<d⇒n/ℕd≡0 : ∀ n d .{{_ : NonNegative n }} .{{_ : ℕ.NonZero d}} →
                 n < + d → n /ℕ d ≡ 0ℤ
  0≤n<∣d∣⇒n/d≡0 : ∀ n d .{{_ : NonNegative n }} .{{_ : NonZero d}} →
                  n < + ∣ d ∣ → n / d ≡ 0ℤ
  /ℕ-monoˡ-≤ : ∀ d .{{_ : ℕ.NonZero d}} → Monotonic₁ _≤_ _≤_ (_/ℕ d)
  /ℕ-monoʳ-≤-nonNeg : ∀ n {d₁ d₂} .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}}
                      .{{_ : NonNegative n}} → d₁ ℕ.≤ d₂ → n /ℕ d₂ ≤ n /ℕ d₁
  /ℕ-monoʳ-≤-nonPos : ∀ n {d₁ d₂} .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}}
                      .{{_ : NonPositive n}} → d₁ ℕ.≤ d₂ → n /ℕ d₁ ≤ n /ℕ d₂
  /-monoˡ-≤-pos : ∀ d .{{_ : NonZero d}} .{{_ : Positive d}} →
                      Monotonic₁ _≤_ _≤_ (_/ d)
  /-monoˡ-≤-neg : ∀ d .{{_ : NonZero d}} .{{_ : Negative d}} →
                  Monotonic₁ _≤_ _≥_ (_/ d)
  /-monoʳ-≤-nonNeg-eq-signs : ∀ n {d₁ d₂} .{{_ : NonZero d₁}} .{{_ : NonZero d₂}}
                              .{{_ : NonNegative n}} → {sign d₁ ≡ sign d₂} →
                              d₁ ≤ d₂ → n / d₁ ≥ n / d₂
  /-monoʳ-≤-nonPos-eq-signs : ∀ n {d₁ d₂} .{{_ : NonZero d₁}} .{{_ : NonZero d₂}}
                              .{{_ : NonPositive n}} → {sign d₁ ≡ sign d₂} →
                              d₁ ≤ d₂ → n / d₁ ≤ n / d₂
  /-monoʳ-≤-nonNeg-op-signs : ∀ n {d₁ d₂} .{{_ : NonZero d₁}} .{{_ : NonZero d₂}}
                              .{{_ : NonNegative n}} →
                              {sign d₁ ≡ opposite (sign d₂)} →
                              d₁ ≤ d₂ → n / d₁ ≤ n / d₂
  /-monoʳ-≤-nonPos-op-signs : ∀ n {d₁ d₂} .{{_ : NonZero d₁}} .{{_ : NonZero d₂}}
                              .{{_ : NonPositive n}} →
                              {sign d₁ ≡ opposite (sign d₂)} →
                              d₁ ≤ d₂ → n / d₁ ≥ n / d₂
  /ℕ-congʳ : ∀ i {m} {n} .{{_ : ℕ.NonZero m}} → .{{_ : ℕ.NonZero n}} →
             m ≡ n → i /ℕ m ≡ i /ℕ n
  nonNeg[i]⇒i/ℕd      : ∀ i d .{{_ : ℕ.NonZero d}} .{{_ : NonNegative i}} →
                        i /ℕ d ≡ + (∣ i ∣ ℕ./ d)
  neg[i]∧∣i∣%d≡0⇒i/ℕd : ∀ i {d} .{{_ : ℕ.NonZero d}} .{{_ : Negative i}} →
                        ∣ i ∣ ℕ.% d ≡ 0 → i /ℕ d ≡ - (+ (∣ i ∣ ℕ./ d))
  neg[i]∧∣i∣%d≢0⇒i/ℕd : ∀ i d .{{_ : ℕ.NonZero d}} .{{_ : Negative i}}
                        .{{_ : ℕ.NonZero (∣ i ∣ ℕ.% d)}} → i /ℕ d ≡ -[1+ ∣ i ∣ ℕ./ d ]
  *-cancelˡ-/ℕ : ∀ m i n .{{_ : ℕ.NonZero n}} .{{_ : ℕ.NonZero (m ℕ.* n)}} →
                 (+ m * i) /ℕ (m ℕ.* n) ≡ i /ℕ n
  *-cancelʳ-/ℕ : ∀ i m n .{{_ : ℕ.NonZero n}} .{{_ : ℕ.NonZero (n ℕ.* m)}} →
                 (i * + m) /ℕ (n ℕ.* m) ≡ i /ℕ n
  *-cancelˡ-/ : ∀ i j k .{{_ : NonZero k}} .{{_ : NonZero (i * k)}} →
                .{{_ : NonNegative i}} → (i * j) / (i * k) ≡ j / k
  *-cancelʳ-/ : ∀ i j k .{{_ : NonZero k}} .{{_ : NonZero (k * j)}} →
                .{{_ : NonNegative j}} → (i * j) / (k * j) ≡ i / k
  ```

- In `Data.Integer.GCD`:

  ```agda
    gcd[i,i]≡∣i∣ : ∀ i → gcd i i ≡ + ∣i∣
  ```

- In `Data.Integer.Properties`:

  ```
  <ᵇ⇒< : T (i <ᵇ j) → i < j
  <⇒<ᵇ : i < j → T (i <ᵇ j)
  nonZero⁻¹          : ∀ i → .{{NonZero i}} → i ≢ 0ℤ
  nonNeg∧nonZero⇒Pos : ∀ i → .{{NonNegative i}} → .{{NonZero i}} → Positive i
  ∣i-j∣≡0⇒i≡j        : ∀ {i} {j} → ∣ i - j ∣ ≡ 0 → i ≡ j
  i*j≢0⇒i≢0          : ∀ i {j} .{{_ : NonZero (i * j)}} → NonZero i
  i*j≢0⇒j≢0          : ∀ i {j} .{{_ : NonZero (i * j)}} → NonZero j
  i≥0∧j≥0⇒i*j≥0      : ∀ i j → .{{NonNegative i}} → .{{NonNegative j}} →
                       NonNegative (i * j)
  i>0∧j<0⇒i*j<0      : ∀ i j → .{{Positive i}} → .{{Negative j}} →
                       Negative (i * j)
  ```

- In `Data.Integer.Properites`:

  ```agda
  positive? : Decidable Positive
  positive-irrelevant : Irrelevant Positive
  nonPositive? : Decidable NonPositive
  nonPositive-irrelevant : Irrelevant NonPositive
  negative? : Decidable Negative
  negative-irrelevant : Irrelevant Negative
  nonNegative? : Decidable NonNegative
  nonNegative-irrelevant : Irrelevant NonNegative
  i≤∣i∣ : ∀ i → i ≤ + ∣ i ∣
  ```

- In `Data.List.Base`:

  ```agda
  foldMap : (B → B → B) → B → (A → B) → List A → B
  ```

- In `Data.List.Effectful.Foldable`: for `CM : CommutativeMonoid`, `S : Setoid`,
  `F: Func S CM.setoid`,

  ```agda
  foldMap-congruent : Congruent _↭ₛ_ CM._≈_ (foldMap CM.rawMonoid F.to)
  foldr-congruent   : Congruent _↭ₘ_ CM._≈_ (foldr _∙_ ε)
  ```

  where `_↭ₛ_` is the `Permutation` relation on `S`, and `_↭ₘ_` the
  `Permutation` relation on `CM.setoid`.

- In `Data.List.Membership.Propositional.Properties`:

  ```agda
  foldl-selective : Selective _≡_ _•_ → ∀ e xs →
                    (foldl _•_ e xs ≡ e) ⊎ (foldl _•_ e xs ∈ xs)
  ```

- In `Data.List.Membership.Setoid.Properties`:
  ```agda
  foldl-selective : Selective _≈_ _•_ → ∀ e xs →
                    (foldl _•_ e xs ≈ e) ⊎ (foldl _•_ e xs ∈ xs)
  ```
- In `Data.List.Properties`:

  ```agda
  foldMap≗foldr∘map : foldMap _∙_ ε f ≗ foldr _∙_ ε (map f)
  ```

- In `Data.List.Relation.Ternary.Appending.Setoid.Properties`:

  ```agda
  assoc← : ∃[ ys ] Appending bs cs ys × Appending as ys ds →
           ∃[ xs ] Appending as bs xs × Appending xs cs ds
  ```

- In `Data.List.Relation.Unary.All.Properties`:

  ```agda
  ¬Null-∷         : ¬ Null (x ∷ xs)
  Null?           : Decidable Null
  Null-irrelevant : Irrelevant Null
  ```

- In `Data.Nat.DivMod`:

  ```agda
  m<suc[m/n]*n : ∀ m n → m < suc (m / n) * n
  %-pred-≡suc : ∀ m d k .{{_ : NonZero d}} → suc m % d ≡ suc k → m % d ≡ k
  sn%d≡0⇒sn/d≡s[n/d] : ∀ n d .{{_ : NonZero d}} → suc n % d ≡ 0 →
                       suc n / d ≡ suc (n / d)
  sn%d>0⇒sn/d≡n/d : ∀ n d .{{_ : NonZero d}} →
                    0 < suc n % d → suc n / d ≡ n / d
  m*n%o≡m*n%[m*o] : ∀ m n o .{{_ : NonZero o}} .{{_ : NonZero (m * o)}} →
                    m * (n % o) ≡ (m * n) % (m * o)
  ```

- In `Data.Nat.GCD`:

  ```agda
  gcd[n,n]≡n : ∀ n → gcd n n ≡ n
  ```

- In `Data.Nat.ListAction`:

  ```agda
  minimum : ℕ → List ℕ → ℕ
  maximum : ℕ → List ℕ → ℕ
  ```

- In `Data.Nat.ListAction.Properties`:

  ```agda
  minimum-spec : ∀ n ms → minimum n ms ≡ foldl ℕ._⊓_ n ms
  minimum-selective : ∀ n ms → minimum n ms ∈ n ∷ ms
  minimum-≤ : ∀ n ms {k} → k ∈ (n ∷ ms) → minimum n ms ≤ k
  maximum-spec : ∀ n ms → maximum n ms ≡ foldl ℕ._⊔_ n ms
  maximum-selective : ∀ n ms → maximum n ms ∈ n ∷ ms
  maximum-≥ : ∀ n ms {k} → k ∈ (n ∷ ms) → maximum n ms ≥ k
  product-locate : ∀ ns → product ns ≡ 0 → 0 ∈ ns
  ```

- In `Data.Nat.Properties`:

  ```agda
  nonZero-irrelevant : Irrelevant NonZero
  nonTrivial-irrelevant : Irrelevant NonTrivial
  m≢0⇒m+n≢0     : ∀ m n .{{_ : NonZero m}} → NonZero (m + n)
  n≢0⇒m+n≢0     : ∀ m n .{{_ : NonZero n}} → NonZero (m + n)
  m≢0∧n≢0⇒m+n≢0 : ∀ m .{{_ : NonZero m}} n .{{_ : NonZero n}} → NonZero (m + n)
  m+n≢0⇒m≢0∨n≢0 : ∀ m n .{{_ : NonZero (m + n)} → NonZero m ⊎ NonZero n
  *-almostCancelʳ-≡ : AlmostRightCancellative 0 _*_
  m*n≡0⇒n≡0 : ∀ m n .{{_ : NonZero m}} → m * n ≡ 0 → n ≡ 0
  ```

- In `Data.Product`:

  ```agda
  ∃!-≐ : P ≐ Q → ∃! _≈_ P → ∃! _≈_ Q
  ∃!-⇔ : P ≐ Q → ∃! _≈_ P ⇔ ∃! _≈_ Q
  ```

- In `Data.Product.Nary.NonDependent`:

  ```agda
  append⊤ : ∀ m n {lsa lsb} {as : Sets m lsa} {bs : Sets n lsb} →
          Product⊤ m as → Product⊤ n bs → Product⊤ (m + n) (sappend m n as bs)
  append : ∀ m n {lsa lsb} {as : Sets m lsa} {bs : Sets n lsb} →
          Product m as → Product n bs → Product (m + n) (sappend m n as bs)
  splitAt⊤ : ∀ m n {lsa lsb} {as : Sets m lsa} {bs : Sets n lsb} →
           Product⊤ (m + n) (sappend m n as bs) → (Product⊤ m as) × (Product⊤ n bs)
  splitAt : ∀ m n {lsa lsb} {as : Sets m lsa} {bs : Sets n lsb} →
          Product (m + n) (sappend m n as bs) → Product m as × Product n bs
  ```

- In `Data.Rational.Properties`:

  ```agda
  ↥[i/1]≡i  : (i : ℤ) → ↥ (i / 1) ≡ i
  ↧ₙ[i/1]≡1 : (i : ℤ) → ↧ₙ (i / 1) ≡ 1
  n/n≡1 : ∀ (n : ℕ) .{{_ : ℕ.NonZero n}} → + n / n ≡ 1ℚ
  -i/n≡-[i/n] : ∀ (i : ℤ) (n : ℕ) .{{_ : ℕ.NonZero n}} →
                ℤ.- i / n ≡ - (i / n)
  positive? : Decidable Positive
  positive-irrelevant : Irrelevant Positive
  nonPositive? : Decidable NonPositive
  nonPositive-irrelevant : Irrelevant NonPositive
  negative? : Decidable Negative
  negative-irrelevant : Irrelevant Negative
  nonNegative? : Decidable NonNegative
  nonNegative-irrelevant : Irrelevant NonNegative
  >⇒≢ : _>_ ⇒ _≢_
  ≰⇒≮ : _≰_ ⇒ _≮_
  <⇒≱ : _<_ ⇒ _≱_
  ≤∧≢⇒< : p ≤ q → p ≢ q → p < q
  ≤∧≮⇒≡ : p ≤ q → p ≮ q → p ≡ q
  ≤-<-connex : Connex _≤_ _<_
  ≥->-connex : Connex _≥_ _>_
  <-≤-connex : Connex _<_ _≤_
  >-≥-connex : Connex _>_ _≥_
  *-cancelˡ-/ : ∀ p {q r} .{{_ : ℕ.NonZero r}} .{{_ : ℕ.NonZero (p ℕ.* r)}} →
                (+ p ℤ.* q) / (p ℕ.* r) ≡ q / r
  *-cancelʳ-/ : ∀ p {q r} .{{_ : ℕ.NonZero r}} .{{_ : ℕ.NonZero (r ℕ.* p)}} →
                (q ℤ.* + p) / (r ℕ.* p) ≡ q / r
  toℚᵘ-/ᵘ-≡ : ∀ q → toℚᵘ q ≡ ↥ q /ᵘ ↧ₙ q
  toℚᵘ-/ᵘ-≃ : ∀ n d .{{_ : ℕ.NonZero d}} → toℚᵘ (n / d) ≃ᵘ n /ᵘ d
  /-distribʳ-+ : ∀ d i j .{{_ : ℕ.NonZero d}} → (i ℤ.+ j) / d ≡ i / d + j / d
  [m/n]*[n/o]≡m/o : ∀ m n o .{{_ : ℕ.NonZero n}} .{{_ : ℕ.NonZero o}} →
                    (m / n) * (+ n / o) ≡ m / o
  /-monoˡ-< : ∀ d .{{_ : ℕ.NonZero d}} → Monotonic₁ ℤ._<_ _<_ (_/ d)
  /-monoʳ-<-pos : ∀ n {d₁ d₂} .{{_ : ℤ.Positive n}}
                .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}} →
                d₁ ℕ.< d₂ → n / d₂ < n / d₁
  /-monoʳ-<-neg : ∀ n {d₁ d₂} .{{_ : ℤ.Negative n}}
                .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}} →
                d₁ ℕ.< d₂ → n / d₁ < n / d₂
  /-monoˡ-≤ : ∀ d .{{_ : ℕ.NonZero d}} → Monotonic₁ ℤ._≤_ _≤_ (_/ d)
  /-monoʳ-≤-nonNeg : ∀ n {d₁ d₂} .{{_ : ℤ.NonNegative n}}
                   .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}} →
                   d₁ ℕ.≤ d₂ → n / d₂ ≤ n / d₁
  /-monoʳ-≤-nonPos : ∀ n {d₁ d₂} .{{_ : ℤ.NonPositive n}}
                   .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}} →
                   d₁ ℕ.≤ d₂ → n / d₁ ≤ n / d₂
  +-stronglyCongruentˡ  : ∀ p → StronglyCongruent₁ _≢_ (p +_)
  +-stronglyCongruentʳ  : ∀ r → StronglyCongruent₁ _≢_ (_+ r)
  +-stronglyCongruent   : StronglyCongruent₂ _≢_ _+_
  +-stronglyExtensional : StronglyExtensional _≢_ _+_
  *-stronglyCongruentˡ  : ∀ p → StronglyCongruent₁ _≢_ (p *_)
  *-stronglyCongruentʳ  : ∀ r → StronglyCongruent₁ _≢_ (_* r)
  *-stronglyCongruent   : StronglyCongruent₂ _≢_ _*_
  *-stronglyExtensional : StronglyExtensional _≢_ _*_
  ```

- In `Data.Rational.Unnormalised.Properties`:

  ```agda
  ≄-apartnessRelation        : ApartnessRelation _ _ _
  ≄-isTightApartnessRelation : IsTightApartnessRelation _≃_ _≄_
  ≄-tightApartnessRelation   : TightApartnessRelation _ _ _
  positive? : Decidable Positive
  positive-irrelevant : Irrelevant Positive
  nonPositive? : Decidable NonPositive
  nonPositive-irrelevant : Irrelevant NonPositive
  negative? : Decidable Negative
  negative-irrelevant : Irrelevant Negative
  nonNegative? : Decidable NonNegative
  nonNegative-irrelevant : Irrelevant NonNegative
  +-stronglyCongruentˡ  : ∀ p → StronglyCongruent₁ _≄_ (p +_)
  +-stronglyCongruentʳ  : ∀ r → StronglyCongruent₁ _≄_ (_+ r)
  +-stronglyCongruent   : StronglyCongruent₂ _≄_ _+_
  +-stronglyExtensional : StronglyExtensional _≄_ _+_
  *-stronglyCongruentˡ  : ∀ p → StronglyCongruent₁ _≄_ (p *_)
  *-stronglyCongruentʳ  : ∀ r → StronglyCongruent₁ _≄_ (_* r)
  *-stronglyCongruent   : StronglyCongruent₂ _≄_ _*_
  *-stronglyExtensional : StronglyExtensional _≄_ _*_
  pos⊓pos⇒pos : ∀ p .{{_ : Positive p}} q .{{_ : Positive q}} → Positive (p ⊓ q)
  nonNeg⊓nonNeg⇒nonNeg : ∀ p .{{_ : NonNegative p}} q .{{_ : NonNegative q}} → NonNegative (p ⊓ q)
  nonPos⊓⇒nonPos : ∀ p .{{_ : NonPositive p}} q → NonPositive (p ⊓ q)
  ⊓nonPos⇒nonPos : ∀ p q .{{_ : NonPositive q}} → NonPositive (p ⊓ q)
  neg⊓⇒neg : ∀ p .{{_ : Negative p}} q → Negative (p ⊓ q)
  ⊓neg⇒neg : ∀ p q .{{_ : Negative q}} → Negative (p ⊓ q)
  pos⊔⇒pos : ∀ p .{{_ : Positive p}} q → Positive (p ⊔ q)
  ⊔pos⇒pos : ∀ p q .{{_ : Positive q}} → Positive (p ⊔ q)
  nonNeg⊔⇒nonNeg : ∀ p .{{_ : NonNegative p}} q → NonNegative (p ⊔ q)
  ⊔nonNeg⇒nonNeg : ∀ p q .{{_ : NonNegative q}} → NonNegative (p ⊔ q)
  nonPos⊔nonPos⇒nonPos : ∀ p .{{_ : NonPositive p}} q .{{_ : NonPositive q}} → NonPositive (p ⊔ q)
  neg⊔neg⇒neg : ∀ p .{{_ : Negative p}} q .{{_ : Negative q}} → Negative (p ⊔ q)
  ↧ₙ[n/d]≡d : ∀ n d .{{_ : ℕ.NonZero d}} → ↧ₙ (n / d) ≡ d
  [n/1]*[1/d]≡n/d : ∀ n d .{{_ : ℕ.NonZero d}} → (n / 1) * (1ℤ / d) ≡ n / d
  [m/n]*[n/o]≃m/o : ∀ m n o .{{_ : ℕ.NonZero n}} .{{_ : ℕ.NonZero o}} →
                    (m / n) * (ℤ.+ n / o) ≃ m / o
  /-distribʳ-+ : ∀ d i j .{{_ : ℕ.NonZero d}} → (i ℤ.+ j) / d ≃ i / d + j / d
  /-monoˡ-< : ∀ d .{{_ : ℕ.NonZero d}} → Monotonic₁ ℤ._<_ _<_ (_/ d)
  /-monoʳ-<-pos : ∀ n {d₁ d₂} .{{_ : ℤ.Positive n}}
                  .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}} →
                  d₁ ℕ.< d₂ → n / d₂ < n / d₁
  /-monoʳ-<-neg : ∀ n {d₁ d₂} .{{_ : ℤ.Negative n}}
                  .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}} →
                  d₁ ℕ.< d₂ → n / d₁ < n / d₂
  /-monoˡ-≤ : ∀ d .{{_ : ℕ.NonZero d}} → Monotonic₁ ℤ._≤_ _≤_ (_/ d)
  /-monoʳ-≤-nonNeg : ∀ n {d₁ d₂} .{{_ : ℤ.NonNegative n}}
                     .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}} →
                     d₁ ℕ.≤ d₂ → n / d₂ ≤ n / d₁
  /-monoʳ-≤-nonPos : ∀ n {d₁ d₂} .{{_ : ℤ.NonPositive n}}
                   .{{_ : ℕ.NonZero d₁}} .{{_ : ℕ.NonZero d₂}} →
                   d₁ ℕ.≤ d₂ → n / d₁ ≤ n / d₂
  ```

- In `Data.Rational.Unnormalised.Properties`:

  ```agda
  ≤ᵇ-reflects-≤       : ∀ p q → Reflects (p ≤ q) (p ≤ᵇ q)
  ≰ᵇ⇒≰                : T (not (p ≤ᵇ q)) → p ≰ q
  ≰⇒≰ᵇ                : p ≰ q → T (not (p ≤ᵇ q))
  <ᵇ-reflects-<       : ∀ p q → Reflects (p < q) (p <ᵇ q)
  ≮ᵇ⇒≮                : T (not (p <ᵇ q)) → p ≮ q
  ≮⇒≮ᵇ                : p ≮ q → T (not (p <ᵇ q))
  neg-distrib-minus   : ∀ p q → - (p - q) ≡ q - p
  /-cancelʳ-<         : ∀ {i} {j} d .{{_ : ℕ.NonZero d}} → i / d < j / d → i ℤ.< j
  /-cancelʳ-≤         : ∀ {i} {j} d .{{_ : ℕ.NonZero d}} → i / d ≤ j / d → i ℤ.≤ j
  ∣p-q∣≤∣p-r∣+∣r-q∣   : ∀ p q r → ∣ p - q ∣ ≤ ∣ p - r ∣ + ∣ r - q ∣
  ∣p-q∣≡∣q-p∣         : ∀ p q → ∣ p - q ∣ ≡ ∣ q - p ∣
  -q≤p≤q⇒|p|≤q        : - q ≤ p → p ≤ q → ∣ p ∣ ≤ q
  -q<p<q⇒∣p∣<q        : ∀ {p q} → - q < p → p < q → ∣ p ∣ < q
  floor-cong          : ∀ {p} {q} → p ≃ q → ⌊ p ⌋ ≡ ⌊ q ⌋
  ceiling-cong        : ∀ {p} {q} → p ≃ q → ⌈ p ⌉ ≡ ⌈ q ⌉
  round-cong          : ∀ {p} {q} → p ≃ q → round p ≡ round q
  ⌊i/1⌋≡i             : ∀ i → ⌊ i / 1 ⌋ ≡ i
  ⌈i/1⌉≡i             : ∀ i → ⌈ i / 1 ⌉ ≡ i
  ⌊-q⌋≡-⌈q⌉           : ∀ q → ⌊ - q ⌋ ≡ ℤ.- ⌈ q ⌉
  ⌈-q⌉≡-⌊q⌋           : ∀ q → ⌈ - q ⌉ ≡ ℤ.- ⌊ q ⌋
  round[-q]≡-round[q] : ∀ q → round (- q) ≡ ℤ.- (round q)
  ⌊q⌋≤q               : ⌊ q ⌋ / 1 ≤ q
  q<⌊q⌋+1             : q < ⌊ q ⌋ / 1 + 1ℚᵘ
  q≤⌈q⌉               : q ≤ ⌈ q ⌉ / 1
  ⌈q⌉-1<q             : ⌈ q ⌉ / 1 - 1ℚᵘ < q
  ⌈q⌉≤⌊q⌋+1           : ∀ q → ⌈ q ⌉ ℤ.≤ ⌊ q ⌋ ℤ.+ 1ℤ
  ∣q-⌊q⌋∣<1           : ∀ q → ∣ q - ⌊ q ⌋ / 1 ∣ < 1ℚᵘ
  ∣q-⌈q⌉∣<1           : ∀ q → ∣ q - ⌈ q ⌉ / 1 ∣ < 1ℚᵘ
  ∣q-round[q]∣≤½      : ∀ q → ∣ q - (round q) / 1 ∣ ≤ ½
  i≤q⇒i≤⌊q⌋           : ∀ i q → i / 1 ≤ q → i ℤ.≤ ⌊ q ⌋
  q≤i⇒⌈q⌉≤i           : ∀ i q → q ≤ i / 1 → ⌈ q ⌉ ℤ.≤ i
  ∣q-round[q]∣≤∣q-i∣  : ∀ q i → ∣ q - (round q) / 1 ∣ ≤ ∣ q - i / 1 ∣
  ```

- In `Data.Sum.Relation.Binary.Pointwise`:

  ```agda
  elim  : R =[ f ]⇒ T → S =[ g ]⇒ T → Sum.[ f , g ]′ ≗ h →
          Pointwise R S =[ h ]⇒ T
  elim′ : R =[ f ]⇒ T → S =[ g ]⇒ T →
          Pointwise R S =[ Sum.[ f , g ]′ ]⇒ T
  ```

- In `Data.Vec.Properties`:

  ```agda
  lookup-head : (xs : Vec A (suc n)) → lookup xs zero ≡ head xs
  lookup-tail : (xs : Vec A (suc n)) → lookup xs (suc i) ≡ lookup (tail xs) i
  ```

- In `Data.Vec.Relation.Binary.Pointwise.Inductive`:

  ```agda
  antisym-≡ : Antisym P Q _≡_ → Antisym (Pointwise P) (Pointwise Q) _≡_
  ```

- In `Data.Vec.Relation.Unary.Unique.Setoid`:

  ```
  unique? : Decidable _≈_ → Decidable Unique
  ```

- In `Function.Bundles.Bijection`:

  ```agda
  from             : B → A
  inverseˡ         : Inverseˡ _≈₁_ _≈₂_ to from
  strictlyInverseˡ : StrictlyInverseˡ _≈₂_ to from
  inverseʳ         : Inverseʳ _≈₁_ _≈₂_ to from
  strictlyInverseʳ : StrictlyInverseʳ _≈₁_ to from
  ```

- In `Function.Bundles.*Inverse`:

  ```agda
  toFunction   : Func From To
  fromFunction : Func To From
  equivalence  : Equivalence From To
  ```

- In `Function.Bundles.LeftInverse`:

  ```agda
  surjective       : Surjective _≈₁_ _≈₂_ to
  surjection       : Surjection From To
  ```

- In `Function.Bundles.RightInverse`:

  ```agda
  isInjection      : IsInjection to
  injective        : Injective _≈₁_ _≈₂_ to
  injection        : Injection From To
  ```

- In `Function.Bundles.Surjection`:

  ```agda
  from             : B → A
  inverseˡ         : Inverseˡ _≈₁_ _≈₂_ to from
  strictlyInverseˡ : StrictlyInverseˡ _≈₂_ to from
  ```

- In `Function.Consequences`:

  ```agda
  inverseˡ⇒halfLeftAdjoint  : Inverseˡ ≈₁ ≈₂ f f⁻¹ → HalfLeftAdjoint ≈₁ ≈₂ f f⁻¹
  halfLeftAdjoint⇒inverseˡ  : HalfLeftAdjoint ≈₁ ≈₂ f f⁻¹ → Inverseˡ ≈₁ ≈₂ f f⁻¹
  inverseʳ⇒halfRightAdjoint : Symmetric ≈₁ → Symmetric ≈₂ →
                              Inverseʳ ≈₁ ≈₂ f f⁻¹ → HalfRightAdjoint ≈₁ ≈₂ f f⁻¹
  halfRightAdjoint⇒inverseʳ : Symmetric ≈₁ → Symmetric ≈₂ →
                              HalfRightAdjoint ≈₁ ≈₂ f f⁻¹ → Inverseʳ ≈₁ ≈₂ f f⁻¹
  inverseᵇ⇒adjoint          : Symmetric ≈₁ → Symmetric ≈₂ →
                              Inverseᵇ ≈₁ ≈₂ f f⁻¹ → Adjoint ≈₁ ≈₂ f f⁻¹
  adjoint⇒inverseᵇ          : Symmetric ≈₁ → Symmetric ≈₂ →
                              Adjoint ≈₁ ≈₂ f f⁻¹ → Inverseᵇ ≈₁ ≈₂ f f⁻¹
  ```

  - In `Function.Consequences.Setoid`:

  ```agda
  inverseˡ⇒halfLeftAdjoint  : Inverseˡ ≈₁ ≈₂ f f⁻¹ → HalfLeftAdjoint ≈₁ ≈₂ f f⁻¹
  halfLeftAdjoint⇒inverseˡ  : HalfLeftAdjoint ≈₁ ≈₂ f f⁻¹ → Inverseˡ ≈₁ ≈₂ f f⁻¹
  inverseʳ⇒halfRightAdjoint : Inverseʳ ≈₁ ≈₂ f f⁻¹ → HalfRightAdjoint ≈₁ ≈₂ f f⁻¹
  halfRightAdjoint⇒inverseʳ : HalfRightAdjoint ≈₁ ≈₂ f f⁻¹ → Inverseʳ ≈₁ ≈₂ f f⁻¹
  inverseᵇ⇒adjoint          : Inverseᵇ ≈₁ ≈₂ f f⁻¹ → Adjoint ≈₁ ≈₂ f f⁻¹
  adjoint⇒inverseᵇ          : Adjoint ≈₁ ≈₂ f f⁻¹ → Inverseᵇ ≈₁ ≈₂ f f⁻¹
  ```

- In `Function.Construct.Symmetry`:

  ```agda
  isBijection : IsBijection ≈₁ ≈₂ to → IsBijection ≈₂ ≈₁ from
  bijection   : Bijection R S → Bijection S R
  ```

- In `Function.Nary.NonDependent.Base`:

  ```agda
  lappend : ∀ m n → Levels m → Levels n → Levels (m + n)
  sappend : ∀ m n {ℓm : Levels m} {ℓn : Levels n} →
          Sets m ℓm → Sets n ℓn → Sets (m + n) (lappend m n ℓm ℓn)
  ```

- In `Function.Properties.Bijection`:

  ```agda
  sym : Bijection S T → Bijection T S
  ```

- In `Function.Structures.IsBijection`:

  ```agda
  from             : B → A
  inverseˡ         : Inverseˡ _≈₁_ _≈₂_ to from
  strictlyInverseˡ : StrictlyInverseˡ _≈₂_ to from
  inverseʳ         : Inverseʳ _≈₁_ _≈₂_ to from
  strictlyInverseʳ : StrictlyInverseʳ _≈₁_ to from
  from-cong        : Congruent _≈₂_ _≈₁_ from
  from-injective   : Injective _≈₂_ _≈₁_ from
  from-surjective  : Surjective _≈₂_ _≈₁_ from
  from-bijective   : Bijective _≈₂_ _≈₁_ from
  ```

- In `Function.Structures.IsLeftInverse`:

  ```agda
  surjective   : Surjective _≈₁_ _≈₂_ to
  isSurjection : IsSurjection to
  ```

- In `Relation.Nullary.Reflects`

  ```agda
  reflects-true   : ∀ {b} → Reflects A b → b ≡ true  → A
  reflects-false  : ∀ {b} → Reflects A b → b ≡ false → ¬ A
  reflects-proof  : ∀ {b} → Reflects A b → A         → b ≡ true
  reflects-refute : ∀ {b} → Reflects A b → ¬ A       → b ≡ false
  ```

- In `Function.Structures.IsRightInverse`:

  ```agda
  injective   : Injective _≈₁_ _≈₂_ to
  isInjection : IsInjection to
  ```

- In `Function.Structures.IsSurjection`:

  ```agda
  from             : B → A
  inverseˡ         : Inverseˡ _≈₁_ _≈₂_ to from
  strictlyInverseˡ : StrictlyInverseˡ _≈₂_ to from
  from-injective   : Injective _≈₂_ _≈₁_ from
  ```

- In `Relation.Binary.Consequences`:

  ```agda
   trans∧acyc⇒asym : Transitive _<_ → Acyclic _<_ → Asymmetric _<_
  ```

- In `Relation.Binary.Construct.Add.Extrema.NonStrict`:

  ```agda
  ≤±-refl : Reflexive _≤_ → Reflexive _≤±_
  ```

- In `Relation.Binary.Construct.Add.Infimum.NonStrict`:

  ```agda
  ≤₋-refl : Reflexive _≤_ → Reflexive _≤₋_
  ```

- In `Relation.Binary.Construct.Add.Supremum.NonStrict`:

  ```agda
  ≤⁺-refl : Reflexive _≤_ → Reflexive _≤⁺_
  ```

- In `Relation.Binary.Definitions`:

  ```agda
  Acyclic : Rel A ℓ₁ → Set _
  Acyclic _<_ = ∀ {x} → ¬ (x < x)

  HalfLeftAdjoint : Rel A ℓ₁ → Rel B ℓ₂ → (A → B) → (B → A) → Set _
  HalfLeftAdjoint _≤_ _⊑_ f g = ∀ {x y} → (x ≤ g y → f x ⊑ y)

  HalfRightAdjoint : Rel A ℓ₁ → Rel B ℓ₂ → (A → B) → (B → A) → Set _
  HalfRightAdjoint _≤_ _⊑_ f g = ∀ {x y} → (f x ⊑ y → x ≤ g y)

  module KleeneAlgebra (_≤_ : Rel A ℓ₁) where
    StarLeftExpansive     : ∀ (e : A) (_+_ _*_ : Fun₂ A) (_⋆ : Fun₁ A) → Set _
    StarRightExpansive    : ∀ (e : A) (_+_ _*_ : Fun₂ A) (_⋆ : Fun₁ A) → Set _
    StarExpansive         : ∀ (e : A) (_+_ _*_ : Fun₂ A) (_⋆ : Fun₁ A) → Set _
    StarLeftDestructive   : ∀ (_+_ _*_ : Fun₂ A) (_⋆ : Fun₁ A) → Set _
    StarRightDestructive  : ∀ (_+_ _*_ : Fun₂ A) (_⋆ : Fun₁ A) → Set _
    StarDestructive       : ∀ (_+_ _*_ : Fun₂ A) (_⋆ : Fun₁ A) → Set _
  ```

- In `Relation.Binary.Properties.DecSetoid`:

  ```agda
  ≉-isTightApartnessRelation : IsTightApartnessRelation _≈_ _#_
  ≉-tightApartnessRelation   : TightApartnessRelation _ _ _
  ```

  Additionally,

  ```agda
  ≉-tight : Tight _≈_ _≉_
  ```

  has been redefined to reflect the change in the definition of `Tight`.

- In `Relation.Binary.PropositionalEquality.Core`:

  ```agda
  acyclic⇒irrefl-≡ : ∀ (∼ : Rel A ℓ) → Acyclic ∼ → Irreflexive _≡_ ∼
  ```

- In `Relation.Binary.Structures.IsStrictPartialOrder`:

  ```agda
  acyclic : Acyclic _<_
  ```

- In `Relation.Nullary.Decidable.Core`:

  ```agda
  [¬A⇒B]⇒[A⊎B] : Dec A → (¬ A → B) → A ⊎ B
  [A⇒B]⇒[¬A⊎B] : Dec A → (A → B) → ¬ A ⊎ B
  ```

- In `Relation.Nullary.Negation.Core`:

  ```agda
  [A⊎B]⇒[¬A⇒B] : A ⊎ B → ¬ A → B
  [¬A⊎B]⇒[A⇒B] : ¬ A ⊎ B → A → B
  ```

- In `Relation.Unary`:
  ```agda
  Unique         : Rel A ℓ₁ → Pred A ℓ₂ → Pred A _
  Unique _≈_ P x = ∀ {z} → P z → z ≈ x
  ```
