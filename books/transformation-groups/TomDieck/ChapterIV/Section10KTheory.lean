module

public import TopComb.AdditiveInvariant.Over.Invariant
public import TopComb.AdditiveInvariant.GComplex.OrbitEuler
public import TopComb.KTheory.EquivariantPairs.CyclicDecomposition
public import TopComb.KTheory.EquivariantPairs.LongExactSequence
public import TopComb.KTheory.EquivariantPairs.TrivialPeriodicity

/-!
# Chapter IV, Section 10, Exercise 10 for spaces

T. tom Dieck, *Transformation Groups*, IV (10.22), Exercise 10, p. 293, for a finite group `G`,
together with the properties of equivariant K-theory which are used or which surround it. The case
of finite `G`-sets is `TomDieck.exercise_IV_10_22_10`.

* `K_G(X) = ContinuousK G X` is the Grothendieck ring of complex `G`-bundles over `X`, presented as
  equivariant retracts of product bundles, and `K(Y) = ComplexK Y` is the case of the trivial group.
  For a compact space `Y` it is the K-theory ring of families of projection matrices
  (`TomDieck.exercise_IV_10_22_10_complexK`).
* `EulerK C Y = E_C⁻¹R(C) ⊗ K(Y)`, where `E_C` is the set of the Euler classes of representations
  of `C` without trivial direct summand, and `eulerInvariants C X` is the ring of invariants of
  `E_C⁻¹R(C) ⊗ K(X^C)` under the normalizer `NC`, that is, under `WC = NC/C`.
* The index set `CyclicClass G` consists of the conjugacy classes of cyclic subgroups, and
  `cardPowers G` of the powers of the order `m` of `G`.
* The groups `K_G^{-n}(X, A) = degreeK n P` of a pair `P = (X, A)` are those of
  `TomDieck.definition_IV_10_21_degrees`.

The exercise holds for all compact Hausdorff `G`-spaces, in particular for finite `G`-complexes. As
for finite `G`-sets the order of the group is inverted on both sides.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TauCeti TopComb TopComb.BurnsideRing TopComb.ExteriorCharacters
open scoped TensorProduct

namespace TomDieck

universe u v

section Comparison

variable (G : Type u) [Group G] [Finite G]

/-- For **IV(10.22), Exercise 10**: `R(G) ⊗ K(Y) ≅ K_G(Y)` for a space `Y` with trivial action,
`[V] ⊗ [E] ↦ [V ⊗ E]`. The isomorphism is natural for homomorphisms of groups and maps of spaces. -/
theorem exercise_IV_10_22_10_trivial (Y : Type v) [TopologicalSpace Y] :
    (∀ (r : repRing ℂ G) (a : ComplexK Y),
      trivialActionK G Y (r ⊗ₜ a) = r • inflateK G Y a) ∧
    ∀ {H : Type u} [Group H] [Finite H] {Z : Type v} [TopologicalSpace Z] (φ : H →* G) (f : Z → Y)
      (hf : Continuous f) (t : repRing ℂ G ⊗[ℤ] ComplexK Y),
      resK (trivialMap φ f) (continuous_trivialMap φ hf) (trivialActionK G Y t) =
        trivialActionK H Z (TensorProduct.map (repRingRes ℂ φ).toAddMonoidHom.toIntLinearMap
          (complexKMap f hf).toAddMonoidHom.toIntLinearMap t) :=
  ⟨trivialActionK_tmul G Y, fun φ f hf t ↦ resK_trivialActionK φ f hf t⟩

/-- For **IV(10.22), Exercise 10**: for a compact space `Y` the ring `K(Y)` of the bundles over `Y`
is isomorphic to the K-theory ring of families of projection matrices, naturally in `Y`. -/
theorem exercise_IV_10_22_10_complexK :
    ∃ e : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y], ComplexK Y ≃+* KTheory.K Y,
      ∀ (Y Z : Type) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z] [CompactSpace Z]
        (f : C(Z, Y)) (x : ComplexK Y),
        e Z (complexKMap f f.continuous x) = KTheory.pull f (e Y x) :=
  ⟨fun Y _ _ ↦ complexKEquiv Y, fun _ _ _ _ _ _ f x ↦ complexKEquiv_natural f x⟩

variable {G} (C : Subgroup G) (X : Type v) [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- For **IV(10.22), Exercise 10**, the action of `WC` on `E_C⁻¹R(C) ⊗ K(X^C)`: an element `n` of
the normalizer acts by conjugation on `E_C⁻¹R(C)` and by the translation with `n⁻¹` on `K(X^C)`.
It is compatible with the action on `K_C(X^C)`, the elements of `C` act trivially, and
`eulerInvariants C X` is the ring of invariants. -/
theorem exercise_IV_10_22_10_action :
    (∀ (n : Subgroup.normalizer (C : Set G)) (r : EulerRing C)
      (a : ComplexK (fixedPointsSet C X)), normalizerAction X n (r ⊗ₜ a) =
        conjEulerRing n r ⊗ₜ complexKMap _ (continuous_normalizerTranslation n) a) ∧
    (∀ (n : Subgroup.normalizer (C : Set G))
      (z : ContinuousK C (TrivialGSpace C (fixedPointsSet C X))),
        eulerK C _ (normalizerK n z) = normalizerAction X n (eulerK C _ z)) ∧
    (∀ n : Subgroup.normalizer (C : Set G), (n : G) ∈ C → ∀ y, normalizerAction X n y = y) ∧
    ∀ y, y ∈ eulerInvariants C X ↔ ∀ n, normalizerAction X n y = y :=
  ⟨normalizerAction_tmul, eulerK_normalizerK, fun _ hn ↦ normalizerAction_of_mem X hn,
    fun _ ↦ Iff.rfl⟩

variable (G)

/-- **IV(10.22), Exercise 10**, for a compact Hausdorff `G`-space `X`. Let `m = |G|`. Restriction to
the fixed point sets of the cyclic subgroups, `K_G(X) → K_C(X^C) → E_C⁻¹R(C) ⊗ K(X^C)`, induces an
isomorphism of `K_G(X)[m⁻¹]` with `(∏ (E_C⁻¹R(C) ⊗ K(X^C))^{WC})[m⁻¹]`, where `C` runs through the
conjugacy classes of cyclic subgroups. -/
theorem exercise_IV_10_22_10_compact [CompactSpace X] [T2Space X] :
    (∃ e : LocalizedModule (cardPowers G) (ContinuousK G X) ≃ₗ[Localization (cardPowers G)]
        LocalizedModule (cardPowers G) (∀ o : CyclicClass G, eulerInvariants o.1.out X),
      ∀ x s, e (LocalizedModule.mk x s) = LocalizedModule.mk (eulerRestriction G X x) s) ∧
    ∀ (x : ContinuousK G X) (o : CyclicClass G),
      (eulerRestriction G X x o : EulerK o.1.out (fixedPointsSet o.1.out X)) =
        eulerK o.1.out _ (fixedK o.1.out X x) :=
  ⟨⟨eulerSplitting G X, localizedEulerRestriction_mk⟩, fun _ _ ↦ rfl⟩

/-- **IV(10.22), Exercise 10**, for a finite `G`-complex `X`: the restrictions to the fixed point
sets of the cyclic subgroups induce an isomorphism of `K_G(X)[m⁻¹]` with
`(∏ (E_C⁻¹R(C) ⊗ K(X^C))^{WC})[m⁻¹]`, `m = |G|`. -/
theorem exercise_IV_10_22_10_complex [TopologicalSpace G] [DiscreteTopology G]
    (X : FiniteGComplex G) :
    ∃ e : LocalizedModule (cardPowers G) (ContinuousK G X.space) ≃ₗ[Localization (cardPowers G)]
        LocalizedModule (cardPowers G) (∀ o : CyclicClass G, eulerInvariants o.1.out X.space),
      ∀ x s, e (LocalizedModule.mk x s) = LocalizedModule.mk (eulerRestriction G X.space x) s :=
  have := X.compactSpace
  have := X.t2Space
  (exercise_IV_10_22_10_compact G X.space).1

end Comparison

section Exactness

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] (P : GTopPair G)
  [CompactSpace P.carrier] [T2Space P.carrier] (hP : IsClosed (P.sub : Set P.carrier))

include hP

/-- For **IV(10.21) and (10.22), Exercise 10**: exactness of `K̃_G(X/A) → K_G(X) → K_G(A)` for a
closed `G`-subspace `A` of a compact Hausdorff `G`-space `X`. -/
theorem exact_IV_10_22_10 :
    Function.Exact (fun y : reducedContinuousK P.quotSpace ↦
        pullContinuousK (⟨Collapse.mk P.sub, fun _ _ ↦ rfl⟩ : P.carrier →[G] P.quotSpace)
          Collapse.continuous_mk y.1)
      (pullContinuousK (⟨Subtype.val, fun _ _ ↦ rfl⟩ : P.sub →[G] P.carrier)
        continuous_subtype_val) :=
  exact_quotSpace P hP

/-- For **IV(10.21)**: the long exact sequence
`K_G^{-n-1}(X) → K_G^{-n-1}(A) → K_G^{-n}(X, A) → K_G^{-n}(X) → K_G^{-n}(A)`, `n ≥ 0`, of
`R(G)`-modules for a compact Hausdorff `G`-space `X` and a closed `G`-subspace `A`. -/
theorem long_exact_sequence_IV_10_21 (n : ℕ) :
    Function.Exact (degreeKMap (n + 1) P.fromSub) (degreeKBoundary n P hP) ∧
      Function.Exact (degreeKBoundary n P hP) (degreeKMap n P.toPair) ∧
        Function.Exact (degreeKMap n P.toPair) (degreeKMap n P.fromSub) :=
  ⟨exact_degreeK_sub n P hP, exact_degreeK_pair n P hP, exact_degreeK_space n P hP⟩

/-- For **IV(10.21)**: the connecting homomorphisms are natural for maps of pairs. -/
theorem boundary_natural_IV_10_21 (n : ℕ) {Q : GTopPair G} [CompactSpace Q.carrier]
    [T2Space Q.carrier] (hQ : IsClosed (Q.sub : Set Q.carrier)) (f : P ⟶ Q)
    (z : degreeK (n + 1) (GTopPair.ofSpace Q.sub : GTopPair G)) :
    degreeKBoundary n P hP (degreeKMap (n + 1) (GTopPair.ofMap (GTopPair.subMap f)) z) =
      degreeKMap n f (degreeKBoundary n Q hQ z) :=
  degreeKBoundary_natural n P hP hQ f z

end Exactness

/-- For **IV(10.21)**, periodicity for trivial actions: `K_G(Y) ⊗ K(S²) ≅ K_G(Y × S²)`, by the
external product, for a compact Hausdorff space `Y` with trivial action of the finite group `G`. -/
theorem periodicity_IV_10_21_trivial (G : Type u) [Group G] [Finite G] (Y : Type)
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    ∃ e : ContinuousK G (TrivialGSpace G Y) ⊗[ℤ] ComplexK KTheory.Sphere2 ≃+*
        ContinuousK G (TrivialGSpace G (Y × KTheory.Sphere2)),
      ∀ a b, e (a ⊗ₜ b) = resK (trivialFst G Y) (continuous_trivialMap _ continuous_fst) a *
        inflateK G (Y × KTheory.Sphere2) (complexKMap Prod.snd continuous_snd b) :=
  ⟨trivialActionBott G Y, trivialActionBott_tmul G Y⟩

end TomDieck
