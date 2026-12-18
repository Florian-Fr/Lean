module

public import TopComb.Cech.NewmanDiameter

/-!
# Chapter III, Section 9: Newman's theorem

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.9.1, Theorems III.9.2–III.9.5 and
Corollaries III.9.6 and III.9.7 (pp. 154–158), in Čech cohomology. A paracompact space is a
paracompact Hausdorff space (`ParacompactSpace X`, `T2Space X`), "finitistic" is
`TopComb.Cech.Finitistic X`, and `Ȟⁿ(X, A; M)` is `TopComb.Cech.cohomology PUnit.{1} X A M n`, the
colimit of the cohomology of the nerves `Hⁿ(K(𝒰), K(𝒰|A); M)` of the open coverings `𝒰` of `X`
(`TopComb.Cech.Covering X`); `TopComb.Cech.toCohomology` is the canonical homomorphism from the
cohomology of a nerve and `TopComb.Cech.cohomologyMap` the map of a map of pairs.

Coefficients: `ℤ_p` is `Smith.fieldCoeff (ZMod p)` and `ℤ` is `TopComb.Cech.intCoeff`. A
vanishing group `Ȟⁱ = 0` is `Subsingleton`, and `Ȟⁿ(X, A; ℤ_p) ≅ ℤ_p`, `Ȟⁿ(X, A; ℤ) ≅ ℤ` are
linear isomorphisms. For a closed subspace `C ⊆ X`, the pair `(C, C ∩ A)` is
`(C, Subtype.val ⁻¹' A)`, and the restriction is the map of the inclusion `C → X`.

Actions: the group `ℤ_p` of Theorem III.9.2 is a group `G` of order `p`. `G` acts by
homeomorphisms (`ContinuousConstSMul G X`); in Theorem III.9.3 a compact Lie group is a compact
group `G` with `TopologicalGroup.IsFiniteDimRealLieGroup G`, acting continuously
(`ContinuousSMul G X`). An action is effective when it is faithful (`FaithfulSMul G X`), and `A`
is invariant when `g • A ⊆ A` for all `g`. The conclusion "there does not exist an effective
action … such that each orbit is contained in some member of `𝒰`" is stated for each such
action: some orbit lies in no member of `𝒰`. In Theorem III.9.3, `G` is nontrivial: the trivial
group acts effectively on a one-point space, whose orbits lie in the single member of a covering.

Manifolds: a topological `n`-manifold is a Hausdorff space `M` with charts to `ℝⁿ`
(`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`), connected when `ConnectedSpace M`; the
1-point compactification is `OnePoint M`. In Theorems III.9.4 and III.9.5 and Corollaries III.9.6
and III.9.7 the compact Lie group `G` is nontrivial and acts continuously and effectively. A
finite open covering in Theorem III.9.4 is a family `U : ι → Set (OnePoint M)` of open sets with
`ι` finite and union `M⁺`, and "with each orbit contained in some member" reads
`(↑) '' G(x) ⊆ U i` in `M⁺`. "Nowhere dense" in Theorem III.9.5 is `IsNowhereDense`. The metric of
Corollary III.9.6 is a metric space structure on `M` (`MetricSpace M`), which induces its
topology; `ℝⁿ` with the euclidean metric in Corollary III.9.7 is `EuclideanSpace ℝ (Fin n)`. In
Corollary III.9.6 "every compact Lie group" ranges over groups `G : Type`.

* Lemma III.9.1: `lemma_III_9_1`.
* Theorem III.9.2: `theorem_III_9_2`.
* Theorem III.9.3: `theorem_III_9_3`.
* Theorem III.9.4: `theorem_III_9_4`.
* Theorem III.9.5: `theorem_III_9_5`.
* Corollary III.9.6: `corollary_III_9_6`.
* Corollary III.9.7: `corollary_III_9_7`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u v

/-- **Lemma III.9.1** (p. 154). Let `π : X → Y` be a surjective map, `B ⊆ Y` closed and
`A = π⁻¹(B)`. Let `𝒰` be a covering of `X` such that the canonical homomorphism
`Hⁿ(K(𝒰), K(𝒰|A)) → Ȟⁿ(X, A)` is onto. If there exists a covering `𝒱` of `Y` such that `π⁻¹𝒱`
refines `𝒰`, then `π^* : Ȟⁿ(Y, B) → Ȟⁿ(X, A)` is onto. -/
theorem lemma_III_9_1 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : Continuous π) (hsurj : Function.Surjective π) {B : Set Y} (_hB : IsClosed B)
    {A : Set X} (hAB : A = π ⁻¹' B) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    (n : ℕ) (𝒰 : Covering X) (h𝒰 : Function.Surjective (toCohomology .rel A M n 𝒰).hom)
    (h𝒱 : ∃ 𝒱 : Covering Y, (𝒱.comap π hπ fun _ _ => rfl).Refines 𝒰) :
    Function.Surjective
      (cohomologyMap (G := PUnit.{1}) .rel M n hπ (fun _ _ => rfl) hAB.le).hom := by
  obtain ⟨𝒱, h⟩ := h𝒱
  exact surjective_cohomologyMap_of_refines hπ hsurj hAB M n 𝒰 h𝒰 𝒱 h

/-- **Theorem III.9.2** (p. 154). Let `X` be a finitistic space and `A ⊆ X` a closed subspace.
Let `p` be a prime and suppose that `Ȟⁱ(X, A; ℤ_p) = 0` for `i > n` and that
`Ȟⁿ(X, A; ℤ_p) ≅ ℤ_p`. Also assume that if `C ⊆ X` is any proper closed subspace, then the
restriction `Ȟⁿ(X, A; ℤ_p) → Ȟⁿ(C, C ∩ A; ℤ_p)` is `0`. Let `𝒰` be any covering of `X` such that
`Hⁿ(K(𝒰), K(𝒰|A); ℤ_p) → Ȟⁿ(X, A; ℤ_p)` is onto. Then there does not exist an effective action
of `ℤ_p` on `X` leaving `A` invariant and such that each orbit is contained in some member
of `𝒰`. -/
theorem theorem_III_9_2 {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hX : Finitistic X) {A : Set X} (hAc : IsClosed A) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hvan : ∀ i, n < i →
      Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i))
    (htop : Nonempty
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) n ≃ₗ[ZMod p] ZMod p))
    (hres : ∀ C : Set X, IsClosed C → C ≠ univ →
      cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
        (continuous_subtype_val : Continuous (Subtype.val : C → X)) (fun _ _ => rfl)
        (subset_rfl : (Subtype.val ⁻¹' A : Set C) ⊆ _) = 0)
    (𝒰 : Covering X)
    (h𝒰 : Function.Surjective
      (toCohomology .rel A (Smith.fieldCoeff.{0, u} (ZMod p)) n 𝒰).hom)
    (G : Type*) [Group G] (hG : Nat.card G = p) [MulAction G X] [ContinuousConstSMul G X]
    [FaithfulSMul G X] (hA : ∀ g : G, g • A ⊆ A) :
    ¬ ∀ x : X, ∃ U ∈ 𝒰.sets, orbit G x ⊆ U :=
  false_of_forall_orbit_subset _ hX hAc hvan htop hres 𝒰 h𝒰 hG hA

/-- **Theorem III.9.3** (p. 155). Let `X` be a finitistic space and `A ⊆ X` a closed subspace.
Suppose that `Ȟⁱ(X, A; ℤ) = 0` for `i > n` and that `Ȟⁿ(X, A; ℤ) ≅ ℤ`. Also assume that if `C` is
any proper closed subspace of `X`, then `Ȟⁿ(X, A; ℤ) → Ȟⁿ(C, C ∩ A; ℤ)` is trivial. Let `𝒰` be
any covering of `X` such that `Hⁿ(K(𝒰), K(𝒰|A); ℤ) → Ȟⁿ(X, A; ℤ)` is onto. Then there does not
exist an effective action of any (nontrivial) compact Lie group on `X` leaving `A` invariant and
such that each orbit is contained in some member of `𝒰`. -/
theorem theorem_III_9_3 {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hX : Finitistic X) {A : Set X} (hAc : IsClosed A) {n : ℕ}
    (hvan : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} i))
    (htop : Nonempty (cohomology PUnit.{1} X A intCoeff.{u} n ≃ₗ[ℤ] ℤ))
    (hres : ∀ C : Set X, IsClosed C → C ≠ univ →
      cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n
        (continuous_subtype_val : Continuous (Subtype.val : C → X)) (fun _ _ => rfl)
        (subset_rfl : (Subtype.val ⁻¹' A : Set C) ⊆ _) = 0)
    (𝒰 : Covering X) (h𝒰 : Function.Surjective (toCohomology .rel A intCoeff.{u} n 𝒰).hom)
    (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] [Nontrivial G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G X] [ContinuousSMul G X]
    [FaithfulSMul G X] (hA : ∀ g : G, g • A ⊆ A) :
    ¬ ∀ x : X, ∃ U ∈ 𝒰.sets, orbit G x ⊆ U :=
  false_of_forall_orbit_subset_int hX hAc hvan htop hres 𝒰 h𝒰 hG hA

/-- **Theorem III.9.4** (p. 156). Let `M` be a connected topological `n`-manifold. Then there is a
finite open covering `𝒰` of the 1-point compactification of `M` such that there is no effective
action of a (nontrivial) compact Lie group on `M` with each orbit contained in some member
of `𝒰`. -/
theorem theorem_III_9_4 {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set (OnePoint M)), (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = univ ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] [Nontrivial G],
        TopologicalGroup.IsFiniteDimRealLieGroup G →
        ∀ [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M],
          ¬ ∀ x : M, ∃ i, ((↑) : M → OnePoint M) '' orbit G x ⊆ U i :=
  exists_finite_covering_not_forall_orbit_subset (n := n)

/-- **Theorem III.9.5** (p. 157). If `G` is a (nontrivial) compact Lie group acting effectively
on a connected topological `n`-manifold `M`, then `M^G` is nowhere dense. -/
theorem theorem_III_9_5 {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] [Nontrivial G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M] :
    IsNowhereDense (fixedPoints G M) :=
  isClosed_fixedPoints_of_continuousSMul.isNowhereDense_iff.2
    (interior_fixedPoints_eq_empty (n := n) hG)

/-- **Corollary III.9.6** (p. 158). Let `M` be a connected manifold and suppose we are given a
metric on `M`. Then there is an `ε > 0` such that, for every (effective) action of a (nontrivial)
compact Lie group `G` on `M`, there exists an orbit of diameter larger than `ε`. -/
theorem corollary_III_9_6 {n : ℕ} {M : Type u} [MetricSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ∃ ε > 0, ∀ (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] [Nontrivial G],
      TopologicalGroup.IsFiniteDimRealLieGroup G →
      ∀ [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M],
        ∃ y : M, ε < diam (orbit G y) :=
  exists_pos_forall_exists_lt_diam_orbit (n := n)

/-- **Corollary III.9.7** (p. 158). Let `ℝⁿ` have the usual euclidean metric. Then an (effective)
action of a (nontrivial) compact Lie group `G` on `ℝⁿ` cannot have orbits of uniformly bounded
diameter. -/
theorem corollary_III_9_7 {n : ℕ} (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
    [Nontrivial G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G (EuclideanSpace ℝ (Fin n))] [ContinuousSMul G (EuclideanSpace ℝ (Fin n))]
    [FaithfulSMul G (EuclideanSpace ℝ (Fin n))] :
    ¬ ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), diam (orbit G y) ≤ C :=
  not_exists_forall_diam_orbit_le G hG

end CompactTransformationGroups
