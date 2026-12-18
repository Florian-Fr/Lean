module

public import TopComb.Cech.SubgroupTransfer

/-!
# Chapter III, Section 7: the transfer in Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, pp. 141–142. `G` is a finite group
acting on a paracompact Hausdorff space `X` by homeomorphisms (`ParacompactSpace X`,
`T2Space X`, `ContinuousConstSMul G X`), `A ⊆ X` is closed and invariant, `X* = X/G` is
`MulAction.orbitRel.Quotient G X` and `A* = π(A)`. Čech cohomology with coefficients in a module
`M` over a commutative ring `R` is `TopComb.Cech.cohomology PUnit X A M n`.

* The transfer `μ^* : Ȟⁿ(X, A; M) → Ȟⁿ(X*, A*; M)` is `TopComb.Cech.transferCohomology`, the
  limit of the transfers of the nerves `K(𝒰)` over the regular `G`-coverings `𝒰` (p. 141, in
  the dual form of p. 142); `π^*` is `TopComb.Cech.quotientProjCohomologyMap`, the map of the
  orbit map. The action of `g ∈ G` on `Ȟⁿ(X, A; M)` is the map `g^*` of `x ↦ g x`
  (`TopComb.Cech.smulCohomologyMap`); `TopComb.Cech.cohomologyRep` is the representation
  `g ↦ (g⁻¹)^*`, whose invariants are `Ȟⁿ(X, A; M)^G`.
* (7.1) in cohomology: `equation_III_7_1`.
* Theorem III.7.2 in cohomology: `theorem_III_7_2`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u v

variable {G : Type*} [Group G] [Fintype G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]

/-- **(7.1)** (p. 141, with the duals in cohomology of p. 142). Let `X` be a paracompact
`G`-space, `G` finite, and `A ⊆ X` a closed invariant subspace. Then `μ^* π^* = |G|` on
`Ȟⁿ(X*, A*; M)` and `π^* μ^* = σ^* = ∑_{g ∈ G} g^*` on `Ȟⁿ(X, A; M)`. -/
theorem equation_III_7_1 {A : Set X} (_hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A)
    {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) :
    quotientProjCohomologyMap G A M n ≫ transferCohomology M n hA = Fintype.card G • 𝟙 _ ∧
      transferCohomology M n hA ≫ quotientProjCohomologyMap G A M n =
        ∑ g : G, smulCohomologyMap M n hA g :=
  ⟨quotientProjCohomologyMap_comp_transferCohomology M n hA,
    transferCohomology_comp_quotientProjCohomologyMap M n hA⟩

/-- **Theorem III.7.2**, the dual statement in Čech cohomology (p. 142). Let `X` be a
paracompact `G`-space, `G` finite, and `A ⊆ X` a closed invariant subspace. Let `k` be a field in
which `|G|` is invertible and `M` a `k`-module. Then Theorem III.2.4 holds in Čech cohomology
with `(K, L)` replaced by `(X, A)`: `π^* : Ȟⁿ(X*, A*; M) → Ȟⁿ(X, A; M)` maps isomorphically onto
the invariants `Ȟⁿ(X, A; M)^G`, the transfer `μ^* : Ȟⁿ(X, A; M) → Ȟⁿ(X*, A*; M)` restricted to
the invariants is an isomorphism, and `ker μ^* = ker σ^*`. -/
theorem theorem_III_7_2 {A : Set X} (_hAc : IsClosed A) (hA : ∀ g : G, g • A ⊆ A)
    (k : Type v) [Field k] (hk : (Fintype.card G : k) ≠ 0) (M : ModuleCat.{max u v} k)
    (n : ℕ) :
    Function.Bijective ((quotientProjCohomologyMap G A M n).hom.codRestrict
        (cohomologyRep M n hA).invariants (quotientProjCohomologyMap_mem_invariants M n hA)) ∧
      Function.Bijective ((transferCohomology M n hA).hom ∘ₗ
        (cohomologyRep M n hA).invariants.subtype) ∧
      LinearMap.ker (transferCohomology M n hA).hom =
        LinearMap.ker (∑ g : G, smulCohomologyMap M n hA g).hom :=
  ⟨bijective_quotientProjCohomologyMap_invariants hA hk.isUnit,
    bijective_transferCohomology_invariants hA hk.isUnit,
    ker_transferCohomology_eq_ker_sum_smulCohomologyMap hA hk.isUnit⟩

end CompactTransformationGroups
