module

public import TopComb.Cech.SingularComparisonNaturality
public import TopComb.Cech.FreeCircleJoin
public import TopComb.Cech.VietorisBegle
public import TopComb.EulerCharacteristic.SingularComparison
public import TopComb.LocalHomology.Vanishing
public import TopComb.Volovikov.FieldAcyclic
public import TopComb.Arrangement.ChainConeCohomology

/-!
# Simplicial homology and the Čech cohomology of polyhedra

Let `K` be a finite simplicial complex and `k` a field.

* `TopComb.isIso_pointCohomologyMap_of_isENR`: a nonempty Euclidean neighbourhood retract whose
  singular cohomology with coefficients in `k` is that of a point in some degree has the Čech
  cohomology of a point in this degree;
* `TopComb.isIso_pointCohomologyMap_poly`: if the reduced homology groups `H̃_i(K; k)` vanish for
  all `i < N`, then the map of the polyhedron `|K|` to a point induces isomorphisms in Čech
  cohomology with coefficients in `k` in the degrees below `N`;
* `TopComb.isIso_pointCohomologyMap_of_homeomorph`: the same for every space homeomorphic to `|K|`.
  This is the condition on the fibres in the theorem of Vietoris and Begle
  (`TopComb.Cech.vietorisBegle_of_acyclic`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Limits Module TauCeti TopologicalSpace

namespace TopComb

open Cech

section

variable (k : Type) [Field k]

/-- For a Euclidean neighbourhood retract, Čech cohomology with coefficients in a field is singular
cohomology. -/
def cechFieldEquiv {X : Type} [TopologicalSpace X] (hX : IsENR X) (n : ℕ) :
    cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} k) n ≃ₗ[k]
      (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  have := hX.isIso_cechToSingular k (Smith.fieldCoeff.{0, 0} k) n
  (asIso (cechToSingular (TopCat.of X) k (Smith.fieldCoeff.{0, 0} k) n)).toLinearEquiv.trans
    ((Smith.cohomologyDualEquiv.{0, 0} _ n).trans
      (singularCohomologyDualEquiv k (TopCat.of X) n).symm)

variable {k}

/-- A nonempty Euclidean neighbourhood retract whose singular cohomology in degree `n` with
coefficients in the field `k` is that of a point: the map to a point induces an isomorphism in Čech
cohomology in degree `n`. -/
theorem isIso_pointCohomologyMap_of_isENR {X : Type} [TopologicalSpace X] [Nonempty X]
    (hX : IsENR X) {n : ℕ}
    (h0 : n = 0 → PathConnectedSpace X)
    (h1 : n ≠ 0 → Subsingleton
      ((TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)) :
    IsIso (pointCohomologyMap X (Smith.fieldCoeff.{0, 0} k) n) := by
  have hinj := (ModuleCat.mono_iff_injective _).1
    (mono_pointCohomologyMap X (Smith.fieldCoeff.{0, 0} k) n)
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨hinj, ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hpt : IsENR PUnit.{1} :=
      isENR_of_retraction (F := Fin 0 → ℝ) (g := fun _ ↦ 0) (U := univ)
        (r := fun _ ↦ PUnit.unit) continuous_const isOpen_univ (fun _ ↦ mem_univ _)
        continuousOn_const fun _ ↦ rfl
    have := h0 rfl
    have r1 := (Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one k
      (TopCat.of X)).1 ‹_›
    have r2 := (Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one k
      (TopCat.of PUnit.{1})).1 inferInstance
    rw [← (cechFieldEquiv k hX 0).finrank_eq] at r1
    rw [← (cechFieldEquiv k hpt 0).finrank_eq] at r2
    have f1 : Module.Finite k _ := Module.finite_of_finrank_eq_succ r1
    have f2 : Module.Finite k _ := Module.finite_of_finrank_eq_succ r2
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (r2.trans r1.symm)).1 hinj
  · have := h1 hn
    have := (cechFieldEquiv k hX n).toEquiv.subsingleton
    exact fun y => ⟨0, Subsingleton.elim _ _⟩

end

/-- **The fibre condition in the theorem of Vietoris and Begle for polyhedra.** Let `K` be a finite
simplicial complex and `k` a field. If the reduced homology groups `H̃_i(K; k)` vanish for all
`i < N`, including the degree `-1`, then the map of the polyhedron of `K` to a point induces
isomorphisms in Čech cohomology with coefficients in `k` in the degrees below `N`. -/
theorem isIso_pointCohomologyMap_poly {k : Type} [Field k] {ι : Type} [Finite ι]
    {K : PreAbstractSimplicialComplex ι} {N : ℕ} (h : IsAcyclicBelow k K (N + 1)) {n : ℕ}
    (hn : n < N) : IsIso (pointCohomologyMap (Nerve.Poly K) (Smith.fieldCoeff.{0, 0} k) n) := by
  obtain ⟨o⟩ := exists_linearOrder ι
  have e : (PreCx.toCx K).Realization ≃ₜ Nerve.Poly K :=
    PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)
  have hE : IsENR (Nerve.Poly K) :=
    (isENR_realization_of_finite (PreCx.toCx K)).of_homeomorph e
  classical
  obtain ⟨v, hv⟩ := (h.mono (by omega : 1 ≤ N + 1)).exists_mem
  have : Nonempty (Nerve.Poly K) := ⟨e ((PreCx.toCx K).vertex ⟨v, hv⟩)⟩
  have hz (j : ℕ) (hj : j < N) := (LocalHomology.isZero_reducedHomology_iff k K j).2
    (h o (j + 1) (by omega))
  refine isIso_pointCohomologyMap_of_isENR hE (fun h0 => ?_) fun h0 => ?_
  · subst h0
    exact (Volovikov.isZero_reducedSingularHomology_zero_iff_pathConnectedSpace k
      (TopCat.of (Nerve.Poly K))).1 (hz 0 hn)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact (Volovikov.isZero_reducedSingularHomology_succ_iff_subsingleton_singularCohomology k
      (TopCat.of (Nerve.Poly K)) j).1 (hz (j + 1) hn)

/-- The condition of `TopComb.isIso_pointCohomologyMap_poly` for spaces that are homeomorphic to the
polyhedron. -/
theorem isIso_pointCohomologyMap_of_homeomorph {k : Type} [Field k] {ι : Type} [Finite ι]
    {K : PreAbstractSimplicialComplex ι} {N : ℕ} (h : IsAcyclicBelow k K (N + 1)) {X : Type}
    [TopologicalSpace X] (e : Nerve.Poly K ≃ₜ X) {n : ℕ} (hn : n < N) :
    IsIso (pointCohomologyMap X (Smith.fieldCoeff.{0, 0} k) n) := by
  have h' := isIso_pointCohomologyMap_poly h hn
  rw [ConcreteCategory.isIso_iff_bijective] at h' ⊢
  have he := Cech.bijective_cohomologyMap_homeomorph (Smith.fieldCoeff.{0, 0} k) n e (A := ∅) (B := ∅)
    rfl
  refine (Function.Bijective.of_comp_iff' he _).1 ?_
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp h'
  exact (cohomologyMap_apply_comp _ continuous_const continuous_const (fun _ => rfl) _ _ _ x).symm

end TopComb
