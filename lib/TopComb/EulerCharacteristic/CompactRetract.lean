module

public import TopComb.EulerCharacteristic.Additivity
public import TopComb.EquivariantRetracts.Basic
public import TopComb.Cech.TopDegreeBasic

@[expose] public section

/-!
# Compact Euclidean neighbourhood retracts are of finite type

A compact Euclidean neighbourhood retract `X` is a retract of a finite union of closed balls in a
Euclidean space, and its covering dimension is finite. Hence its integral Čech cohomology is
finitely generated in every degree and zero in large degrees (`IsENR.cohomologyFG`), so that its
Euler characteristic `Cech.eulerChar X ∅` is defined. The same holds for the pairs `(X, A)` of
compact Euclidean neighbourhood retracts (`IsENR.cohomologyFG_pair`), with
`χ(X, A) = χ(X) − χ(A)` (`IsENR.eulerChar_pair`).
-/

noncomputable section

open Set Topology CategoryTheory Metric

universe u

namespace TopComb

open Cech

/-- **Retracts have finitely generated Čech cohomology**: if `r ∘ i = id` for `i : X → P`,
`r : P → X` and `Ȟⁿ(P; ℤ)` is finitely generated, then so is `Ȟⁿ(X; ℤ)`. -/
theorem Cech.module_finite_cohomology_of_retract {X P : Type u} [TopologicalSpace X]
    [TopologicalSpace P] {i : X → P} {r : P → X} (hi : Continuous i) (hr : Continuous r)
    (hri : ∀ x, r (i x) = x) (n : ℕ)
    (hP : Module.Finite ℤ (cohomology PUnit.{1} P ∅ intCoeff.{u} n)) :
    Module.Finite ℤ (cohomology PUnit.{1} X ∅ intCoeff.{u} n) := by
  refine Module.Finite.of_surjective (cohomologyMap .rel intCoeff.{u} n hi (fun _ _ => rfl)
    (empty_subset _)).hom fun y => ⟨(cohomologyMap .rel intCoeff.{u} n hr (fun _ _ => rfl)
      (empty_subset _)).hom y, ?_⟩
  rw [cohomologyMap_apply_comp (M := intCoeff.{u}) (i := n) hi hr continuous_id hri
    (empty_subset _) (empty_subset _) (empty_subset _)]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_id (G := PUnit.{1}) (k := .rel) (A := (∅ : Set X)) (M := intCoeff.{u}) (n := n)
      continuous_id (fun _ _ => rfl) (empty_subset _))) y

namespace IsENR

variable {X : Type u} [TopologicalSpace X]

/-- **Compact Euclidean neighbourhood retracts are of finite type**: `Ȟⁱ(X; ℤ)` is finitely
generated for every `i` and zero for large `i`. -/
theorem cohomologyFG [CompactSpace X] (h : IsENR X) : CohomologyFG X ∅ intCoeff.{u} := by
  have := h.metrizableSpace
  obtain ⟨d, hd⟩ := h.exists_hasCoveringDimLE
  refine GradedFG.mk (n := d) (fun n => ?_) fun i hi =>
    subsingleton_cohomology_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2 hd) ∅
      intCoeff.{u} hi
  rcases h with h | ⟨N, e, U, r, he, hU, heU, hr, hre⟩
  · exact (cohomologyFG_of_isEmpty X ∅).1 n
  -- a finite union of closed balls between `e(X)` and `U`
  have hball : ∀ x : X, ∃ ε > 0, closedBall (e x) ε ⊆ U := fun x =>
    nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (heU (mem_range_self x)))
  choose ε hε hεU using hball
  obtain ⟨s, hs⟩ := (isCompact_range he.continuous).elim_finite_subcover
    (fun x : X => ball (e x) (ε x)) (fun _ => isOpen_ball) (by
      rintro _ ⟨x, rfl⟩
      exact mem_iUnion.2 ⟨x, mem_ball_self (hε x)⟩)
  let φ : EuclideanSpace ℝ (Fin N) → ULift.{u} (EuclideanSpace ℝ (Fin N)) := ULift.up
  have hφ : IsEmbedding φ := Homeomorph.ulift.symm.isEmbedding
  set P : Set (ULift.{u} (EuclideanSpace ℝ (Fin N))) := ⋃ x ∈ s, φ '' closedBall (e x) (ε x)
  have hPU : ∀ y ∈ P, y.down ∈ U := by
    intro y hy
    obtain ⟨x, -, z, hz, rfl⟩ := mem_iUnion₂.1 hy
    exact hεU x hz
  have hiP : ∀ x, φ (e x) ∈ P := by
    intro x
    obtain ⟨x', hx', hz⟩ := mem_iUnion₂.1 (hs (mem_range_self x))
    exact mem_iUnion₂.2 ⟨x', hx', _, ball_subset_closedBall hz, rfl⟩
  have hfin := module_finite_cohomology_biUnion_image_convex (M := intCoeff.{u})
    (isClosed_empty (X := ULift.{u} (EuclideanSpace ℝ (Fin N)))) hφ (disjoint_empty _) s
    (fun x => closedBall (e x) (ε x)) (fun x _ => isCompact_closedBall _ _)
    (fun x _ => convex_closedBall _ _) n
  refine module_finite_cohomology_of_retract (P := ↥P) (i := fun x => ⟨φ (e x), hiP x⟩)
    (r := fun y => r y.1.down) ((hφ.continuous.comp he.continuous).subtype_mk _) ?_ hre n hfin
  exact hr.comp_continuous (continuous_uliftDown.comp continuous_subtype_val) fun y => hPU _ y.2

/-- **Pairs of compact Euclidean neighbourhood retracts are of finite type.** -/
theorem cohomologyFG_pair [CompactSpace X] (h : IsENR X) {A : Set X} (hAc : IsClosed A)
    (hA : IsENR ↥A) : CohomologyFG X A intCoeff.{u} := by
  have := h.metrizableSpace
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hAc.isCompact
  exact cohomologyFG_triple_quotient hAc (empty_subset A) h.cohomologyFG hA.cohomologyFG

/-- **The Euler characteristic of a pair of compact Euclidean neighbourhood retracts** is
`χ(X) − χ(A)`. -/
theorem eulerChar_pair [CompactSpace X] (h : IsENR X) {A : Set X} (hAc : IsClosed A)
    (hA : IsENR ↥A) : eulerChar X A = eulerChar X ∅ - eulerChar ↥A ∅ := by
  have := h.metrizableSpace
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hAc.isCompact
  rw [eulerChar_triple hAc (empty_subset A) (h.cohomologyFG_pair hAc hA) hA.cohomologyFG]
  exact (add_sub_cancel_right _ _).symm

end IsENR

end TopComb
