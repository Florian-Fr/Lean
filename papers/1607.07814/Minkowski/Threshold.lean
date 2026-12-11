module

public import Minkowski.ConvexBodies
public import Minkowski.Unbounded
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # One-dimensional realizations and threshold complexes

On an oriented line, the right endpoint of the sum of intervals through the
origin is the sum of their right endpoints. Taking the threshold in the
positive direction identifies Minkowski faces with strict weighted sublevels.
-/

@[expose] public section

namespace Minkowski

open Set
open scoped Pointwise Topology

variable {α : Type*}

/-- Orient or reparametrize a one-dimensional realization by a linear
homeomorphism. This preserves the complex on the same labeled vertices. -/
private theorem transport_realization {E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F] (e : E ≃L[ℝ] F)
    {P : α → Set E} (hP : Admissible P) (u : E) :
    Admissible (fun i => e '' P i) ∧ mcx (fun i => e '' P i) (e u) = mcx P u := by
  refine ⟨fun i => ⟨(hP i).1.linear_image e.toLinearEquiv.toLinearMap, (hP i).2.1.image e.continuous,
    0, (hP i).2.2, map_zero e⟩, ?_⟩
  ext σ
  change e u ∉ ∑ i ∈ σ, e '' P i ↔ u ∉ ∑ i ∈ σ, P i
  rw [← Set.image_finsetSum e σ P]
  exact not_congr e.injective.mem_set_image

/-- The upper endpoint of each interval supplies its weight for a positive
test point. Equality with the cutoff is a nonface. -/
private theorem mem_mcx_real_iff {P : α → Set ℝ} (hP : Admissible P) {w : α → ℝ}
    (last : ∀ i, IsGreatest (P i) (w i)) {t : ℝ} (ht : 0 ≤ t) (σ : Finset α) :
    σ ∈ mcx P t ↔ ∑ i ∈ σ, w i < t := by
  change t ∉ ∑ i ∈ σ, P i ↔ ∑ i ∈ σ, w i < t
  rw [← not_le]
  apply not_congr
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := (Set.mem_finsetSum _ _ _).mp h
    exact Finset.sum_le_sum fun i hi => (last i).2 (hq hi)
  · intro h
    have zero : (0 : ℝ) ∈ ∑ i ∈ σ, P i := by
      simpa using Set.finsetSum_mem_finsetSum σ P (fun _ => 0) (fun i _ => (hP i).2.2)
    have top := Set.finsetSum_mem_finsetSum σ P w fun i _ => (last i).1
    exact (hP.convex_sum σ).ordConnected.out zero top ⟨ht,h⟩

/-- A strict sublevel of nonnegative vertex weights with positive cutoff has
an explicit realization by the intervals `[0, w i]` on the real line. -/
theorem realizableIn_one_of_threshold {Δ : Set (Finset α)} (w : α → ℝ) {t : ℝ} (ht : 0 < t)
    (hw : ∀ i, 0 ≤ w i) (faces : ∀ σ, σ ∈ Δ ↔ ∑ i ∈ σ, w i < t) : RealizableIn Δ 1 := by
  let P (i : α) := Icc (0 : ℝ) (w i)
  have hp : Admissible P := fun i => ⟨convex_Icc _ _, isCompact_Icc, le_rfl, hw i⟩
  have last (i : α) : IsGreatest (P i) (w i) := ⟨⟨hw i, le_rfl⟩, fun _ h => h.2⟩
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨admissible, same⟩ := transport_realization e hp t
  exact ⟨fun i => e '' P i, e t, admissible, same.trans
    (Set.ext fun σ => (mem_mcx_real_iff hp last ht.le σ).trans (faces σ).symm)⟩

/-- A nonvoid one-dimensional realization can use strictly positive vertex
weights. Thicken first, then orient the real line toward the cutoff. -/
theorem RealizableIn.positive_threshold_weights [Finite α] {Δ : Set (Finset α)}
    (R : RealizableIn Δ 1) (hempty : ∅ ∈ Δ) :
    ∃ (w : α → ℝ) (t : ℝ), (∀ i, 0 < w i) ∧ 0 < t ∧ ∀ σ, σ ∈ Δ ↔ ∑ i ∈ σ, w i < t := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨P, u, hp, inside, model⟩ := R.with_interior
  have u_ne : u ≠ 0 := by
    intro eq
    have h : (∅ : Finset α) ∈ mcx P u := model.symm ▸ hempty
    simp [mcx, eq] at h
  let a := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have ne : a u ≠ 0 := fun h => u_ne (a.injective (h.trans (map_zero a).symm))
  obtain ⟨e, ht⟩ : ∃ e : (Fin 1 → ℝ) ≃L[ℝ] ℝ, 0 < e u := by
    rcases lt_or_gt_of_ne ne with neg | pos
    · exact ⟨a.trans (LinearIsometryEquiv.neg (E := ℝ) ℝ).toContinuousLinearEquiv, neg_pos.mpr neg⟩
    · exact ⟨a, pos⟩
  obtain ⟨hq, same⟩ := transport_realization e hp u
  have neighborhood (i : α) : (0 : ℝ) ∈ interior (e '' P i) := by
    change (0 : ℝ) ∈ interior (e.toHomeomorph '' P i)
    rw [← e.toHomeomorph.image_interior]
    exact ⟨0,inside i,map_zero e⟩
  choose w last using fun i => (hq i).2.1.exists_isGreatest ⟨0, (hq i).2.2⟩
  have positive (i : α) : 0 < w i := by
    obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (neighborhood i))
    have h : δ/2 ∈ e '' P i := sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    exact (half_pos hδ).trans_le ((last i).2 h)
  refine ⟨w, e u, positive, ht, fun σ => ?_⟩
  rw [← model, ← same]
  exact mem_mcx_real_iff hq last ht.le σ

variable [Finite α] {Δ : Set (Finset α)}

/-- Every positive-cutoff threshold description has dimension exactly one.
The empty face prevents a realization in dimension zero. -/
private theorem ctd_one_of_threshold (hΔ : IsLowerSet Δ) (w : α → ℝ) {t : ℝ} (ht : 0 < t)
    (hw : ∀ i, 0 ≤ w i) (faces : ∀ σ, σ ∈ Δ ↔ ∑ i ∈ σ, w i < t) : ctd Δ = 1 := by
  have upper := (realizableIn_one_of_threshold w ht hw faces).ctd_le
  have hempty : (∅ : Finset α) ∈ Δ := (faces ∅).2 (by simpa using ht)
  have positive : ctd Δ ≠ 0 := fun h => ((ctd_eq_zero_iff hΔ).1 h ▸ hempty : (∅ : Finset α) ∈ (∅ : Set (Finset α)))
  omega

/-- The dimension-one characterization of threshold complexes, with a
positive cutoff and strictly positive vertex weights. -/
theorem ctd_eq_one_iff_threshold (hΔ : IsLowerSet Δ) :
    ctd Δ = 1 ↔ ∃ (w : α → ℝ) (t : ℝ), (∀ i, 0 < w i) ∧ 0 < t ∧
      ∀ σ, σ ∈ Δ ↔ ∑ i ∈ σ, w i < t := by
  constructor
  · intro one
    have R := realizableIn_ctd (exists_realizableIn hΔ)
    rw [one] at R
    apply R.positive_threshold_weights
    by_contra he
    have void : Δ = ∅ := eq_empty_iff_forall_notMem.2 fun σ hs => he (hΔ (Finset.empty_subset σ) hs)
    rw [void, ctd_empty] at one
    contradiction
  · rintro ⟨w, t, hw, ht, faces⟩
    exact ctd_one_of_threshold hΔ w ht (fun i => (hw i).le) faces

/-- The characterization also holds when the threshold presentation permits
zero weights. For finite vertex sets strictly positive weights suffice. -/
theorem ctd_eq_one_iff_nonnegative_threshold (hΔ : IsLowerSet Δ) :
    ctd Δ = 1 ↔ ∃ (w : α → ℝ) (t : ℝ), (∀ i, 0 ≤ w i) ∧ 0 < t ∧
      ∀ σ, σ ∈ Δ ↔ ∑ i ∈ σ, w i < t := by
  constructor
  · intro h
    obtain ⟨w, t, hw, ht, faces⟩ := (ctd_eq_one_iff_threshold hΔ).1 h
    exact ⟨w, t, fun i => (hw i).le, ht, faces⟩
  · rintro ⟨w, t, hw, ht, faces⟩
    exact ctd_one_of_threshold hΔ w ht hw faces

end Minkowski
