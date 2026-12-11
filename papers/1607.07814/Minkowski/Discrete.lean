module

public import Minkowski.Boxes
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-! # Finite summands on a line and contractible summands in the plane -/

namespace Minkowski

open Set
open scoped Pointwise

variable {α : Type*} [Finite α] {Δ : Set (Finset α)}

private theorem finite_realization_of_realizable {d : ℕ} (R : RealizableIn Δ d) :
    ∃ (Y : α → Set ℝ) (μ : ℝ), (∀ i, (Y i).Finite ∧ 0 ∈ Y i) ∧ mcx Y μ = Δ := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨P, μ, hP, hΔ⟩ := R
  let V := Fin d → ℝ
  let Nonface := {σ : Finset α // σ ∉ Δ}
  have witnesses (σ : Nonface) : ∃ y : α → V,
      (∀ i, y i ∈ P i) ∧ ∑ i ∈ σ.val, y i = μ := by
    have hm : μ ∈ ∑ i ∈ σ.val, P i := by
      by_contra e
      exact σ.2 (hΔ ▸ (show σ.val ∈ mcx P μ from e))
    obtain ⟨g, hg, hs⟩ := (mem_finsetSum _ _ _).1 hm
    refine ⟨fun i => if i ∈ σ.val then g i else 0, fun i => ?_, ?_⟩
    · change (if i ∈ σ.val then g i else 0) ∈ P i
      split_ifs with hi
      · exact hg hi
      · exact (hP i).2.2
    · exact (Finset.sum_congr rfl (fun i hi => ite_eq_left hi)).trans hs
  choose y yin ysum using witnesses
  let Y (i : α) : Set V := insert 0 (range fun σ : Nonface => y σ i)
  have yfin (i : α) : (Y i).Finite := (finite_range _).insert _
  have ysub (i : α) : Y i ⊆ P i := by
    rintro z (rfl | ⟨σ, rfl⟩)
    · exact (hP i).2.2
    · exact yin σ i
  have bad_sum (σ : Finset α) (hs : σ ∉ Δ) : μ ∈ ∑ i ∈ σ, Y i :=
    (mem_finsetSum _ _ _).2 ⟨y ⟨σ, hs⟩, fun {i} _ => mem_insert_of_mem _ (mem_range_self _), ysum ⟨σ, hs⟩⟩
  -- Every sum belonging to a face must remain distinct from the target after projection.
  let forbidden : Set V := ⋃ σ : Δ, ∑ i ∈ σ.val, Y i
  have sum_finite (σ : Finset α) : (∑ i ∈ σ, Y i).Finite := by
    induction σ using Finset.induction_on with
    | empty => simp
    | insert i σ hi ih => simpa [Finset.sum_insert hi] using (yfin i).add ih
  have hf : forbidden.Finite := finite_iUnion fun σ => sum_finite σ.val
  have avoid : μ ∉ forbidden := by
    intro h
    obtain ⟨σ, hm⟩ := mem_iUnion.1 h
    have hs : σ.val ∈ mcx P μ := hΔ.symm ▸ σ.2
    exact hs (finsetSum_subset_finsetSum σ.val Y P (fun i _ => ysub i) hm)
  let _ := hf.fintype
  let ev (x : forbidden) := Module.Dual.eval ℝ V (x.val - μ)
  have separates (x : forbidden) : ∃ f : Module.Dual ℝ V, ev x f ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x.val j ≠ μ j :=
      not_forall.1 (fun e => avoid ((funext e) ▸ x.2))
    exact ⟨LinearMap.proj j, sub_ne_zero.2 hj⟩
  obtain ⟨f, sep⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists ev separates
  refine ⟨fun i => f '' Y i, f μ, fun i => ⟨(yfin i).image _, ⟨0, mem_insert _ _, map_zero f⟩⟩, ?_⟩
  ext σ
  change f μ ∉ ∑ i ∈ σ, f '' Y i ↔ σ ∈ Δ
  rw [← image_finsetSum f σ Y]
  constructor
  · intro h
    by_contra hs
    exact h (mem_image_of_mem f (bad_sum σ hs))
  · rintro hs ⟨z, hz, e⟩
    have h := sep ⟨z, mem_iUnion.2 ⟨⟨σ, hs⟩, hz⟩⟩
    change f (z - μ) ≠ 0 at h
    exact h (by rw [map_sub, e, sub_self])

/-- Proposition 7(a). Finite sets containing zero on the real line realize
every finite simplicial complex. -/
theorem exists_finite_realization (hΔ : IsLowerSet Δ) :
    ∃ (Y : α → Set ℝ) (μ : ℝ), (∀ i, (Y i).Finite ∧ 0 ∈ Y i) ∧ mcx Y μ = Δ := by
  classical
  obtain ⟨d, R⟩ := exists_realizableIn hΔ
  exact finite_realization_of_realizable R

/-- Join each real point to the same point one unit above the line. -/
private def tent (Y : Set ℝ) : Set (ℝ × ℝ) := ⋃ y : Y, segment ℝ (0, 1) (y.val, 0)

private theorem tent_base {Y : Set ℝ} {y : ℝ} (hy : y ∈ Y) : (y, 0) ∈ tent Y :=
  mem_iUnion.2 ⟨⟨y, hy⟩, right_mem_segment ..⟩

private theorem tent_height {Y : Set ℝ} {z : ℝ × ℝ} (hz : z ∈ tent Y) :
    0 ≤ z.2 ∧ (z.2 = 0 → z.1 ∈ Y) := by
  obtain ⟨y, hy⟩ := mem_iUnion.1 hz
  obtain ⟨a, b, ha, _, hab, rfl⟩ := hy
  change 0 ≤ a * 1 + b * 0 ∧ (a * 1 + b * 0=0 → a * 0 + b * y.val ∈ Y)
  simp only [mul_one, mul_zero, add_zero, zero_add]
  refine ⟨ha, fun e => ?_⟩
  rw [e, zero_add] at hab
  simp [hab]

private theorem tent_contractible {Y : Set ℝ} (hy : 0 ∈ Y) : ContractibleSpace (tent Y) :=
  (starConvex_iUnion fun (y : Y) => (convex_segment (𝕜 := ℝ) (0, 1) (y.val, 0)).starConvex
    (left_mem_segment ..)).contractibleSpace ⟨0, tent_base hy⟩

omit [Finite α] in
/-- A sum of nonnegative heights vanishes exactly when every summand lies on the base line. -/
private theorem tent_sum_iff {Y : α → Set ℝ} {μ : ℝ} (σ : Finset α) :
    (μ, 0) ∈ ∑ i ∈ σ, tent (Y i) ↔ μ ∈ ∑ i ∈ σ, Y i := by
  constructor
  · intro hm
    obtain ⟨w, hw, eq⟩ := (mem_finsetSum _ _ _).1 hm
    have sum := (prod_mk_sum σ (fun i => (w i).1) (fun i => (w i).2)).trans eq
    have he := congrArg Prod.snd sum
    have zeros := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => (tent_height (hw hi)).1)).1 he
    exact (mem_finsetSum _ _ _).2 ⟨fun i => (w i).1, fun {i} hi => (tent_height (hw hi)).2 (zeros i hi),
      congrArg Prod.fst sum⟩
  · intro hm
    obtain ⟨w, hw, eq⟩ := (mem_finsetSum _ _ _).1 hm
    refine (mem_finsetSum _ _ _).2 ⟨fun i => (w i, 0), fun hi => tent_base (hw hi), ?_⟩
    rw [← prod_mk_sum, eq, Finset.sum_const_zero]

/-- Proposition 7(b). The planar summands are contractible and contain zero.
Their intersection with the horizontal axis recovers the finite realization. -/
theorem exists_contractible_realization (hΔ : IsLowerSet Δ) :
    ∃ (X : α → Set (ℝ × ℝ)) (μ : ℝ × ℝ), (∀ i, 0 ∈ X i ∧ ContractibleSpace (X i)) ∧ mcx X μ = Δ := by
  obtain ⟨Y, μ, hY, hΔY⟩ := exists_finite_realization hΔ
  refine ⟨fun i => tent (Y i), (μ, 0), fun i => ⟨tent_base (hY i).2, tent_contractible (hY i).2⟩, ?_⟩
  rw [← hΔY]
  ext σ
  exact not_congr (tent_sum_iff σ)

end Minkowski
