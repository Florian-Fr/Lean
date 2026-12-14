module

public import Drawable.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Convex and Borel drawable sets

Theorems 2.1, 2.2 and 2.4 of arXiv:2004.01049. Supporting linear functionals
give unit disks in the complement of a convex set, including convex sets with empty interior.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Topology

namespace Drawable

theorem isOpen_N (A : Set P) : IsOpen (N A) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

/-- Theorem 2.2 of arXiv:2004.01049: every drawable set is Borel. -/
theorem theorem_2_2 {D : Set P} (hD : Drawable D) : MeasurableSet D := by
  obtain ⟨n, hpos, w, rfl⟩ := hD
  clear hpos
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih =>
      simp only [stageWith]
      split
      · exact ih.union (isOpen_N (w n)).measurableSet
      · exact ih.diff (isOpen_N (w n)).measurableSet

private theorem drawable_of_compl (op : Set P → Set P) (hop : op univ = univ)
    {D A : Set P} (hA : op A = Dᶜ) : DrawableWith op D := by
  refine ⟨2, by omega, (fun n => if n = 0 then univ else A), ?_⟩
  simp [stageWith, hop, hA]

private theorem exists_supporting_functional {C : Set P} (hC : Convex ℝ C)
    (hne : C.Nonempty) {x : P} (hx : x ∉ C) :
    ∃ f : P →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ C, f y ≤ f x := by
  by_cases hxc : x ∈ closure C
  · by_cases hint : (interior C).Nonempty
    · exact geometric_hahn_banach_of_nonempty_interior_point hC
        (fun h => hx (interior_subset h)) hint
    · let S := affineSpan ℝ C
      have hS : S ≠ ⊤ := fun h => hint (hC.interior_nonempty_iff_affineSpan_eq_top.mpr h)
      have hSne : (S : Set P).Nonempty := hne.mono (subset_affineSpan ℝ C)
      have hdir : S.direction < ⊤ := lt_top_iff_ne_top.mpr fun h =>
        hS ((AffineSubspace.direction_eq_top_iff_of_nonempty hSne).mp h)
      obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hdir inferInstance
      have hxS : x ∈ S :=
        closure_minimal (subset_affineSpan ℝ C) S.isClosed_of_finiteDimensional hxc
      refine ⟨f.toContinuousLinearMap, ?_, fun y hy => ?_⟩
      · intro h
        apply hf
        ext z
        exact congrArg (fun g : P →L[ℝ] ℝ => g z) h
      · have hmem := Submodule.mem_map_of_mem (f := f)
          (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hy) hxS)
        rw [hker, Submodule.mem_bot] at hmem
        change f (y - x) = 0 at hmem
        rw [map_sub] at hmem
        have heq : f y = f x := sub_eq_zero.mp hmem
        exact heq.le
  · obtain ⟨f, a, hCa, hax⟩ := geometric_hahn_banach_closed_point hC.closure isClosed_closure hxc
    refine ⟨f, ?_, fun y hy => (hCa y (subset_closure hy)).le.trans hax.le⟩
    intro hf
    obtain ⟨y, hy⟩ := hne
    have hy' := hCa y (subset_closure hy)
    simp only [hf, zero_apply] at hax hy'
    linarith

private theorem unit_vector_of_functional (f : P →L[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ u : P, ‖u‖ = 1 ∧ ∀ z : P, inner ℝ u z = f z / ‖f‖ := by
  let v := (InnerProductSpace.toDual ℝ P).symm f
  have hn : ‖v‖ = ‖f‖ := (InnerProductSpace.toDual ℝ P).symm.norm_map f
  have hfn : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  refine ⟨‖f‖⁻¹ • v, ?_, fun z => ?_⟩
  · simp [norm_smul, hn, hfn]
  · rw [real_inner_smul_left]
    simp only [v, InnerProductSpace.toDual_symm_apply]
    ring

private theorem exists_closedBall_compl {C : Set P} (hC : Convex ℝ C)
    {x : P} (hx : x ∉ C) : ∃ a : P, x ∈ closedBall a 1 ∧ closedBall a 1 ⊆ Cᶜ := by
  by_cases hne : C.Nonempty
  · obtain ⟨f, hf, hsep⟩ := exists_supporting_functional hC hne hx
    obtain ⟨u, hu, hfu⟩ := unit_vector_of_functional f hf
    refine ⟨x + u, ?_, fun y hy => ?_⟩
    · simp [mem_closedBall, dist_eq_norm, hu]
    · intro hyC
      have hsupport : inner ℝ (y - x) u ≤ 0 := by
        rw [real_inner_comm, hfu, map_sub]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsep y hyC)) (norm_nonneg f)
      have hxy : y - x ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hyC)
      have hnxy : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxy)
      have hdist : ‖(y - x) - u‖ ≤ 1 := by
        simpa [mem_closedBall, dist_eq_norm, sub_add_eq_sub_sub] using hy
      have hsq := norm_sub_sq_real (y - x) u
      rw [hu] at hsq
      have hle : ‖(y - x) - u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((y - x) - u)]
      nlinarith
  · have hCempty : C = ∅ := not_nonempty_iff_eq_empty.mp hne
    exact ⟨x, by simp, by simp [hCempty]⟩

/-- Theorem 2.4 of arXiv:2004.01049: every convex set is closed-disk drawable. -/
theorem theorem_2_4 {C : Set P} (hC : Convex ℝ C) : DrawableLe C := by
  apply drawable_of_compl Nle Nle_univ (A := {a | closedBall a 1 ⊆ Cᶜ})
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, hxa⟩ := mem_Nle.mp hx
    exact ha hxa
  · intro hx
    obtain ⟨a, hxa, ha⟩ := exists_closedBall_compl hC hx
    exact mem_Nle.mpr ⟨a, ha, hxa⟩

private theorem exists_ball_compl {C : Set P} (hC : Convex ℝ C) (hclosed : IsClosed C)
    {x : P} (hx : x ∉ C) : ∃ a : P, x ∈ ball a 1 ∧ ball a 1 ⊆ Cᶜ := by
  by_cases hne : C.Nonempty
  · obtain ⟨f, b, hCb, hbx⟩ := geometric_hahn_banach_closed_point hC hclosed hx
    have hf : f ≠ 0 := by
      intro hf
      obtain ⟨y, hy⟩ := hne
      have hy' := hCb y hy
      simp only [hf, zero_apply] at hy' hbx
      linarith
    obtain ⟨u, hu, hfu⟩ := unit_vector_of_functional f hf
    have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let δ := (f x - b) / ‖f‖
    have hδ : 0 < δ := div_pos (sub_pos.mpr hbx) hfn
    let t := max 0 (1 - δ / 2)
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt zero_lt_one (by linarith)
    have hδt : 1 < δ + t := by
      have := le_max_right 0 (1 - δ / 2)
      change 1 - δ / 2 ≤ t at this
      linarith
    refine ⟨x + t • u, ?_, fun y hy => ?_⟩
    · simpa [mem_ball, dist_eq_norm, norm_smul, hu, abs_of_nonneg ht0] using ht1
    · intro hyC
      have hgap : δ < (f x - f y) / ‖f‖ :=
        (div_lt_div_iff_of_pos_right hfn).mpr (by linarith [hCb y hyC])
      have hi : inner ℝ u ((x + t • u) - y) = (f x - f y) / ‖f‖ + t := by
        rw [show x + t • u - y = (x - y) + t • u by abel,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hfu,
          map_sub]
        ring
      have hc := real_inner_le_norm u ((x + t • u) - y)
      rw [hu, one_mul, hi] at hc
      have hydist : ‖(x + t • u) - y‖ < 1 := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
      linarith
  · have hCempty : C = ∅ := not_nonempty_iff_eq_empty.mp hne
    exact ⟨x, by simp, by simp [hCempty]⟩

/-- Theorem 2.1 of arXiv:2004.01049: every closed convex set is drawable. -/
theorem theorem_2_1 {C : Set P} (hC : Convex ℝ C) (hclosed : IsClosed C) : Drawable C := by
  apply drawable_of_compl N N_univ (A := {a | ball a 1 ⊆ Cᶜ})
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, hxa⟩ := mem_N.mp hx
    exact ha hxa
  · intro hx
    obtain ⟨a, hxa, ha⟩ := exists_ball_compl hC hclosed hx
    exact mem_N.mpr ⟨a, ha, hxa⟩

end Drawable
