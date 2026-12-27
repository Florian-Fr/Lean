module

public import LecturesOnDiscreteGeometry.Chapter10.SetSystems
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TopComb.VCDimension.Transversals

/-!
# Chapter 10: Nets outside a disk and complete systems

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.4, pp. 251–252.
-/

public section

open Finset MeasureTheory TopComb TopComb.VCDimension

namespace LecturesOnDiscreteGeometry

/-- For a linear form with the coefficients `a` and `b` one of the points `(4, -2)`, `(-4, -2)`,
`(0, 4)` has a value that is at most the minimum of the form on the square `[-1, 1]²`. -/
private theorem exists_le_neg_abs (a b : ℝ) :
    a * 4 + b * -2 ≤ -(|a| + |b|) ∨ a * -4 + b * -2 ≤ -(|a| + |b|) ∨
      a * 0 + b * 4 ≤ -(|a| + |b|) := by
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rw [ha, hb]
  · exact Or.inr (Or.inl (by linarith))
  · rcases le_total a (3 * -b) with h | h
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inl (by linarith)
  · rcases le_total (-a) (3 * -b) with h | h
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (by linarith)

/-- **Half-planes that meet a disk** (pp. 251–252). For every disk in the plane there are three
points outside the disk such that every closed half-plane that meets the disk contains one of them.
For a measure that is concentrated on the disk these three points form an `ε`-net for the system of
the closed half-planes, for every `ε > 0`. -/
theorem page_252_disk (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin 2)), #N = 3 ∧ (∀ x ∈ N, x ∉ Metric.closedBall c r) ∧
      (∀ (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (b : ℝ),
        ({x | φ x ≤ b} ∩ Metric.closedBall c r).Nonempty → ∃ x ∈ N, φ x ≤ b) ∧
      ∀ μ : Measure (EuclideanSpace ℝ (Fin 2)), μ (Metric.closedBall c r)ᶜ = 0 → ∀ ε : ℝ, 0 < ε →
        IsMeasureEpsNet μ {S | ∃ (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (b : ℝ),
          φ ≠ 0 ∧ S = {x | φ x ≤ b}} ε N := by
  classical
  let v (s t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, t]
  have hinj {s t s' t' : ℝ} (h : c + r • v s t = c + r • v s' t') : s = s' ∧ t = t' := by
    have h1 := smul_right_injective _ hr.ne' (add_left_cancel h)
    exact ⟨by simpa [v] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1,
      by simpa [v] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h1⟩
  have hout {s t : ℝ} (h : 4 ≤ |s| ∨ 4 ≤ |t|) : c + r • v s t ∉ Metric.closedBall c r := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, not_le]
    have h1 : 4 ≤ ‖v s t‖ := by
      rcases h with h | h
      · exact h.trans (by simpa [v] using PiLp.norm_apply_le (v s t) 0)
      · exact h.trans (by simpa [v] using PiLp.norm_apply_le (v s t) 1)
    nlinarith
  have hφ (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)) :
      φ u = φ (v 1 0) * u 0 + φ (v 0 1) * u 1 := by
    have h1 : u = u 0 • v 1 0 + u 1 • v 0 1 := by
      ext i
      fin_cases i <;> simp [v]
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (u 1)]
  let N : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {c + r • v 4 (-2), c + r • v (-4) (-2), c + r • v 0 4}
  have key (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (b : ℝ)
      (h : ({x | φ x ≤ b} ∩ Metric.closedBall c r).Nonempty) : ∃ x ∈ N, φ x ≤ b := by
    obtain ⟨y, hy, hyc⟩ := h
    set u := r⁻¹ • (y - c) with hu
    have hyu : y = c + r • u := by
      rw [hu, smul_inv_smul₀ hr.ne', add_sub_cancel]
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_one₀ hr]
      exact mem_closedBall_iff_norm.1 hyc
    set α := φ (v 1 0)
    set β := φ (v 0 1)
    have h1 : -(|α| + |β|) ≤ φ u := by
      rw [hφ]
      have h2 (x : ℝ) (i : Fin 2) : -|x| ≤ x * u i := by
        have h3 : |x * u i| ≤ |x| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) ((PiLp.norm_apply_le u i).trans hu1)
        exact (neg_le_neg h3).trans (neg_abs_le _)
      linarith [h2 α 0, h2 β 1]
    have h4 {s t : ℝ} (h : α * s + β * t ≤ -(|α| + |β|)) : φ (c + r • v s t) ≤ b := by
      have h5 : φ (v s t) ≤ φ u := by
        rw [hφ]
        exact (by simpa [v] using h : _ ≤ _).trans h1
      refine le_trans ?_ (show φ y ≤ b from hy)
      rw [hyu, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h5 hr.le)
    rcases exists_le_neg_abs α β with h | h | h
    · exact ⟨_, by simp [N], h4 h⟩
    · exact ⟨_, by simp [N], h4 h⟩
    · exact ⟨_, by simp [N], h4 h⟩
  refine ⟨N, card_eq_three.2 ⟨_, _, _, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩, ?_, key, ?_⟩
  · linarith [(hinj h).1]
  · linarith [(hinj h).1]
  · linarith [(hinj h).1]
  · intro x hx
    simp only [N, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hout (Or.inl (by norm_num))
    · exact hout (Or.inl (by norm_num))
    · exact hout (Or.inr (by norm_num))
  · rintro μ hμ ε hε _ ⟨φ, b, -, rfl⟩ hS
    obtain ⟨x, hx, hxb⟩ := key φ b (by
      by_contra hne
      have h1 : μ {x | φ x ≤ b} = 0 := measure_mono_null
        (Set.subset_compl_iff_disjoint_right.2 (Set.disjoint_iff_inter_eq_empty.2
          (Set.not_nonempty_iff_eq_empty.1 hne))) hμ
      rw [measureReal_def, h1, ENNReal.toReal_zero] at hS
      linarith)
    exact ⟨x, mem_coe.2 hx, hxb⟩

open scoped Classical in
/-- **Complete systems have only large nets** (p. 252). If the finite set `A` is shattered by `F`,
then every subset `N` of `A` that meets all members of `F` with at least half of the elements of `A`
has at least half of the elements of `A`. Consequently the dimension of `F` is finite if and only if
for every `ε > 0` there is a number `s` such that for all nonempty finite sets `Y` the restriction
of `F` to `Y` has an `ε`-net of at most `s` elements of `Y`. -/
theorem page_252_complete_systems {X : Type*} (F : Set (Set X)) :
    (∀ A N : Finset X, (∀ B ⊆ A, ∃ S ∈ F, S ∩ A = B) → N ⊆ A →
      (∀ S ∈ F, (1 / 2 : ℝ) * #A ≤ #{x ∈ A | x ∈ S} → ∃ x ∈ N, x ∈ S) → #A ≤ 2 * #N) ∧
    ((∃ d, HasVCDimLE F d) ↔ ∀ ε : ℝ, 0 < ε → ∃ s : ℕ, ∀ Y : Finset X, Y.Nonempty →
      ∃ N ⊆ Y, #N ≤ s ∧ ∀ S ∈ F, ε * #Y ≤ #{x ∈ Y | x ∈ S} → ∃ x ∈ N, x ∈ S) := by
  refine ⟨fun A N hA hN h => card_le_two_mul_of_isShattered hA h hN, ?_⟩
  refine Iff.trans ?_ exists_vcDimLE_iff_forall_epsNet
  exact exists_congr fun d => vcDimLE_iff.symm

end LecturesOnDiscreteGeometry
