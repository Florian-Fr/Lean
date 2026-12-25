module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Continuation of positive solutions of linear systems

Let `L_s`, `s ∈ [0, 1]`, be a continuous family of linear maps `(J → ℝ) × X → F` between spaces of
equal finite dimension, and `b ∈ F`. Suppose that the solutions `(v, x)` of `L_s(v, x) = b` with `v
≥ 0` have `v > 0` and are bounded, uniformly in `s`. If there is such a solution for `s = 0`, there
is one for `s = 1` (`exists_nonneg_solution_of_path`).
-/

noncomputable section

open Set Module

namespace TopComb

variable {J X F : Type*} [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ F] in
/-- If the nonnegative solutions of `L z = b` are positive and bounded and there is one, then `L` is
injective. -/
theorem injective_of_solutions_pos {L : ((J → ℝ) × X) →L[ℝ] F} {b : F} {C : ℝ}
    (hpos : ∀ z, 0 ≤ z.1 → L z = b → ∀ j, 0 < z.1 j) (hbd : ∀ z, 0 ≤ z.1 → L z = b → ‖z‖ ≤ C)
    {z : (J → ℝ) × X} (hz : 0 ≤ z.1) (hzb : L z = b) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hL : ∀ t : ℝ, L (z + t • w) = b := fun t => by
    rw [map_add, map_smul, hw, smul_zero, add_zero, hzb]
  let A : Set ℝ := {t | 0 ≤ (z + t • w).1}
  have hc : Continuous fun t : ℝ => (z + t • w).1 := by fun_prop
  have hA : A = univ := by
    refine IsClopen.eq_univ ⟨isClosed_le continuous_const hc, ?_⟩ ⟨0, by simpa [A] using hz⟩
    have : A = ⋂ j, {t | 0 < (z + t • w).1 j} := by
      ext t
      rw [mem_iInter]
      exact ⟨fun ht j => hpos _ ht (hL t) j, fun ht j => (ht j).le⟩
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ((continuous_apply j).comp hc)
  by_contra hw0
  have hw1 : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 : ∀ t : ℝ, |t| * ‖w‖ ≤ C + ‖z‖ := fun t => by
    have h2 : 0 ≤ (z + t • w).1 := by
      have : t ∈ A := hA ▸ mem_univ t
      exact this
    have h3 := hbd _ h2 (hL t)
    have h4 : ‖t • w‖ ≤ ‖z + t • w‖ + ‖z‖ := by
      have := norm_sub_le (z + t • w) z
      rwa [add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_eq_abs] at h4
    linarith
  have h2 := h1 ((C + ‖z‖ + 1) / ‖w‖)
  have h3 : (C + ‖z‖ + 1) / ‖w‖ * ‖w‖ = C + ‖z‖ + 1 := div_mul_cancel₀ _ hw1.ne'
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self ((C + ‖z‖ + 1) / ‖w‖)) hw1.le
  linarith

/-- **Continuation of positive solutions** of a family of square linear systems. -/
theorem exists_nonneg_solution_of_path (hdim : finrank ℝ ((J → ℝ) × X) = finrank ℝ F)
    {L : ℝ → ((J → ℝ) × X) →L[ℝ] F} (hL : Continuous L) {b : F} {C : ℝ}
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 0 ≤ z.1 → L s z = b → ∀ j, 0 < z.1 j)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 0 ≤ z.1 → L s z = b → ‖z‖ ≤ C)
    (h0 : ∃ z, 0 ≤ z.1 ∧ L 0 z = b) : ∃ z, 0 ≤ z.1 ∧ L 1 z = b := by
  let S : Set ℝ := {s | ∃ z, 0 ≤ z.1 ∧ L s z = b}
  have hLc : Continuous fun p : ℝ × ((J → ℝ) × X) => L p.1 p.2 :=
    (hL.comp continuous_fst).clm_apply continuous_snd
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    let T : Set (ℝ × ((J → ℝ) × X)) :=
      (Icc 0 1 ×ˢ Metric.closedBall 0 C) ∩ ({p | 0 ≤ p.2.1} ∩ {p | L p.1 p.2 = b})
    have hT : IsCompact T := (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_eq hLc continuous_const))
    have : S ∩ Icc 0 1 = Prod.fst '' T := by
      ext s
      constructor
      · rintro ⟨⟨z, hz, hzb⟩, hs⟩
        exact ⟨(s, z), ⟨⟨hs, mem_closedBall_zero_iff.2 (hbd s hs z hz hzb)⟩, hz, hzb⟩, rfl⟩
      · rintro ⟨⟨s, z⟩, ⟨⟨hs, -⟩, hz, hzb⟩, rfl⟩
        exact ⟨⟨z, hz, hzb⟩, hs⟩
    rw [this]
    exact (hT.image continuous_fst).isClosed
  refine hclosed.Icc_subset_of_forall_exists_gt h0 (fun s hs t ht => ?_)
    (right_mem_Icc.2 zero_le_one)
  obtain ⟨⟨z, hz, hzb⟩, hs1⟩ := hs
  have hsI : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs1
  have hinj := injective_of_solutions_pos (hpos s hsI) (hbd s hsI) hz hzb
  let e : ((J → ℝ) × X) ≃L[ℝ] F :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L s : ((J → ℝ) × X) →ₗ[ℝ] F) hinj
      hdim).toContinuousLinearEquiv
  have he : (e : ((J → ℝ) × X) →L[ℝ] F) = L s := by ext <;> rfl
  have hinv : ContinuousAt (fun u => ContinuousLinearMap.inverse (L u) b) s := by
    have h1 : ContinuousAt ContinuousLinearMap.inverse (L s) := by
      rw [← he]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
    exact (ContinuousAt.comp (f := L) h1 hL.continuousAt).clm_apply continuousAt_const
  have hs0 : ContinuousLinearMap.inverse (L s) b = z := by
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact (e.symm_apply_eq).2 (hzb.symm.trans (by rw [← he]; rfl))
  have hev1 : ∀ᶠ u in nhds s, ∀ j, 0 < (ContinuousLinearMap.inverse (L u) b).1 j := by
    rw [Filter.eventually_all]
    intro j
    have h2 : ContinuousAt (fun u => (ContinuousLinearMap.inverse (L u) b).1 j) s :=
      (continuous_apply j).continuousAt.comp (continuousAt_fst.comp hinv)
    refine h2.eventually_const_lt ?_
    change 0 < (ContinuousLinearMap.inverse (L s) b).1 j
    rw [hs0]
    exact hpos s hsI z hz hzb j
  have hev2 : ∀ᶠ u in nhds s, L u ∈ range ((↑) : (((J → ℝ) × X) ≃L[ℝ] F) → _) :=
    hL.continuousAt (by rw [← he]; exact ContinuousLinearEquiv.nhds e)
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((hev1.and hev2).filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT ht) |>.exists
  obtain ⟨e', he'⟩ := hu2
  refine ⟨u, ⟨_, fun j => (hu1 j).le, ?_⟩, hu3⟩
  rw [← he', ContinuousLinearMap.inverse_equiv]
  exact e'.apply_symm_apply b

end TopComb
