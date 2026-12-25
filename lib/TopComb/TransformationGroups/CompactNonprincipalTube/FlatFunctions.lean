module

public import TopComb.TransformationGroups.CompactNonprincipalTube.RegularizedDistance
public import Mathlib.Analysis.Complex.Exponential

/-!
# Flat functions

A function that is smooth off a closed set `Z`, vanishes on `Z`, and all of whose derivatives are
bounded near `Z` by multiples of every power of the distance to `Z`, is smooth
(`contDiff_of_flat`). This applies to `exp(-1/f)` for the regularized power `f` of the distance to
`Z` (`contDiff_expNegInvGlue_regDist`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Module TopComb.NonprincipalTube
open scoped ContDiff

namespace TopComb.CompactNonprincipalTube

/-- The points outside `Z` at distance at most `1` from `Z`. -/
def nearSet {V : Type*} [PseudoMetricSpace V] (Z : Set V) : Set V := {x ∈ Zᶜ | infDist x Z ≤ 1}

variable {V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : Set V}

theorem hasFDerivAt_zero_of_flat {u : V → F} (h0 : ∀ x ∈ Z, u x = 0)
    (h : WeightedBound (nearSet Z) (fun x => infDist x Z) 0 2 u) {z : V} (hz : z ∈ Z) :
    HasFDerivAt u (0 : V →L[ℝ] F) z := by
  obtain ⟨C, hC, h⟩ := h.norm_le
  refine Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [ball_mem_nhds z one_pos] with x hx
  rw [mem_ball] at hx
  rw [norm_pow, norm_norm, ← dist_eq_norm]
  by_cases hxZ : x ∈ Z
  · rw [h0 x hxZ, norm_zero]
    positivity
  · have h1 : infDist x Z ≤ dist x z := infDist_le_dist_of_mem hz
    refine (h x ⟨hxZ, h1.trans hx.le⟩).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact pow_le_pow_left₀ infDist_nonneg h1 2

/-- **Flat functions are smooth.** -/
theorem contDiff_of_flat (hZ : IsClosed Z) {u : V → F} (h0 : ∀ x ∈ Z, u x = 0)
    (hu : ContDiffOn ℝ ∞ u Zᶜ)
    (h : ∀ (n : ℕ) (m : ℤ), WeightedBound (nearSet Z) (fun x => infDist x Z) n m u) :
    ContDiff ℝ ∞ u := by
  rw [contDiff_infty]
  intro k
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Z
    · exact (hasFDerivAt_zero_of_flat h0 (h 0 2) hx).continuousAt
    · exact hu.continuousOn.continuousAt (hZ.isOpen_compl.mem_nhds hx)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => ?_, by simp, ih (fun x hx => (hasFDerivAt_zero_of_flat h0 (h 0 2) hx).fderiv)
      (hu.fderiv_of_isOpen hZ.isOpen_compl (by simp)) fun n m => ?_⟩
    · by_cases hx : x ∈ Z
      · exact (hasFDerivAt_zero_of_flat h0 (h 0 2) hx).differentiableAt
      · exact (hu.contDiffAt (hZ.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
    · have h1 := (h (n + 1) (m + 1)).fderiv
      rwa [add_sub_cancel_right] at h1

theorem expNegInvGlue_le (k : ℕ) {t : ℝ} (ht : 0 < t) : expNegInvGlue t ≤ k.factorial * t ^ k := by
  have h1 := Real.pow_div_factorial_le_exp t⁻¹ (inv_nonneg.mpr ht.le) k
  rw [expNegInvGlue, ite_eq_right (not_le.mpr ht), Real.exp_neg, inv_le_iff_one_le_mul₀
    (Real.exp_pos _)]
  have h2 : (0 : ℝ) < k.factorial := by positivity
  rw [div_le_iff₀ h2, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)] at h1
  linarith

theorem hasDerivAt_expNegInvGlue {t : ℝ} (ht : 0 < t) :
    HasDerivAt expNegInvGlue (expNegInvGlue t * (t ^ 2)⁻¹) t := by
  have h1 : expNegInvGlue =ᶠ[𝓝 t] fun t => Real.exp (-t⁻¹) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [expNegInvGlue, ite_eq_right (not_le.mpr hs)]
  have h2 := (hasDerivAt_inv ht.ne').neg.exp
  refine (h2.congr_of_eventuallyEq h1).congr_deriv ?_
  rw [h1.eq_of_nhds, neg_neg]
  rfl

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {η : ℝ}
  (hZ : IsClosed Z) (hne : Z.Nonempty) (hη : 0 < η) (hη' : η ≤ 1 / 2)

include hZ hne hη hη'

theorem weightedBound_expNegInvGlue_regDist (n : ℕ) (m : ℤ) :
    WeightedBound (nearSet Z) (fun x => infDist x Z) n m
      (fun x => expNegInvGlue (regDist Z η x)) := by
  set f := regDist Z η with hf
  set N : ℕ := finrank ℝ V + 1 with hN
  have hS : nearSet Z ⊆ Zᶜ := fun x hx => hx.1
  have hO := hZ.isOpen_compl
  have ha : ∀ x ∈ nearSet Z, 0 < infDist x Z := fun x hx => infDist_pos_of_notMem hZ hne hx.1
  have ha1 : ∀ x ∈ nearSet Z, infDist x Z ≤ 1 := fun x hx => hx.2
  have hf0 : ∀ x ∈ Zᶜ, 0 < f x := fun x hx => (regDist_pos_iff hZ hne hη hη').mpr hx
  have hfs : ContDiffOn ℝ ∞ f Zᶜ := contDiffOn_regDist hZ hne hη hη'
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) Zᶜ := hfs.fderiv_of_isOpen hO (by simp)
  have hEs : ContDiffOn ℝ ∞ (fun x => expNegInvGlue (f x)) Zᶜ :=
    expNegInvGlue.contDiff.comp_contDiffOn hfs
  have hfb : ∀ n, WeightedBound (nearSet Z) (fun x => infDist x Z) n N f := fun n k hk => by
    obtain ⟨C, hC, h⟩ := weightedBound_regDist hZ hne hη hη' n k hk
    exact ⟨C, hC, fun z hz => h z hz.1⟩
  obtain ⟨c, hc, hcf⟩ := exists_le_regDist hZ hne hη hη'
  -- the values
  have hval : ∀ m : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ nearSet Z,
      ‖expNegInvGlue (f x)‖ ≤ C * infDist x Z ^ m := by
    intro m
    obtain ⟨C, hC, h⟩ := exists_regDist_le hZ hne hη hη'
    refine ⟨m.toNat.factorial * C ^ m.toNat, by positivity, fun x hx => ?_⟩
    rw [Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
    refine (expNegInvGlue_le m.toNat (hf0 x hx.1)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_le_pow_left₀ (hf0 x hx.1).le (h x) _).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← pow_mul, ← zpow_natCast]
    refine zpow_le_zpow_right_of_le_one₀ (ha x hx) (ha1 x hx) ?_
    have h1 : m ≤ m.toNat := Int.self_le_toNat m
    push_cast
    nlinarith [Int.natCast_nonneg m.toNat, Int.natCast_nonneg (finrank ℝ V)]
  -- the derivative of `-1/f`
  let g : V → (V →L[ℝ] ℝ) := fun x => (f x ^ 2)⁻¹ • fderiv ℝ f x
  have hsq : ContDiffOn ℝ ∞ (fun x => f x ^ 2) Zᶜ := hfs.pow 2
  have hsq0 : ∀ x ∈ Zᶜ, f x ^ 2 ≠ 0 := fun x hx => pow_ne_zero _ (hf0 x hx).ne'
  have hgs : ContDiffOn ℝ ∞ g Zᶜ := (hsq.inv hsq0).smul hfd
  have hgb : ∀ n, WeightedBound (nearSet Z) (fun x => infDist x Z) n
      (-((N : ℤ) + N) + (N - 1)) g := fun n => by
    have h1 : WeightedBound (nearSet Z) (fun x => infDist x Z) n ((N : ℤ) + N)
        (fun x => f x ^ 2) := ((hfb n).bilinear (ContinuousLinearMap.mul ℝ ℝ) (hfb n) hO hS hfs hfs
      ha).congr hO hS fun x _ => pow_two (f x)
    have h2 := WeightedBound.inv hO hS hsq hsq0 ha (c := c ^ 2) (by positivity) (fun x hx => by
      have h3 := pow_le_pow_left₀
        (mul_nonneg hc.le (pow_nonneg infDist_nonneg _)) (hcf x) 2
      rw [abs_of_nonneg (sq_nonneg _)]
      refine le_of_eq_of_le ?_ h3
      rw [mul_pow, zpow_add₀ (ha x hx).ne', zpow_natCast]
      ring) h1
    exact h2.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hfb (n + 1)).fderiv hO hS (hsq.inv hsq0) hfd
      ha
  induction n generalizing m with
  | zero =>
    obtain ⟨C, hC, h⟩ := hval m
    exact weightedBound_zero hC h
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := hval m
    refine weightedBound_succ hC h ?_
    have h1 := (ih (m - 1 - (-((N : ℤ) + N) + (N - 1)))).bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
      (hgb n) hO hS hEs hgs ha
    rw [sub_add_cancel] at h1
    refine h1.congr hO hS fun x hx => ?_
    have h2 := (hasDerivAt_expNegInvGlue (hf0 x hx)).comp_hasFDerivAt x
      ((hfs.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    refine h2.fderiv.trans ?_
    exact mul_smul _ _ _

/-- The function `exp(-1/f)` for the regularized power `f` of the distance to `Z`, with the value
`0` on `Z`, is smooth. -/
theorem contDiff_expNegInvGlue_regDist :
    ContDiff ℝ ∞ (fun x => expNegInvGlue (regDist Z η x)) :=
  contDiff_of_flat hZ (fun x hx => by rw [regDist_eq_zero hη hη' hx, expNegInvGlue.zero])
    (expNegInvGlue.contDiff.comp_contDiffOn (contDiffOn_regDist hZ hne hη hη'))
    (weightedBound_expNegInvGlue_regDist hZ hne hη hη')

end TopComb.CompactNonprincipalTube
