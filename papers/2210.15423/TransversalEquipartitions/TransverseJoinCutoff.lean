module

public import TopComb.Index.Dihedral.Homotopy
public import TopComb.Index.Dihedral.Strata
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# A smooth cutoff at the axes of the join

The radial formula for the join normalizes each factor separately. Its non-scalar coordinates
can be cut off near the two axes without changing the map near any zero on the join. The
scalar coordinate, the difference of the squared norms, already excludes zeros there.
-/

noncomputable section

open Set Filter Topology TopComb.Dihedral
open scoped ContDiff

namespace TransversalEquipartitions

variable {n m e : ℕ}

private def joinFactorCutoff (s : ℝ) : ℝ := Real.smoothTransition (6 * s - 1)

private theorem joinFactorCutoff_zero {s : ℝ} (hs : s ≤ 1 / 6) : joinFactorCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem joinFactorCutoff_one {s : ℝ} (hs : 1 / 3 ≤ s) : joinFactorCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private def joinCutoffWeight (z : Amb n) : ℝ :=
  joinFactorCutoff (‖z 0‖ ^ 2) * joinFactorCutoff (‖z 1‖ ^ 2)

private theorem contDiff_joinFactorNormSq (i : Fin 2) :
    ContDiff ℝ ∞ (fun z : Amb n ↦ ‖z i‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ _ i)

private theorem contDiff_joinCutoffWeight : ContDiff ℝ ∞ (joinCutoffWeight (n := n)) := by
  have hs : ContDiff ℝ ∞ joinFactorCutoff :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (hs.comp (contDiff_joinFactorNormSq 0)).mul (hs.comp (contDiff_joinFactorNormSq 1))

/-- Keep the norm-difference coordinate and cut off the other coordinates near either axis. -/
@[no_expose] def cutoffJoinMap (J : Amb n → Tgt m e) (z : Amb n) : Tgt m e :=
  ((J z).1, joinCutoffWeight z • (J z).2)

@[simp] theorem cutoffJoinMap_fst (J : Amb n → Tgt m e) (z : Amb n) :
    (cutoffJoinMap J z).1 = (J z).1 := by rw [cutoffJoinMap]

/-- The cutoff scales the non-scalar coordinates by a nonnegative factor. -/
theorem cutoffJoinMap_snd_eq_nonneg_smul (J : Amb n → Tgt m e) (z : Amb n) :
    ∃ a : ℝ, 0 ≤ a ∧ (cutoffJoinMap J z).2 = a • (J z).2 := by
  exact ⟨joinCutoffWeight z, mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _), rfl⟩

theorem cutoffJoinMap_eq_of_one_third_le {J : Amb n → Tgt m e} {z : Amb n}
    (h₀ : 1 / 3 ≤ ‖z 0‖ ^ 2) (h₁ : 1 / 3 ≤ ‖z 1‖ ^ 2) : cutoffJoinMap J z = J z := by
  simp [cutoffJoinMap, joinCutoffWeight, joinFactorCutoff_one h₀, joinFactorCutoff_one h₁]

private theorem joinFactorNormSq_eq_half {z : Amb n} (hz : jn z = 1)
    (hd : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0) : ‖z 0‖ ^ 2 = 1 / 2 ∧ ‖z 1‖ ^ 2 = 1 / 2 := by
  unfold jn at hz
  constructor <;> linarith

/-- The cutoff and the original map agree on a neighbourhood of every balanced join point. -/
theorem cutoffJoinMap_eventuallyEq {J : Amb n → Tgt m e} {z : Amb n} (hz : jn z = 1)
    (hd : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0) : cutoffJoinMap J =ᶠ[𝓝 z] J := by
  obtain ⟨h₀, h₁⟩ := joinFactorNormSq_eq_half hz hd
  have he (i : Fin 2) (hi : ‖z i‖ ^ 2 = 1 / 2) :
      ∀ᶠ w in 𝓝 z, 1 / 3 < ‖w i‖ ^ 2 :=
    (isOpen_lt continuous_const (contDiff_joinFactorNormSq i).continuous).mem_nhds
      (by change 1 / 3 < ‖z i‖ ^ 2; rw [hi]; norm_num)
  filter_upwards [he 0 h₀, he 1 h₁] with w hw₀ hw₁
  exact cutoffJoinMap_eq_of_one_third_le hw₀.le hw₁.le

/-- The cutoff preserves the zero set when the first coordinate is the norm difference. -/
theorem cutoffJoinMap_eq_zero_iff {J : Amb n → Tgt m e} {z : Amb n} (hz : jn z = 1)
    (hfst : (J z).1 = ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2) : cutoffJoinMap J z = 0 ↔ J z = 0 := by
  constructor
  · intro h
    have hzero : (J z).1 = 0 := congrArg Prod.fst h
    exact ((cutoffJoinMap_eventuallyEq hz (hfst.symm.trans hzero)).eq_of_nhds).symm.trans h
  · intro h
    simp [cutoffJoinMap, h]

/-- Off the axes the two coordinates are smooth by hypothesis. On the axes the second coordinate
is locally zero by the cutoff, so smoothness there needs only the first coordinate. -/
theorem contDiff_cutoffJoinMap {J : Amb n → Tgt m e}
    (hfst : ContDiff ℝ ∞ (fun z ↦ (J z).1))
    (hsnd : ∀ z : Amb n, z 0 ≠ 0 → z 1 ≠ 0 → ContDiffAt ℝ ∞ (fun w ↦ (J w).2) z) :
    ContDiff ℝ ∞ (cutoffJoinMap J) := by
  refine hfst.prodMk (contDiff_iff_contDiffAt.2 fun z ↦ ?_)
  by_cases h₀ : z 0 = 0
  · refine (contDiffAt_const (c := (0 : Crd m e))).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ w in 𝓝 z, ‖w 0‖ ^ 2 < 1 / 6 :=
      (isOpen_lt (contDiff_joinFactorNormSq (n := n) 0).continuous continuous_const).mem_nhds
        (by change ‖z 0‖ ^ 2 < (1 / 6 : ℝ); rw [h₀]; norm_num)
    filter_upwards [hnear] with w hw
    simp [joinCutoffWeight, joinFactorCutoff_zero hw.le]
  by_cases h₁ : z 1 = 0
  · refine (contDiffAt_const (c := (0 : Crd m e))).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ w in 𝓝 z, ‖w 1‖ ^ 2 < 1 / 6 :=
      (isOpen_lt (contDiff_joinFactorNormSq (n := n) 1).continuous continuous_const).mem_nhds
        (by change ‖z 1‖ ^ 2 < (1 / 6 : ℝ); rw [h₁]; norm_num)
    filter_upwards [hnear] with w hw
    simp [joinCutoffWeight, joinFactorCutoff_zero hw.le]
  exact contDiff_joinCutoffWeight.contDiffAt.smul (hsnd z h₀ h₁)

theorem continuous_cutoffJoinMap {J : Amb n → Tgt m e} (hJ : Continuous J) :
    Continuous (cutoffJoinMap J) :=
  hJ.fst.prodMk (contDiff_joinCutoffWeight.continuous.smul hJ.snd)

/-- Applying the spatial cutoff at each time preserves continuity of the homotopy. -/
theorem continuous_cutoffJoinMap_homotopy {H : ℝ × Amb n → Tgt m e} (hH : Continuous H) :
    Continuous (fun p : ℝ × Amb n ↦ cutoffJoinMap (fun z ↦ H (p.1, z)) p.2) :=
  hH.fst.prodMk ((contDiff_joinCutoffWeight.continuous.comp continuous_snd).smul hH.snd)

/-- Applying the cutoff pointwise in time preserves equivariance. -/
theorem cutoffJoinMap_equivariant {H : ℝ × Amb n → Tgt m e}
    (h : (dihedralAct n m e).Equivariant H) :
    (dihedralAct n m e).Equivariant fun p ↦ cutoffJoinMap (fun z ↦ H (p.1, z)) p.2 where
  map_A₀ t z := by
    have hz := h.map_A₀ t z
    change H (t, ambNeg n 0 z) = tgtNeg m e 0 (H (t, z)) at hz
    change cutoffJoinMap (fun x ↦ H (t, x)) (ambNeg n 0 z) =
      tgtNeg m e 0 (cutoffJoinMap (fun x ↦ H (t, x)) z)
    simp only [cutoffJoinMap, hz, tgtNeg_apply, map_smul]
    simp only [joinCutoffWeight, ambNeg_apply, norm_update_neg]
  map_A₁ t z := by
    have hz := h.map_A₁ t z
    change H (t, ambNeg n 1 z) = tgtNeg m e 1 (H (t, z)) at hz
    change cutoffJoinMap (fun x ↦ H (t, x)) (ambNeg n 1 z) =
      tgtNeg m e 1 (cutoffJoinMap (fun x ↦ H (t, x)) z)
    simp only [cutoffJoinMap, hz, tgtNeg_apply, map_smul]
    simp only [joinCutoffWeight, ambNeg_apply, norm_update_neg]
  map_Aτ t z := by
    have hz := h.map_Aτ t z
    change H (t, ambSwap n z) = tgtSwap m e (H (t, z)) at hz
    change cutoffJoinMap (fun x ↦ H (t, x)) (ambSwap n z) =
      tgtSwap m e (cutoffJoinMap (fun x ↦ H (t, x)) z)
    simp only [cutoffJoinMap, hz, tgtSwap_apply, map_smul]
    simp [joinCutoffWeight, ambSwap_apply, mul_comm]

end TransversalEquipartitions
