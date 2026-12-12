module

public import Youden.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral

/-! # Mean and orthant coordinates

For `m+1` observations, the new variables are their common mean parameter `t`
and the `m` signed distances of the first observations below that mean. The
Jacobian is `m+1`. -/

@[expose] public section

noncomputable section

namespace Youden

open Set MeasureTheory
open scoped ENNReal

/-- The first `m` points lie `y i` below `t`, and the last point makes the mean `t`. -/
def meanCoordinates {m : ℕ} (t : ℝ) (y : Fin m → ℝ) : Fin (m+1) → ℝ :=
  Fin.snoc (fun i => t - y i) (t + ∑ i, y i)

@[simp] theorem meanCoordinates_castSucc {m : ℕ} (t : ℝ) (y : Fin m → ℝ) (i : Fin m) :
    meanCoordinates t y i.castSucc = t - y i := by simp [meanCoordinates]

@[simp] theorem meanCoordinates_last {m : ℕ} (t : ℝ) (y : Fin m → ℝ) :
    meanCoordinates t y (Fin.last m) = t + ∑ i, y i := by simp [meanCoordinates]

theorem sum_meanCoordinates {m : ℕ} (t : ℝ) (y : Fin m → ℝ) :
    ∑ j, meanCoordinates t y j = (m+1 : ℕ) * t := by
  rw [Fin.sum_univ_castSucc]
  simp [Finset.sum_sub_distrib]
  ring

theorem sum_sq_meanCoordinates {m : ℕ} (t : ℝ) (y : Fin m → ℝ) :
    ∑ j, (meanCoordinates t y j)^2 =
      (m+1 : ℕ) * t^2 + (∑ i, (y i)^2) + (∑ i, y i)^2 := by
  rw [Fin.sum_univ_castSucc]
  simp only [meanCoordinates_castSucc, meanCoordinates_last]
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Nat.cast_add, Nat.cast_one]
  ring

private theorem measurable_snoc {m : ℕ} :
    Measurable (fun z : ℝ × (Fin m → ℝ) => Fin.snoc (α := fun _ => ℝ) z.2 z.1) := by
  apply Measurable.of_eval
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa using (measurable_fst : Measurable (fun z : ℝ × (Fin m → ℝ) => z.1))
  · simpa [Function.comp_def] using (measurable_pi_apply i).comp (measurable_snd : Measurable (fun z : ℝ × (Fin m → ℝ) => z.2))

private theorem volumePreserving_snoc (m : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin m → ℝ) => Fin.snoc (α := fun _ => ℝ) z.2 z.1) volume volume := by
  convert (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm using 1
  funext z
  exact (Fin.insertNth_last' z.1 z.2).symm

private theorem lintegral_affine (f : ℝ → ℝ≥0∞) (hf : Measurable f) (s : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ u, f u = ENNReal.ofReal a * ∫⁻ t, f (a*t-s) := by
  have htrans := (measurePreserving_add_right (volume : Measure ℝ) (-s)).lintegral_comp hf
  calc
    _ = ∫⁻ u : ℝ, f (u - s) := by simpa [sub_eq_add_neg] using htrans.symm
    _ = ∫⁻ u : ℝ, f (u - s) ∂(ENNReal.ofReal a • Measure.map (a * ·) volume) := by
      rw [show ENNReal.ofReal a • Measure.map (a * ·) volume = volume by
        simpa [abs_of_pos ha] using Real.smul_map_volume_mul_left ha.ne']
    _ = _ := by
      rw [lintegral_smul_measure, lintegral_map (f := fun u : ℝ => f (u-s)) (hf.comp (measurable_id.sub measurable_const)) (measurable_const_mul a)]
      rfl

/-- Substitution from samples to mean and signed distances, valid for every nonnegative
measurable integrand. -/
theorem lintegral_meanAndDistances (m k : ℕ) (hn : 0 < m+k) (f : ℝ × (Fin m → ℝ) → ℝ≥0∞)
    (hf : Measurable f) : ∫⁻ p, f p =
      (m+k : ℕ) * ∫⁻ t : ℝ, ∫⁻ y : Fin m → ℝ, f (k*t+∑ i, y i, fun i => t-y i) := by
  let a : ℝ := (m+k : ℕ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hn
  let g (x : Fin m → ℝ) (t : ℝ) := f (a*t - ∑ i, x i, x)
  have hg : Measurable (Function.uncurry g) :=
    hf.comp (by fun_prop : Measurable (fun z : (Fin m → ℝ) × ℝ => (a*z.2 - ∑ i, z.1 i, z.1)))
  calc
    _ = ∫⁻ x : Fin m → ℝ, ∫⁻ u : ℝ, f (u,x) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod_symm _ hf.aemeasurable
    _ = ∫⁻ x : Fin m → ℝ, ENNReal.ofReal a * ∫⁻ t : ℝ, g x t := by
      apply lintegral_congr
      intro x
      exact lintegral_affine _ (hf.comp (measurable_id.prodMk measurable_const)) _ ha
    _ = ENNReal.ofReal a * ∫⁻ t : ℝ, ∫⁻ x : Fin m → ℝ, g x t := by
      rw [lintegral_const_mul _ hg.lintegral_prod_right, lintegral_lintegral_swap hg.aemeasurable]
    _ = _ := by
      have hcast : ENNReal.ofReal a = (m+k : ℕ) := ENNReal.ofReal_natCast _
      rw [hcast]
      congr 1
      apply lintegral_congr
      intro t
      have hmp := (Measure.measurePreserving_sub_left (volume : Measure (Fin m → ℝ)) (fun _ => t)).lintegral_comp
        (show Measurable (fun x => g x t) from hg.comp (measurable_id.prodMk measurable_const))
      rw [← hmp]
      apply lintegral_congr
      intro y
      unfold g
      apply congrArg (fun r : ℝ => f (r, fun i => t-y i))
      change a * t - ∑ i, (t - y i) = k*t + ∑ i, y i
      simp [a, Finset.sum_sub_distrib]
      ring

/-- Substitution from samples to mean and signed distances, valid for every nonnegative
measurable integrand. -/
theorem lintegral_meanCoordinates (m : ℕ) (f : (Fin (m+1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) : ∫⁻ z, f z =
      (m+1 : ℕ) * ∫⁻ t : ℝ, ∫⁻ y : Fin m → ℝ, f (meanCoordinates t y) := by
  rw [← (volumePreserving_snoc m).lintegral_comp hf]
  simpa [Function.comp_def, meanCoordinates] using
    lintegral_meanAndDistances m 1 (by omega) (fun p => f (Fin.snoc p.2 p.1)) (hf.comp measurable_snoc)

end Youden
