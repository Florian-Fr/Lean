module

public import TopComb.AdaptiveMeasurements.Sphere

@[expose] public section

/-!
# Adaptive measurements on operator-norm spheres

On a finite-dimensional subspace where a continuous linear operator is injective, its norm is
a norm on the subspace. The radial map from an ordinary sphere is continuous and odd in the
original topology. Adaptive Borsuk–Ulam therefore applies to the operator-norm sphere without
changing any measurement's topology.
-/

noncomputable section
open Set Metric

namespace TopComb.AdaptiveMeasurements

open Examples

/-- Adaptive antipodal coincidence on the radius-`R` sphere of the norm `x ↦ ‖T x‖`. -/
theorem exists_antipodal_eq_operator_sphere {n : ℕ} {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : AdaptiveMeasurements E n) (T : E →L[ℝ] Y) (hinj : Function.Injective T)
    {R : ℝ} (hR : 0 < R) (hd : 2 ^ n ≤ Module.finrank ℝ E) :
    ∃ x : E, ‖T x‖ = R ∧ N.eval x = N.eval (-x) := by
  have hm : 0 < Module.finrank ℝ E := (pow_pos (by omega) n).trans_le hd
  let d := Module.finrank ℝ E - 1
  have hdim : d + 1 = Module.finrank ℝ E := by omega
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  have hne (x : Sphere d) : T (e (x : EuclideanSpace ℝ (Fin (d + 1)))) ≠ 0 := by
    intro hz
    have hx0 : (x : EuclideanSpace ℝ (Fin (d + 1))) = 0 :=
      e.injective ((hinj (hz.trans T.map_zero.symm)).trans e.map_zero.symm)
    have hx1 := mem_sphere_zero_iff_norm.mp x.property
    simp [hx0] at hx1
  let r : Sphere d → E := fun x => (R / ‖T (e x)‖) • e x
  have hrc : Continuous r := by
    have hec : Continuous fun x : Sphere d => e (x : EuclideanSpace ℝ (Fin (d + 1))) :=
      e.continuous.comp continuous_subtype_val
    exact (continuous_const.div (T.continuous.comp hec).norm
      (fun x => norm_ne_zero_iff.mpr (hne x))).smul hec
  have hr (x : Sphere d) : ‖T (r x)‖ = R := by
    change ‖T ((R / ‖T (e x)‖) • e x)‖ = R
    rw [map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR (norm_pos_iff.mpr (hne x))),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hne x))]
  have hro (x : Sphere d) : r (-x) = -r x := by
    change (R / ‖T (e (-(x : EuclideanSpace ℝ (Fin (d + 1)))))‖) •
      e (-(x : EuclideanSpace ℝ (Fin (d + 1)))) = -((R / ‖T (e x)‖) • e x)
    simp only [map_neg, norm_neg, smul_neg]
  obtain ⟨x, hx⟩ := (N.comap ⟨r, hrc⟩).exists_antipodal_eq_sphere (by omega)
  refine ⟨r x, hr x, ?_⟩
  simpa only [eval_comap, ContinuousMap.coe_mk, hro] using hx

end TopComb.AdaptiveMeasurements
