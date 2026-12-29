module

public import TopComb.AdaptiveMeasurements.Genus
public import TopComb.BorsukUlam
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Borsuk–Ulam for adaptive measurements

The genus bound gives an antipodal coincidence on every finite-dimensional norm sphere when
`2^n` does not exceed the dimension of its ambient space. This is Theorem 1 of M. Ullrich,
*A Borsuk-Ulam theorem for adaptive continuous measurements*, arXiv:2610.33781.
-/

noncomputable section
open Set Topology Metric

namespace TopComb.AdaptiveMeasurements

open Examples

/-- **Adaptive Borsuk–Ulam on the Euclidean unit sphere.** -/
theorem exists_antipodal_eq_sphere {n d : ℕ} (N : AdaptiveMeasurements (Sphere d) n)
    (hd : 2 ^ n ≤ d + 1) : ∃ x, N.eval x = N.eval (-x) := by
  let hi : Function.Involutive (antipode d) := fun x => neg_neg x
  let : MulAction ℤˣ (Sphere d) := Z2.ofInvolution (antipode d) hi
  let : ContinuousConstSMul ℤˣ (Sphere d) :=
    Z2.continuousConstSMul_ofInvolution hi (by fun_prop)
  by_contra! hn
  have hg := N.genusLE_of_distinguishes (by
    intro x
    simpa only [Z2.ofInvolution_neg_one_smul hi, antipode, ContinuousMap.coe_mk] using hn x)
  obtain ⟨f, hfo, hfn⟩ := Z2.genusLE_iff_oddCoordinates.mp hg
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd (by omega : 2 ^ n - 1 ≤ d)
    (f := fun x i => f i x) (by fun_prop) (by
      intro x
      funext i
      simpa only [Z2.ofInvolution_neg_one_smul hi, antipode, ContinuousMap.coe_mk, Pi.neg_apply] using hfo i x)
  obtain ⟨i, hi⟩ := hfn x
  exact hi (congrFun hx i)

/-- **Adaptive Borsuk–Ulam in any finite-dimensional norm.** The sphere may be a subset of an
arbitrary measurement domain `F`; the adaptive selectors have no regularity assumptions. -/
theorem exists_antipodal_eq_norm_sphere {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : Set E)
    (N : AdaptiveMeasurements F n) {R : ℝ} (hR : 0 < R)
    (hF : sphere (0 : E) R ⊆ F) (hd : 2 ^ n ≤ Module.finrank ℝ E) :
    ∃ x : E, ∃ hx : x ∈ sphere (0 : E) R,
      N.eval ⟨x, hF hx⟩ = N.eval ⟨-x, hF (by simpa using hx)⟩ := by
  have hm : 0 < Module.finrank ℝ E := (pow_pos (by omega) n).trans_le hd
  let d := Module.finrank ℝ E - 1
  have hdim : d + 1 = Module.finrank ℝ E := by omega
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  have hne (x : Sphere d) : e (x : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
    intro hz
    have hx0 : (x : EuclideanSpace ℝ (Fin (d + 1))) = 0 := e.injective (hz.trans e.map_zero.symm)
    have hx1 := mem_sphere_zero_iff_norm.mp x.property
    simp [hx0] at hx1
  let r : Sphere d → E := fun x => R • NormedSpace.normalize (e x)
  have hrc : Continuous r := by
    have hec : Continuous fun x : Sphere d => e (x : EuclideanSpace ℝ (Fin (d + 1))) :=
      e.continuous.comp continuous_subtype_val
    exact continuous_const.smul ((hec.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul hec)
  have hr (x : Sphere d) : r x ∈ sphere (0 : E) R := by
    rw [mem_sphere_zero_iff_norm]
    change ‖R • NormedSpace.normalize (e x)‖ = R
    rw [norm_smul, NormedSpace.norm_normalize (hne x), Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hro (x : Sphere d) : r (-x) = -r x := by
    change R • NormedSpace.normalize (e (-(x : EuclideanSpace ℝ (Fin (d + 1))))) =
      -(R • NormedSpace.normalize (e x))
    simp only [NormedSpace.normalize, map_neg, norm_neg, smul_neg]
  let j : C(Sphere d, F) := ⟨fun x => ⟨r x, hF (hr x)⟩, hrc.subtype_mk _⟩
  obtain ⟨x, hx⟩ := (N.comap j).exists_antipodal_eq_sphere (by omega)
  refine ⟨r x, hr x, ?_⟩
  simpa only [eval_comap, j, ContinuousMap.coe_mk, hro] using hx

end TopComb.AdaptiveMeasurements
