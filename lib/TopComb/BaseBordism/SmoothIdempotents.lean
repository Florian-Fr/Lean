module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# A smooth retraction onto the idempotents of a Banach algebra

Let `A` be a real Banach algebra. There is a map `ρ : A → A` that is the identity on the set of the
idempotents and such that near each idempotent `ρ` is smooth with idempotent values
(`TopComb.BaseBordism.exists_retraction_idempotents`). With `u = 2 B - 1` it is
`ρ(B) = (1 + u s(u²)⁻¹) / 2`, where `s` is a smooth inverse of `x ↦ x²` near `1`.

So a continuous family of projections can be replaced by a smooth one: approximate it by a smooth
family of operators and apply `ρ` (`TopComb.BaseBordism.exists_uniform_retraction`).
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace TopComb.BaseBordism

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **Smooth square roots near `1`** in a Banach algebra. -/
theorem exists_smooth_sqrt : ∃ s : A → A, s 1 = 1 ∧ (∀ᶠ y in 𝓝 (1 : A), s y * s y = y ∧
    ContDiffAt ℝ ∞ s y) ∧ ∀ᶠ w in 𝓝 (1 : A), s (w * w) = w := by
  let f : A → A := fun x => x * x
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul contDiff_id
  have hD (x : A) : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiable (by simp) x).hasFDerivAt
  have hD₁ (v : A) : fderiv ℝ f 1 v = (2 : ℝ) • v := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (1 : A)).mul' (hasFDerivAt_id (1 : A))
    rw [show fderiv ℝ f 1 = _ from h.fderiv]
    simp [two_smul]
  let e₁ : A ≃L[ℝ] A := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have he₁ : fderiv ℝ f 1 = (e₁ : A →L[ℝ] A) := ContinuousLinearMap.ext fun v => hD₁ v
  have hs : HasStrictFDerivAt f (e₁ : A →L[ℝ] A) 1 := by
    have h : ContDiffAt ℝ ∞ f 1 := hf.contDiffAt
    exact h.hasStrictFDerivAt (he₁ ▸ hD 1) (by simp)
  let Φ := hs.toOpenPartialHomeomorph f
  have hΦ : (Φ : A → A) = f := hs.toOpenPartialHomeomorph_coe
  have h1 : (1 : A) ∈ Φ.source := hs.mem_toOpenPartialHomeomorph_source
  have hf1 : f 1 = 1 := one_mul 1
  have h1' : (1 : A) ∈ Φ.target := by
    have := Φ.map_source h1
    rwa [hΦ, hf1] at this
  have hs1 : Φ.symm 1 = 1 := by
    have := Φ.left_inv h1
    rwa [hΦ, hf1] at this
  have hu : ∀ᶠ x in 𝓝 (1 : A), ∃ e : A ≃L[ℝ] A, (e : A →L[ℝ] A) = fderiv ℝ f x := by
    have h₂ : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    exact h₂.continuousAt.eventually (he₁ ▸ ContinuousLinearEquiv.nhds e₁)
  refine ⟨Φ.symm, hs1, ?_, ?_⟩
  · have h₃ : Tendsto Φ.symm (𝓝 1) (𝓝 1) := by
      have := Φ.continuousAt_symm h1'
      rwa [ContinuousAt, hs1] at this
    filter_upwards [Φ.open_target.mem_nhds h1', h₃.eventually hu] with y hy ⟨e, he⟩
    refine ⟨?_, Φ.contDiffAt_symm hy (f₀' := e) ?_ ?_⟩
    · have := Φ.right_inv hy
      rwa [hΦ] at this
    · rw [he, hΦ]
      exact hD _
    · rw [hΦ]
      exact hf.contDiffAt
  · filter_upwards [Φ.open_source.mem_nhds h1] with w hw
    have := Φ.left_inv hw
    rwa [hΦ] at this

/-- **A smooth retraction onto the idempotents** of a Banach algebra: `ρ` is the identity on the
idempotents, and near each idempotent it is smooth and has idempotent values. -/
theorem exists_retraction_idempotents : ∃ ρ : A → A, (∀ q, IsIdempotentElem q → ρ q = q) ∧
    ∀ q, IsIdempotentElem q → ∀ᶠ B in 𝓝 q, IsIdempotentElem (ρ B) ∧ ContDiffAt ℝ ∞ ρ B := by
  obtain ⟨s, hs1, hs, hs'⟩ := exists_smooth_sqrt (A := A)
  let u : A → A := fun B => (2 : ℝ) • B - 1
  have hu : ContDiff ℝ ∞ u := (contDiff_id.const_smul (2 : ℝ)).sub contDiff_const
  let y : A → A := fun B => u B * u B
  have hy : ContDiff ℝ ∞ y := hu.mul hu
  let w : A → A := fun B => s (y B)
  let ρ : A → A := fun B => (2⁻¹ : ℝ) • (1 + u B * Ring.inverse (w B))
  have hyq {q : A} (hq : IsIdempotentElem q) : y q = 1 := by
    have h : q * q = q := hq
    change ((2 : ℝ) • q - 1) * ((2 : ℝ) • q - 1) = 1
    rw [mul_sub, sub_mul, smul_mul_smul_comm, h, mul_one, one_mul, mul_smul, two_smul ℝ q,
      two_smul]
    abel
  have hwq {q : A} (hq : IsIdempotentElem q) : w q = 1 := (congrArg s (hyq hq)).trans hs1
  refine ⟨ρ, fun q hq => ?_, fun q hq => ?_⟩
  · simp only [ρ, hwq hq, Ring.inverse_one, mul_one, u]
    rw [add_sub_cancel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hyt : Tendsto y (𝓝 q) (𝓝 1) := hyq hq ▸ hy.continuous.tendsto q
  have hst : Tendsto s (𝓝 1) (𝓝 1) := by
    have := (hs.self_of_nhds.2.continuousAt).tendsto
    rwa [hs1] at this
  have hwt : Tendsto w (𝓝 q) (𝓝 1) := hst.comp hyt
  have hit : Tendsto (Ring.inverse : A → A) (𝓝 1) (𝓝 1) := by
    have := (NormedRing.inverse_continuousAt (1 : Aˣ)).tendsto
    rwa [Units.val_one, Ring.inverse_one] at this
  -- the conjugate of the root by `u`
  let w' : A → A := fun B => u B * w B * u B * Ring.inverse (y B)
  have hw't : Tendsto w' (𝓝 q) (𝓝 1) := by
    have h₁ := (((hu.continuous.tendsto q).mul hwt).mul (hu.continuous.tendsto q)).mul
      (hit.comp hyt)
    rwa [mul_one, mul_one, show u q * u q = 1 from hyq hq] at h₁
  have hun : ∀ᶠ z in 𝓝 (1 : A), IsUnit z := Units.isOpen.mem_nhds isUnit_one
  filter_upwards [hyt.eventually hs, hwt.eventually hs', hw't.eventually hs', hyt.eventually hun,
    hwt.eventually hun] with B hB hB₁ hB₂ hyB hwB
  have hww : w B * w B = y B := hB.1
  obtain ⟨Y, hY⟩ := hyB
  obtain ⟨V, hV⟩ := hwB
  have huu : u B * u B = (Y : A) := hY.symm
  have huy : Commute (u B) (Y : A) := huu ▸ (Commute.refl _).mul_right (Commute.refl _)
  have huY : Commute (u B) (↑Y⁻¹ : A) := huy.units_inv_right
  have hw'B : w' B = u B * w B * u B * ↑Y⁻¹ := by
    change _ * Ring.inverse (y B) = _
    rw [← hY, Ring.inverse_unit]
  have hconj : w' B * w' B = y B := by
    have h₁ : u B * ↑Y⁻¹ * u B = 1 := by
      rw [huY.eq, mul_assoc, huu, Units.inv_mul]
    calc w' B * w' B = u B * w B * (u B * ↑Y⁻¹ * u B) * w B * u B * ↑Y⁻¹ := by
          rw [hw'B]; simp only [mul_assoc]
      _ = u B * (w B * w B) * u B * ↑Y⁻¹ := by
          rw [h₁, mul_one, mul_assoc (u B)]
      _ = Y * (u B * u B) * ↑Y⁻¹ := by
          rw [hww, ← hY, huy.eq, mul_assoc (Y : A)]
      _ = y B := by rw [huu, mul_assoc, Units.mul_inv, mul_one, hY]
  have hw'w : w' B = w B := by
    rw [← hB₁, ← hB₂, hconj, hww]
  have hcomm : Commute (u B) (V : A) := by
    have h₁ : u B * w B * u B = w B * (Y : A) := by
      have h := congrArg (· * (Y : A)) (hw'B.symm.trans hw'w)
      simpa only [mul_assoc, Units.inv_mul, mul_one] using h
    have h₂ : u B * w B * (Y : A) = w B * u B * (Y : A) := by
      calc u B * w B * (Y : A) = u B * w B * u B * u B := by rw [← huu, mul_assoc _ (u B)]
        _ = w B * u B * (Y : A) := by rw [h₁, mul_assoc, ← huy.eq, mul_assoc]
    rw [hV]
    exact Y.isUnit.mul_right_cancel h₂
  have hcomm' : Commute (u B) (↑V⁻¹ : A) := hcomm.units_inv_right
  constructor
  · have hρ : ρ B = (2⁻¹ : ℝ) • (1 + u B * ↑V⁻¹) := by
      simp only [ρ]
      rw [← hV, Ring.inverse_unit]
    have h₁ : u B * ↑V⁻¹ * (u B * ↑V⁻¹) = 1 := by
      calc u B * ↑V⁻¹ * (u B * ↑V⁻¹) = u B * u B * (↑V⁻¹ * ↑V⁻¹) := by
            rw [hcomm'.symm.mul_mul_mul_comm]
        _ = (V : A) * V * (↑V⁻¹ * ↑V⁻¹) := by rw [hV, hww]
        _ = 1 := by rw [mul_assoc, ← mul_assoc (V : A) (↑V⁻¹), Units.mul_inv, one_mul,
              Units.mul_inv]
    have h₂ : (1 + u B * ↑V⁻¹) * (1 + u B * ↑V⁻¹) = (2 : ℝ) • (1 + u B * ↑V⁻¹) := by
      rw [add_mul, one_mul, mul_add, mul_one, h₁, two_smul]
      abel
    change ρ B * ρ B = ρ B
    rw [hρ, smul_mul_smul_comm, h₂, smul_smul]
    norm_num
  · have h₁ : ContDiffAt ℝ ∞ w B := hB.2.comp B hy.contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (Ring.inverse : A → A) (w B) := hV ▸ contDiffAt_ringInverse ℝ V
    exact (contDiffAt_const.add (hu.contDiffAt.mul (h₂.comp B h₁))).const_smul _

/-- **Uniform form** of the retraction onto the idempotents: on a compact set `K` of idempotents
there is one `ε > 0` for a given `δ > 0`, such that `ρ` is smooth on the `ε`-balls around the
points `q` of `K`, with idempotent values of distance less than `δ` from `q`. -/
theorem exists_uniform_retraction {K : Set A} (hK : IsCompact K)
    (hKi : ∀ q ∈ K, IsIdempotentElem q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ρ : A → A) (ε : ℝ), 0 < ε ∧ (∀ q, IsIdempotentElem q → ρ q = q) ∧
      ∀ q ∈ K, ∀ B, dist B q < ε →
        IsIdempotentElem (ρ B) ∧ ContDiffAt ℝ ∞ ρ B ∧ dist (ρ B) q < δ := by
  obtain ⟨ρ, h₁, h₂⟩ := exists_retraction_idempotents (A := A)
  have key : ∀ q ∈ K, ∃ r > 0, ∀ B, dist B q < r → IsIdempotentElem (ρ B) ∧
      ContDiffAt ℝ ∞ ρ B ∧ dist (ρ B) q < δ / 2 ∧ dist B q < δ / 2 := by
    intro q hq
    have h₃ : ∀ᶠ B in 𝓝 q, dist (ρ B) q < δ / 2 := by
      have h₄ := (h₂ q (hKi q hq)).self_of_nhds.2.continuousAt.tendsto
      rw [h₁ q (hKi q hq)] at h₄
      exact h₄.eventually (Metric.ball_mem_nhds q (half_pos hδ))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1
      ((h₂ q (hKi q hq)).and (h₃.and (Metric.ball_mem_nhds q (half_pos hδ))))
    exact ⟨r, hr, fun B hB => ⟨(h hB).1.1, (h hB).1.2, (h hB).2.1, (h hB).2.2⟩⟩
  choose! r hr hrK using key
  obtain ⟨ε, hε, hε'⟩ := lebesgue_number_lemma_of_metric (c := fun q : K => Metric.ball q.1 (r q))
    hK (fun _ => Metric.isOpen_ball) fun q hq =>
      mem_iUnion.2 ⟨⟨q, hq⟩, Metric.mem_ball_self (hr q hq)⟩
  refine ⟨ρ, ε, hε, h₁, fun q hq B hB => ?_⟩
  obtain ⟨p, hp⟩ := hε' q hq
  obtain ⟨h₃, h₄, h₅, -⟩ := hrK p p.2 B (hp hB)
  obtain ⟨-, -, -, h₆⟩ := hrK p p.2 q (hp (Metric.mem_ball_self hε))
  refine ⟨h₃, h₄, (dist_triangle_right _ _ (p : A)).trans_lt ?_⟩
  linarith

end TopComb.BaseBordism
