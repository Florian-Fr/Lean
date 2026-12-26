module

public import TopComb.CarnotCaratheodory.Curves
public import TopComb.CarnotCaratheodory.Distance
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Immersed plaques to which vector fields are tangent

Let `V i` be finitely many vector fields of class `C²` on an open subset `U` of a finite-dimensional
space. The points that are reached from a point `q` by short paths with `γ' = Σ uᵢ Vᵢ(γ)` need not
form a neighbourhood of `q`. They contain an immersed piece `P` of a submanifold through `q` to
which the fields are tangent. An absolutely continuous curve that starts at a point of this piece,
and whose velocity is a combination of the fields at almost all times, stays on it for a short time
(`exists_plaque_invariant`). The control distance is continuous at `q` on `P` (`exists_plaque`). No
condition on the brackets is assumed. If they span the space, then `P` is a neighbourhood of `q`.

The piece `P` is the image of an immersion of the greatest dimension among those whose values are
close to `q` for the control distance.

## References

* H. J. Sussmann, *Orbits of families of vector fields and integrability of distributions*,
  Trans. Amer. Math. Soc. 180 (1973).
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures LengthStructure
open scoped Topology ENNReal NNReal

namespace TopComb.CarnotCaratheodory

variable {E ι S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup S]
  [NormedSpace ℝ S]

/-! ### Curves near a point -/

/-- **Confinement.** Let `σ` be an absolutely continuous curve with `‖σ'‖ ≤ C g` at almost all times
at which `σ` is in the closed ball of radius `r` about `σ(t₀)`, where `C ∫ g < r`. Then the curve
stays in this ball. -/
theorem mem_closedBall_of_deriv_le [FiniteDimensional ℝ E] {σ : ℝ → E} {a b t₀ r : ℝ}
    {g : ℝ → ℝ≥0∞} (hab : a ≤ b) (hσ : AbsolutelyContinuousOnInterval σ a b) (ht₀ : t₀ ∈ Icc a b)
    (hg : ∀ᵐ t, t ∈ Icc a b → σ t ∈ Metric.closedBall (σ t₀) r → ‖deriv σ t‖ₑ ≤ g t)
    (hint : ∫⁻ t in Icc a b, g t < ENNReal.ofReal r) :
    ∀ t ∈ Icc a b, σ t ∈ Metric.closedBall (σ t₀) r := by
  have hcont : ContinuousOn σ (Icc a b) := by simpa [uIcc_of_le hab] using hσ.continuousOn
  by_contra! hno
  obtain ⟨t₁, ht₁, ht₁'⟩ := hno
  -- The time closest to `t₀` at which the distance from `σ t₀` is at least `r`.
  have hS : IsCompact (Icc a b ∩ (fun t => dist (σ t) (σ t₀)) ⁻¹' Ici r) :=
    isCompact_Icc.of_isClosed_subset
      (((continuous_id.dist (continuous_const (y := σ t₀))).comp_continuousOn
        hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨T, ⟨hT, hTr⟩, hmin⟩ := hS.exists_isMinOn (f := fun t => |t - t₀|)
    ⟨t₁, ht₁, (not_le.1 fun h => ht₁' (Metric.mem_closedBall.2 h)).le⟩ (by fun_prop)
  have hsub : uIcc t₀ T ⊆ Icc a b := uIcc_subset_Icc ht₀ hT
  have hin : ∀ t ∈ uIoc t₀ T, t ≠ T → σ t ∈ Metric.closedBall (σ t₀) r := by
    intro t ht htT
    by_contra hle
    have h1 := hmin ⟨hsub (uIoc_subset_uIcc ht), (not_le.1 fun h =>
      hle (Metric.mem_closedBall.2 h)).le⟩
    simp only [mem_ofPred_eq] at h1
    rcases le_total t₀ T with h | h
    · rw [uIoc_of_le h] at ht
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [ht.1])] at h1
      exact htT (le_antisymm ht.2 (by linarith))
    · rw [uIoc_of_ge h] at ht
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [ht.2])] at h1
      linarith [ht.1]
  have h1 : ENNReal.ofReal r ≤ ∫⁻ t in uIoc t₀ T, ‖deriv σ t‖ₑ := by
    refine le_trans ?_ (edist_le_lintegral_deriv (hσ.mono (by rwa [uIcc_of_le hab])))
    rw [edist_comm, edist_dist]
    exact ENNReal.ofReal_le_ofReal hTr
  refine (h1.trans ?_).not_gt hint
  calc ∫⁻ t in uIoc t₀ T, ‖deriv σ t‖ₑ ≤ ∫⁻ t in uIoc t₀ T, g t := by
        refine setLIntegral_mono_ae' measurableSet_uIoc ?_
        filter_upwards [volume.ae_ne T, hg] with t htT ht ht'
        exact ht (hsub (uIoc_subset_uIcc ht')) (hin t ht' htT)
    _ ≤ ∫⁻ t in Icc a b, g t := lintegral_mono_set (uIoc_subset_uIcc.trans hsub)

/-- **A linear differential inequality.** Let `w` be an absolutely continuous curve with `w(t₀) = 0`
and `‖w'‖ ≤ g ‖w‖ + h` at almost all times, where `∫ g ≤ 1/2`. Then `‖w‖ ≤ 2 ∫ h`. -/
theorem enorm_le_two_mul_lintegral [FiniteDimensional ℝ E] {w : ℝ → E} {a b t₀ : ℝ}
    {g h : ℝ → ℝ≥0∞} (hab : a ≤ b) (hw : AbsolutelyContinuousOnInterval w a b) (ht₀ : t₀ ∈ Icc a b)
    (h0 : w t₀ = 0) (hgm : AEMeasurable g (volume.restrict (Icc a b)))
    (hg : ∀ᵐ t, t ∈ Icc a b → ‖deriv w t‖ₑ ≤ g t * ‖w t‖ₑ + h t)
    (hint : ∫⁻ t in Icc a b, g t ≤ 2⁻¹) :
    ∀ t ∈ Icc a b, ‖w t‖ₑ ≤ 2 * ∫⁻ t in Icc a b, h t := by
  have hcont : ContinuousOn w (Icc a b) := by simpa [uIcc_of_le hab] using hw.continuousOn
  obtain ⟨T, hT, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hcont.norm
  have hmax' : ∀ t ∈ Icc a b, ‖w t‖ₑ ≤ ‖w T‖ₑ := fun t ht => by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmax ht)
  have hsub : uIcc t₀ T ⊆ Icc a b := uIcc_subset_Icc ht₀ hT
  have h1 : ‖w T‖ₑ ≤ 2⁻¹ * ‖w T‖ₑ + ∫⁻ t in Icc a b, h t := by
    calc ‖w T‖ₑ = edist (w t₀) (w T) := by rw [h0, edist_comm, edist_zero_right]
      _ ≤ ∫⁻ t in uIoc t₀ T, ‖deriv w t‖ₑ :=
          edist_le_lintegral_deriv (hw.mono (by rwa [uIcc_of_le hab]))
      _ ≤ ∫⁻ t in Icc a b, ‖deriv w t‖ₑ := lintegral_mono_set (uIoc_subset_uIcc.trans hsub)
      _ ≤ ∫⁻ t in Icc a b, (g t * ‖w T‖ₑ + h t) := by
          refine setLIntegral_mono_ae' measurableSet_Icc ?_
          filter_upwards [hg] with t ht ht'
          have h1 := hmax' t ht'
          exact (ht ht').trans (by gcongr)
      _ = (∫⁻ t in Icc a b, g t) * ‖w T‖ₑ + ∫⁻ t in Icc a b, h t := by
          rw [lintegral_add_left' (hgm.mul_const _), lintegral_mul_const' _ _ (by simp)]
      _ ≤ 2⁻¹ * ‖w T‖ₑ + ∫⁻ t in Icc a b, h t := by gcongr
  have h2 : 2⁻¹ * ‖w T‖ₑ ≤ ∫⁻ t in Icc a b, h t := by
    have h3 : ‖w T‖ₑ = 2⁻¹ * ‖w T‖ₑ + 2⁻¹ * ‖w T‖ₑ := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    nth_rw 1 [h3] at h1
    exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (by simp) (by simp))).1 h1
  intro t ht
  calc ‖w t‖ₑ ≤ ‖w T‖ₑ := hmax' t ht
    _ = 2 * (2⁻¹ * ‖w T‖ₑ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * ∫⁻ t in Icc a b, h t := by gcongr

/-! ### Invariance -/

/-- An immersion has a left inverse of the same class near the given point. -/
theorem exists_leftInverse_of_injective [FiniteDimensional ℝ S] [FiniteDimensional ℝ E] {f : S → E}
    {s₀ : S} (hf : ContDiffAt ℝ 2 f s₀) (hinj : Function.Injective (fderiv ℝ f s₀)) :
    ∃ π : E → S, ContDiffAt ℝ 2 π (f s₀) ∧ ∀ᶠ s in 𝓝 s₀, π (f s) = s := by
  have := FiniteDimensional.completeSpace ℝ S
  obtain ⟨A, hA⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  have hg : ContDiffAt ℝ 2 (A ∘ f) s₀ := A.contDiff.contDiffAt.comp s₀ hf
  have hd : HasFDerivAt (A ∘ f) ((ContinuousLinearEquiv.refl ℝ S : S ≃L[ℝ] S) : S →L[ℝ] S) s₀ := by
    refine (A.hasFDerivAt.comp s₀ (hf.differentiableAt two_ne_zero).hasFDerivAt).congr_fderiv ?_
    ext s
    exact hA s
  have hs := hg.hasStrictFDerivAt hd two_ne_zero
  refine ⟨hg.localInverse hd two_ne_zero ∘ A, ContDiffAt.comp (f s₀)
    (hg.to_localInverse hd two_ne_zero) A.contDiff.contDiffAt, ?_⟩
  exact hs.eventually_left_inverse

/-- **Invariance of a plaque.** Let the fields `V i` of class `C¹` be tangent to the immersion `f`
of class `C²` near `s₀`. There is a local left inverse `π` of `f` such that a curve with a small
integral of the control norm that meets the image of `f` near `f(s₀)` stays on the set of the points
`x` with `f(π(x)) = x`. -/
theorem exists_plaque_invariant [Fintype ι] [FiniteDimensional ℝ S] [FiniteDimensional ℝ E]
    {V : ι → E → E} {U : Set E} (hU : IsOpen U) (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) {f : S → E}
    {s₀ : S} (hfU : f s₀ ∈ U) (hf : ContDiffAt ℝ 2 f s₀) (hinj : Function.Injective (fderiv ℝ f s₀))
    (ht : ∀ᶠ s in 𝓝 s₀, ∀ i, V i (f s) ∈ range (fderiv ℝ f s)) :
    ∃ π : E → S, ContDiffAt ℝ 2 π (f s₀) ∧ (∀ᶠ s in 𝓝 s₀, π (f s) = s) ∧
      ∃ N ∈ 𝓝 (f s₀), ∃ η > 0, ∀ (σ : ℝ → E) (a b t₀ : ℝ), a ≤ b →
        AbsolutelyContinuousOnInterval σ a b → MapsTo σ (Icc a b) U → t₀ ∈ Icc a b → σ t₀ ∈ N →
        f (π (σ t₀)) = σ t₀ → ∫⁻ t in Icc a b, controlNorm V (σ t) (deriv σ t) < η →
        ∀ t ∈ Icc a b, f (π (σ t)) = σ t := by
  borelize E
  obtain ⟨π, hπ, hπf⟩ := exists_leftInverse_of_injective hf hinj
  refine ⟨π, hπ, hπf, ?_⟩
  have hπ0 : π (f s₀) = s₀ := hπf.self_of_nhds
  set q := f s₀
  -- The function `e` measures the distance from the image of `f`.
  let e : E → E := fun x => x - f (π x)
  have he : ContDiffAt ℝ 2 e q :=
    contDiffAt_id.sub (ContDiffAt.comp q (by rwa [hπ0]) hπ)
  have hef : ∀ᶠ s in 𝓝 s₀, e (f s) = 0 := hπf.mono fun s hs => by simp only [e, hs, sub_self]
  let G : ι → E → E := fun i x => fderiv ℝ e x (V i x)
  have hG (i : ι) : ContDiffAt ℝ 1 (G i) q :=
    (he.fderiv_right (by norm_num)).clm_apply ((hV i).contDiffAt (hU.mem_nhds hfU))
  have hfc : Tendsto f (𝓝 s₀) (𝓝 q) := hf.continuousAt
  have hed : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ e x :=
    (he.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero
  have hGf (i : ι) : ∀ᶠ s in 𝓝 s₀, G i (f s) = 0 := by
    filter_upwards [ht, hef.eventually_nhds, hf.eventually (by simp), hfc.eventually hed]
      with s h1 h2 h3 h4
    obtain ⟨u, hu⟩ := h1 i
    have h5 : HasFDerivAt (fun s => e (f s)) ((fderiv ℝ e (f s)).comp (fderiv ℝ f s)) s :=
      h4.hasFDerivAt.comp s (h3.differentiableAt two_ne_zero).hasFDerivAt
    have h6 : HasFDerivAt (fun s => e (f s)) (0 : S →L[ℝ] E) s :=
      (hasFDerivAt_const 0 s).congr_of_eventuallyEq h2
    simp only [G, ← hu]
    exact DFunLike.congr_fun (h5.unique h6) u
  -- The Lipschitz constants.
  obtain ⟨K₀, B₀, hB₀, hK₀⟩ := (he.of_le one_le_two).exists_lipschitzOnWith
  choose K B hB hK using fun i => (hG i).exists_lipschitzOnWith
  have hpf : Tendsto (fun x => f (π x)) (𝓝 q) (𝓝 q) := by
    have h1 : ContinuousAt (fun x => f (π x)) q :=
      ContinuousAt.comp (by rw [hπ0]; exact hf.continuousAt) hπ.continuousAt
    simpa [ContinuousAt, hπ0] using h1
  have hπt : Tendsto π (𝓝 q) (𝓝 s₀) := by simpa [ContinuousAt, hπ0] using hπ.continuousAt
  have hGe : ∀ᶠ x in 𝓝 q, ∀ i, ‖G i x‖ ≤ K i * ‖e x‖ := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [hB i, hpf.eventually (hB i), hπt.eventually (hGf i)] with x h1 h2 h3
    have h4 := (hK i).dist_le_mul x h1 _ h2
    rwa [h3, dist_zero_right, dist_eq_norm] at h4
  -- The bound for the fields.
  have hVb : ∀ᶠ x in 𝓝 q, ∑ i, ‖V i x‖ₑ < ∑ i, ‖V i q‖ₑ + 1 := by
    have hc : ContinuousAt (fun x => ∑ i, ‖V i x‖ₑ) q :=
      tendsto_finsetSum _ fun i _ => ((hV i).continuousOn.continuousAt (hU.mem_nhds hfU)).eNorm
    exact hc.eventually_lt_const (ENNReal.lt_add_right (by simp) one_ne_zero)
  set C : ℝ≥0∞ := ∑ i, ‖V i q‖ₑ + 1
  have hC0 : C ≠ 0 := by simp [C]
  have hC : C ≠ ∞ := by simp [C]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hB₀ (hU.mem_nhds hfU)) (inter_mem hed (inter_mem hGe hVb)))
  set L : ℝ≥0∞ := ∑ i, (K i : ℝ≥0∞) + 1
  have hL0 : L ≠ 0 := by simp [L]
  have hL : L ≠ ∞ := by simp [L]
  have hr2 : 0 < r / 2 := half_pos hr
  refine ⟨Metric.closedBall q (r / 2), Metric.closedBall_mem_nhds q hr2,
    min (ENNReal.ofReal (r / 2) / C) (2⁻¹ / L),
    lt_min (ENNReal.div_pos (ENNReal.ofReal_pos.2 hr2).ne' hC)
      (ENNReal.div_pos (by simp) hL), fun σ a b t₀ hab hσ hσU ht₀ hN h0 hint => ?_⟩
  -- The control norm along the curve is finite at almost all times.
  have hcont : ContinuousOn σ (Icc a b) := by simpa [uIcc_of_le hab] using hσ.continuousOn
  have hmeas := aemeasurable_controlNorm (fun i => (hV i).continuousOn)
    measurableSet_Icc hcont hσU (measurable_deriv σ)
  have hfin : ∀ᵐ t, t ∈ Icc a b → controlNorm V (σ t) (deriv σ t) ≠ ∞ := by
    have h1 := ae_lt_top' hmeas (hint.trans_le le_top).ne
    exact ((ae_restrict_iff' measurableSet_Icc).1 h1).mono fun t h2 h3 => (h2 h3).ne
  have hball' (t : ℝ) (h : σ t ∈ Metric.closedBall (σ t₀) (r / 2)) :
      σ t ∈ Metric.closedBall q r := by
    rw [Metric.mem_closedBall] at h hN ⊢
    linarith [dist_triangle (σ t) (σ t₀) q]
  have hin : ∀ t ∈ Icc a b, σ t ∈ Metric.closedBall q r := by
    refine fun t ht => hball' t (mem_closedBall_of_deriv_le
      (g := fun t => C * controlNorm V (σ t) (deriv σ t)) hab hσ ht₀
      (.of_forall fun t _ ht => ?_) ?_ t ht)
    · exact enorm_le_mul_controlNorm_of_le hC0 (hball (hball' t ht)).2.2.2.le _
    · rw [lintegral_const_mul' _ _ hC, mul_comm]
      exact (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl hC)).1 (hint.trans_le (min_le_left _ _))
  -- The function `e ∘ σ` satisfies a linear differential inequality.
  have hw : AbsolutelyContinuousOnInterval (e ∘ σ) a b :=
    hK₀.comp_absolutelyContinuousOnInterval
      (fun t ht => (hball (hin t (by rwa [uIcc_of_le hab] at ht))).1.1) hσ
  have h1 := enorm_le_two_mul_lintegral (g := fun t => L * controlNorm V (σ t) (deriv σ t))
    (h := fun _ => 0) hab hw ht₀ (by simp only [e, Function.comp_apply, h0, sub_self])
    (hmeas.const_mul L) ?_ ?_
  · intro t ht
    have h2 := h1 t ht
    simp only [lintegral_zero, mul_zero, nonpos_iff_eq_zero, eNorm_eq_zero] at h2
    exact (sub_eq_zero.1 h2).symm
  · filter_upwards [hfin, ae_differentiableAt_of_absolutelyContinuous hσ] with t h2 h3 ht
    obtain ⟨-, h4, h5, -⟩ := hball (hin t ht)
    obtain ⟨u, hu, hu'⟩ := exists_enorm_eq_controlNorm (h2 ht)
    have h6 : deriv (e ∘ σ) t = controlMap (fun i (_ : E) => G i (σ t)) 0 u := by
      rw [(h4.hasFDerivAt.comp_hasDerivAt t
        (h3 (by rwa [uIcc_of_le hab])).hasDerivAt).deriv, ← hu, controlMap_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    rw [h6, ← hu', add_zero]
    refine (enorm_controlMap_apply_le _ _ _).trans ?_
    calc (∑ i, ‖G i (σ t)‖ₑ) * ‖u‖ₑ ≤ (∑ i, (K i : ℝ≥0∞) * ‖e (σ t)‖ₑ) * ‖u‖ₑ := by
          gcongr with i
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (h5 i)
      _ ≤ (L * ‖e (σ t)‖ₑ) * ‖u‖ₑ := by
          rw [← Finset.sum_mul]
          gcongr
          exact le_self_add
      _ = L * ‖u‖ₑ * ‖(e ∘ σ) t‖ₑ := by
          rw [Function.comp_apply]
          ring
  · rw [lintegral_const_mul' _ _ hL]
    calc L * _ ≤ L * (2⁻¹ / L) := by
          gcongr
          exact hint.le.trans (min_le_right _ _)
      _ = 2⁻¹ := ENNReal.mul_div_cancel hL0 hL

/-! ### Transports back to the initial point -/

section Transport

variable {D : E → E → ℝ≥0∞} {δ ε : ℝ≥0∞} {U : Set E} {p : E}

/-- A transport is a transport of each point near the given point. -/
theorem IsTransport.eventually {Φ : E → E} {x y : E} (h : IsTransport D δ Φ x y)
    [CompleteSpace E] : ∀ᶠ z in 𝓝 x, IsTransport D δ Φ z (Φ z) := by
  have h1 : ∀ᶠ z in 𝓝 x, (fderiv ℝ Φ z).IsInvertible :=
    (h.contDiffAt.continuousAt_fderiv two_ne_zero).eventually h.isInvertible.eventually_nhds
  filter_upwards [h.contDiffAt.eventually (by simp), h1, h.close.eventually_nhds]
    with z h2 h3 h4 using ⟨h2, rfl, h3, h4⟩

/-- The local inverse of a transport is a transport. -/
theorem IsTransport.exists_symm [CompleteSpace E] (hcomm : ∀ x y, D x y = D y x) {Φ : E → E}
    {x y : E} (h : IsTransport D δ Φ x y) : ∃ Ψ : E → E, IsTransport D δ Ψ y x := by
  obtain ⟨A, hA⟩ := h.isInvertible
  have hd : HasFDerivAt Φ (A : E →L[ℝ] E) x :=
    hA ▸ (h.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt
  have hs := h.contDiffAt.hasStrictFDerivAt hd two_ne_zero
  obtain ⟨h1, rfl, -, h4⟩ := h
  refine ⟨h1.localInverse hd two_ne_zero, h1.to_localInverse hd two_ne_zero,
    h1.localInverse_apply_image hd two_ne_zero, ?_, ?_⟩
  · have h5 : fderiv ℝ (h1.localInverse hd two_ne_zero) (Φ x) = (A.symm : E →L[ℝ] E) :=
      hs.to_localInverse.hasFDerivAt.fderiv
    rw [h5]
    exact ContinuousLinearMap.isInvertible_equiv
  · filter_upwards [hs.eventually_right_inverse, hs.localInverse_tendsto.eventually h4]
      with w h5 h6
    rw [h5, hcomm] at h6
    exact h6

/-- An immersion that is reached from `p` can be moved so that it passes through `p`. -/
theorem IsReachedBy.exists_apply_eq [CompleteSpace E] (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hcomm : ∀ x y, D x y = D y x) (hU : IsOpen U) (hp : p ∈ U) {f : S → E} {s₀ : S}
    (h : IsReachedBy D U p δ f s₀) :
    ∃ g : S → E, g s₀ = p ∧ IsReachedBy D U p (δ + δ) g s₀ := by
  obtain ⟨Φ, hΦ⟩ := h.close.self_of_nhds.2
  obtain ⟨Ψ, hΨ⟩ := hΦ.exists_symm hcomm
  have hg : ContDiffAt ℝ 2 (Ψ ∘ f) s₀ := hΨ.contDiffAt.comp s₀ h.contDiffAt
  refine ⟨Ψ ∘ f, hΨ.map_eq, hg, ?_, ?_⟩
  · rw [fderiv_comp s₀ (hΨ.contDiffAt.differentiableAt two_ne_zero)
      (h.contDiffAt.differentiableAt two_ne_zero)]
    exact hΨ.isInvertible.injective.comp h.injective
  · have h1 : ∀ᶠ s in 𝓝 s₀, (Ψ ∘ f) s ∈ U :=
      hg.continuousAt.eventually (hU.mem_nhds (by rwa [Function.comp_apply, hΨ.map_eq]))
    filter_upwards [h1, h.close, h.contDiffAt.continuousAt.eventually hΨ.eventually]
      with s h2 ⟨_, Φ', h3⟩ h4
    exact ⟨h2, _, h3.trans htri h4⟩

/-- **Immersions of the greatest dimension.** There are a number `r` and a number `δ₀ > 0` such that
for each `δ > 0` there is an immersion of an `r`-dimensional space through `p` whose values are
`δ`-close to `p`, and such that the fields are tangent to each such immersion if `δ < δ₀`. -/
theorem exists_finrank_isReachedBy [FiniteDimensional ℝ E] {V : ι → E → E}
    (htri : ∀ x y z, D x z ≤ D x y + D y z) (hcomm : ∀ x y, D x y = D y x)
    (hself : ∀ x, D x x = 0) (hU : IsOpen U) (hV : ∀ i, ContDiffOn ℝ 2 (V i) U)
    (hD : ∀ i, ∀ a ∈ U, IsSmallAlong D (V i) a) (hp : p ∈ U) :
    ∃ (r : ℕ) (δ₀ : ℝ≥0∞), 0 < δ₀ ∧ ∀ δ > 0, δ < δ₀ → ∃ (S : Type) (_ : NormedAddCommGroup S)
      (_ : NormedSpace ℝ S) (_ : FiniteDimensional ℝ S) (f : S → E) (s₀ : S),
      Module.finrank ℝ S = r ∧ f s₀ = p ∧ IsReachedBy D U p δ f s₀ ∧
        ∀ᶠ s in 𝓝 s₀, ∀ i, V i (f s) ∈ range (fderiv ℝ f s) := by
  classical
  have := FiniteDimensional.completeSpace ℝ E
  let Q : ℕ → ℝ≥0∞ → Prop := fun r δ => ∃ (S : Type) (_ : NormedAddCommGroup S)
      (_ : NormedSpace ℝ S) (_ : FiniteDimensional ℝ S) (f : S → E) (s₀ : S),
      Module.finrank ℝ S = r ∧ IsReachedBy D U p δ f s₀
  have hbound (r : ℕ) (h : ∀ δ > 0, Q r δ) : r ≤ Module.finrank ℝ E := by
    obtain ⟨S, _, _, _, f, s₀, hr, hf⟩ := h 1 one_pos
    rw [← hr]
    exact LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ f s₀ : S →ₗ[ℝ] E)) hf.injective
  have hzero : ∀ δ > 0, Q 0 δ := fun δ hδ =>
    ⟨PUnit, inferInstance, inferInstance, inferInstance, fun _ => p, PUnit.unit,
      Module.finrank_zero_of_subsingleton, contDiffAt_const, Function.injective_of_subsingleton _,
      .of_forall fun _ => ⟨hp, _, .refl hself hδ p⟩⟩
  set r := Nat.findGreatest (fun r => ∀ δ > 0, Q r δ) (Module.finrank ℝ E)
  have hr : ∀ δ > 0, Q r δ := Nat.findGreatest_spec (P := fun r => ∀ δ > 0, Q r δ)
    (Nat.zero_le _) hzero
  have hr' : ¬∀ δ > 0, Q (r + 1) δ := fun h =>
    (Nat.le_findGreatest (hbound _ h) h).not_gt (Nat.lt_succ_self r)
  push Not at hr'
  obtain ⟨δ₀, hδ₀, hno⟩ := hr'
  refine ⟨r, δ₀, hδ₀, fun δ hδ hδδ₀ => ?_⟩
  obtain ⟨S, _, _, _, f, s₀, hS, hf⟩ := hr (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨g, hg, hg'⟩ := hf.exists_apply_eq htri hcomm hU hp
  rw [ENNReal.add_halves] at hg'
  refine ⟨S, inferInstance, inferInstance, inferInstance, g, s₀, hS, hg, hg', ?_⟩
  by_contra ht
  obtain ⟨g', s₁, hg''⟩ := hg'.exists_succ htri hU hV hD ht (tsub_pos_of_lt hδδ₀)
  rw [add_tsub_cancel_of_le hδδ₀.le] at hg''
  exact hno ⟨S × ℝ, inferInstance, inferInstance, inferInstance, g', s₁, by simp [hS], hg''⟩

end Transport

/-- **The plaque through a point.** Let the fields `V i` be of class `C²` on the open set `U`. For
each point `q` of `U` there is a set `P` that contains `q` and has two properties. An absolutely
continuous curve with a small integral of the control norm that meets `P` near `q` stays in `P`. The
control distance from `q` to `x` tends to `0` as `x` tends to `q` in `P`. -/
theorem exists_plaque [Fintype ι] [FiniteDimensional ℝ E] {V : ι → E → E} {U : Set E}
    (hU : IsOpen U) (hV : ∀ i, ContDiffOn ℝ 2 (V i) U) (q : U) :
    ∃ P : Set E, (q : E) ∈ P ∧
      (∃ N ∈ 𝓝 (q : E), ∃ η > 0, ∀ (σ : ℝ → E) (a b t₀ : ℝ), a ≤ b →
        AbsolutelyContinuousOnInterval σ a b → MapsTo σ (Icc a b) U → t₀ ∈ Icc a b → σ t₀ ∈ N →
        σ t₀ ∈ P → ∫⁻ t in Icc a b, controlNorm V (σ t) (deriv σ t) < η →
        ∀ t ∈ Icc a b, σ t ∈ P) ∧
      ∀ ε > 0, ∀ᶠ x in 𝓝[P] (q : E), ∀ hx : x ∈ U, controlDistance V U q ⟨x, hx⟩ < ε := by
  have := FiniteDimensional.completeSpace ℝ E
  have hcomm : ∀ x y, extendDistance (controlDistance V U) x y =
      extendDistance (controlDistance V U) y x := extendDistance_comm (pathEDist_comm _)
  have hD : ∀ i, ∀ a ∈ U, IsSmallAlong (extendDistance (controlDistance V U)) (V i) a :=
    fun i a ha => isSmallAlong_extendDistance hU ha fun ε hε =>
      exists_pathEDist_finslerOn_lt hU (hV i).continuousOn ha
        ⟨1, ENNReal.one_ne_top, .of_forall fun x => controlNorm_self_le V x i⟩ hε
  obtain ⟨r, δ₀, hδ₀, key⟩ := exists_finrank_isReachedBy
    (extendDistance_triangle (pathEDist_triangle _) (pathEDist_self _)) hcomm
    (extendDistance_self (pathEDist_self _)) hU hV hD q.2
  obtain ⟨δ, hδ, hδδ₀⟩ := exists_between hδ₀
  obtain ⟨S, _, _, _, f, s₀, hS, hfq, hf, ht⟩ := key δ hδ hδδ₀
  obtain ⟨π, hπ, hπf, N, hN, η, hη, hinv⟩ := exists_plaque_invariant hU
    (fun i => (hV i).of_le one_le_two) (by rw [hfq]; exact q.2) hf.contDiffAt hf.injective ht
  rw [hfq] at hπ hN
  have hπq : π q = s₀ := hfq ▸ hπf.self_of_nhds
  have hqP : f (π q) = q := by rw [hπq, hfq]
  refine ⟨{x | f (π x) = x}, hqP, ⟨N, hN, η, hη, hinv⟩, fun ε hε => ?_⟩
  -- A second immersion, with values closer to `q`.
  obtain ⟨δ', hδ', hδ''⟩ := exists_between (lt_min hδ₀ (lt_min hε hη))
  obtain ⟨S', _, _, _, g, s₁, hS', hgq, hg, -⟩ := key δ' hδ' (hδ''.trans_le (min_le_left _ _))
  have hgD : ∀ᶠ s in 𝓝 s₁, ∃ hs : g s ∈ U, controlDistance V U q ⟨g s, hs⟩ < min ε η := by
    filter_upwards [hg.close] with s ⟨hs, Φ, hΦ⟩
    have h1 := hΦ.close.self_of_nhds
    rw [hΦ.map_eq, extendDistance_of_mem q.2 hs] at h1
    exact ⟨hs, h1.trans (hδ''.trans_le (min_le_right _ _))⟩
  -- Its image near `q` lies in the plaque, because of the paths that join `q` to its points.
  have hgP : ∀ᶠ s in 𝓝 s₁, f (π (g s)) = g s := by
    filter_upwards [hgD] with s ⟨hs, h1⟩
    obtain ⟨σ, a, b, hσ, hσU, ha, hb, hlen⟩ :=
      pathEDist_finslerOn_lt_iff.1 (h1.trans_le (min_le_right _ _))
    have h2 := hinv σ a b a hσ.le (absolutelyContinuousOnInterval_of_isPiecewiseC1 hσ) hσU
      (left_mem_Icc.2 hσ.le) (by rw [ha]; exact mem_of_mem_nhds hN) (by rw [ha]; exact hqP)
      (by rwa [setLIntegral_congr Ioc_ae_eq_Icc.symm]) b (right_mem_Icc.2 hσ.le)
    rwa [hb] at h2
  -- So `π ∘ g` is a local homeomorphism.
  have hh : ContDiffAt ℝ 2 (π ∘ g) s₁ := ContDiffAt.comp s₁ (by rwa [hgq]) hg.contDiffAt
  have hh1 : (π ∘ g) s₁ = s₀ := by rw [Function.comp_apply, hgq, hπq]
  have hinj : Function.Injective (fderiv ℝ (π ∘ g) s₁) := by
    have h1 : HasFDerivAt (fun s => f ((π ∘ g) s))
        ((fderiv ℝ f s₀).comp (fderiv ℝ (π ∘ g) s₁)) s₁ := by
      refine HasFDerivAt.comp s₁ ?_ (hh.differentiableAt two_ne_zero).hasFDerivAt
      rw [hh1]
      exact (hf.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt
    have h2 : fderiv ℝ g s₁ = (fderiv ℝ f s₀).comp (fderiv ℝ (π ∘ g) s₁) :=
      (h1.congr_of_eventuallyEq (hgP.mono fun s hs => hs.symm)).fderiv
    have h3 := hg.injective
    rw [h2] at h3
    exact Function.Injective.of_comp h3
  have hsurj : Function.Surjective (fderiv ℝ (π ∘ g) s₁) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (π ∘ g) s₁ : S' →ₗ[ℝ] S)) (hS'.trans hS.symm)).1 hinj
  have := FiniteDimensional.completeSpace ℝ S
  have := FiniteDimensional.completeSpace ℝ S'
  have hmap : map (π ∘ g) (𝓝 s₁) = 𝓝 s₀ := by
    rw [← hh1]
    exact (hh.hasStrictFDerivAt (hh.differentiableAt two_ne_zero).hasFDerivAt
      two_ne_zero).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ hs : f s ∈ U, controlDistance V U q ⟨f s, hs⟩ < ε := by
    rw [← hmap, eventually_map]
    filter_upwards [hgD, hgP] with s ⟨hs, h1⟩ h2 hs'
    simp only [Function.comp_apply, h2] at hs' ⊢
    exact h1.trans_le (min_le_left _ _)
  have hπt : Tendsto π (𝓝[{x | f (π x) = x}] (q : E)) (𝓝 s₀) :=
    (hπq ▸ hπ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  filter_upwards [hπt.eventually hev, self_mem_nhdsWithin] with x h1 h2 hx
  have h2 : f (π x) = x := h2
  simp only [h2] at h1
  exact h1 hx

end TopComb.CarnotCaratheodory
