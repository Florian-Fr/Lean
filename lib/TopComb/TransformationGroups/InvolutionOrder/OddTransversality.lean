module

public import TauCeti.Analysis.Calculus.Sard.LowDimension
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum
public import TopComb.TransformationGroups.InvolutionOrder.FillingFixedSet

/-!
# Odd functions that are regular at their zeros

Let `J` be a smooth involution of a Euclidean space `E` and `f₀` a smooth real function with
`f₀ ∘ J = -f₀`. For a linear form `a` and a function `χ ≥ 0` with `χ ∘ J = χ` consider

`f_a(x) = f₀(x) + χ(x) a(x - J x)`,

which is also odd. If the fixed set `F` of `J` has dimension less than `dim E / 2`, and `f₀` is
regular at its zeros outside of `{χ > 0}`, then `f_a` is regular at all zeros for almost all `a`
(`TopComb.exists_odd_regular`).

* At points with `J x ≠ x`, `χ(x) > 0`, this is a parametric form of Sard's theorem: `f_a(x) = 0`
  if and only if `a` is the value at `(x, a)` of a certain smooth map to the dual space.
* At `x ∈ F` the derivative is `df₀ + χ(x) a ∘ (1 - dJ_x)`. The linear forms `a` for which it is
  zero at some `x` form the image of a smooth map of rank at most `2 dim F < dim E`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module MeasureTheory

open scoped ContDiff

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E} {f₀ χ : E → ℝ}

/-- The function `f₀ + χ · a(x - J x)`. -/
def oddPerturbation (J : E → E) (f₀ χ : E → ℝ) (a : E →L[ℝ] ℝ) (x : E) : ℝ :=
  f₀ x + χ x * a (x - J x)

omit [FiniteDimensional ℝ E] in
theorem contDiff_oddPerturbation (hJ : ContDiff ℝ ∞ J) (hf : ContDiff ℝ ∞ f₀) (hχ : ContDiff ℝ ∞ χ)
    (a : E →L[ℝ] ℝ) : ContDiff ℝ ∞ (oddPerturbation J f₀ χ a) :=
  hf.add (hχ.mul (a.contDiff.comp (contDiff_id.sub hJ)))

omit [FiniteDimensional ℝ E] in
theorem oddPerturbation_apply_neg (hi : Function.Involutive J) (hf : ∀ x, f₀ (J x) = -f₀ x)
    (hχ : ∀ x, χ (J x) = χ x) (a : E →L[ℝ] ℝ) (x : E) :
    oddPerturbation J f₀ χ a (J x) = -oddPerturbation J f₀ χ a x := by
  rw [oddPerturbation, oddPerturbation, hf, hχ, hi, ← neg_sub x (J x), map_neg]
  ring

omit [FiniteDimensional ℝ E] in
/-- The derivative of `f_a`. -/
theorem fderiv_oddPerturbation (hJ : ContDiff ℝ ∞ J) (hf : ContDiff ℝ ∞ f₀) (hχ : ContDiff ℝ ∞ χ)
    (a : E →L[ℝ] ℝ) (x v : E) : fderiv ℝ (oddPerturbation J f₀ χ a) x v =
      fderiv ℝ f₀ x v + (χ x * a (v - fderiv ℝ J x v) + a (x - J x) * fderiv ℝ χ x v) := by
  have h1 := (hf.differentiable (by simp) x).hasFDerivAt
  have h2 := (hχ.differentiable (by simp) x).hasFDerivAt
  have h3 := a.hasFDerivAt.comp x ((hasFDerivAt_id x).sub
    (hJ.differentiable (by simp) x).hasFDerivAt)
  have h4 : HasFDerivAt (oddPerturbation J f₀ χ a) _ x := h1.add (h2.mul h3)
  rw [h4.fderiv]
  simp [smul_eq_mul]

theorem finrank_continuousDual : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
    Subspace.dual_finrank_eq

/-- **Regular zeros outside of the fixed set**, for almost all `a`. -/
theorem exists_null_set_off_fixed [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (ν : Measure (E →L[ℝ] ℝ)) [ν.IsAddHaarMeasure] (hJ : ContDiff ℝ ∞ J) (hf : ContDiff ℝ ∞ f₀)
    (hχ : ContDiff ℝ ∞ χ) : ν {a | ∃ x, J x ≠ x ∧ χ x ≠ 0 ∧ oddPerturbation J f₀ χ a x = 0 ∧
      fderiv ℝ (oddPerturbation J f₀ χ a) x = 0} = 0 := by
  let y : E → E := fun x => x - J x
  have hy : ContDiff ℝ ∞ y := contDiff_id.sub hJ
  let Ψ : E × (E →L[ℝ] ℝ) → (E →L[ℝ] ℝ) := fun p =>
    p.2 - ((f₀ p.1 + χ p.1 * p.2 (y p.1)) / (χ p.1 * ‖y p.1‖ ^ 2)) • innerSL ℝ (y p.1)
  let U : Set (E × (E →L[ℝ] ℝ)) := {p | J p.1 ≠ p.1 ∧ χ p.1 ≠ 0}
  have hU : IsOpen U := ((isOpen_ne_fun hJ.continuous continuous_id).inter
    (isOpen_ne_fun hχ.continuous continuous_const)).preimage continuous_fst
  have hy0 : ∀ p ∈ U, y p.1 ≠ 0 := fun p hp h => hp.1 (sub_eq_zero.1 h).symm
  have hden : ∀ p ∈ U, χ p.1 * ‖y p.1‖ ^ 2 ≠ 0 := fun p hp =>
    mul_ne_zero hp.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 (hy0 p hp)))
  have hΨ : ∀ p ∈ U, ContDiffAt ℝ ∞ Ψ p := fun p hp => by
    have h1 : ContDiff ℝ ∞ fun p : E × (E →L[ℝ] ℝ) => p.2 (y p.1) :=
      contDiff_snd.clm_apply (hy.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun p : E × (E →L[ℝ] ℝ) => f₀ p.1 + χ p.1 * p.2 (y p.1) :=
      (hf.comp contDiff_fst).add ((hχ.comp contDiff_fst).mul h1)
    have h3 : ContDiff ℝ ∞ fun p : E × (E →L[ℝ] ℝ) => χ p.1 * ‖y p.1‖ ^ 2 :=
      (hχ.comp contDiff_fst).mul ((contDiff_norm_sq ℝ).comp (hy.comp contDiff_fst))
    have h4 : ContDiff ℝ ∞ fun p : E × (E →L[ℝ] ℝ) => innerSL ℝ (y p.1) :=
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.comp (hy.comp contDiff_fst)
    exact contDiffAt_snd.sub ((h2.contDiffAt.div h3.contDiffAt (hden p hp)).smul h4.contDiffAt)
  -- the values of `Ψ` are the forms `a` with `f_a(x) = 0`
  have hzero : ∀ p ∈ U, f₀ p.1 + χ p.1 * Ψ p (y p.1) = 0 := fun p hp => by
    have h1 : (innerSL ℝ (y p.1)) (y p.1) = ‖y p.1‖ ^ 2 := real_inner_self_eq_norm_sq _
    have h2 : Ψ p (y p.1) = p.2 (y p.1) -
        ((f₀ p.1 + χ p.1 * p.2 (y p.1)) / (χ p.1 * ‖y p.1‖ ^ 2)) * ‖y p.1‖ ^ 2 :=
      congrArg (fun r => p.2 (y p.1) -
        ((f₀ p.1 + χ p.1 * p.2 (y p.1)) / (χ p.1 * ‖y p.1‖ ^ 2)) * r) h1
    have h3 := hden p hp
    rw [h2, div_mul_eq_mul_div, mul_sub, mul_div_assoc', ← mul_assoc,
      mul_comm (χ p.1) (_ + _), mul_assoc, mul_div_assoc, div_self h3]
    ring
  refine measure_mono_null ?_ (TauCeti.addHaar_image_criticalPoints_eq_zero (U := U) ν hΨ
    (n := ∞) (WithTop.coe_le_coe.2 (le_top (a := ((finrank ℝ (E × (E →L[ℝ] ℝ)) -
      finrank ℝ (E →L[ℝ] ℝ) + 1 : ℕ) : ℕ∞)))))
  rintro a ⟨x, hx, hx', h0, h1⟩
  have hp : (x, a) ∈ U := ⟨hx, hx'⟩
  have hval : Ψ (x, a) = a := by
    change a - ((f₀ x + χ x * a (y x)) / _) • _ = a
    rw [show f₀ x + χ x * a (y x) = 0 from h0, zero_div, zero_smul, sub_zero]
  refine ⟨(x, a), ⟨hp, fun hs => ?_⟩, hval⟩
  -- the derivative of `f₀ + χ Ψ(y)`, which is zero
  have hΨ' := ((hΨ _ hp).differentiableAt (by simp)).hasFDerivAt
  have hd1 := ((hf.differentiable (by simp) x).hasFDerivAt.comp (x, a)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)))
  have hd2 := ((hχ.differentiable (by simp) x).hasFDerivAt.comp (x, a)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)))
  have hd3 := ((hy.differentiable (by simp) x).hasFDerivAt.comp (x, a)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)))
  have hd := hd1.add (hd2.mul (hΨ'.clm_apply hd3))
  have hd0 := hd.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
    (Filter.eventually_of_mem (hU.mem_nhds hp) fun p hp => (hzero p hp).symm) |>.unique
      (hasFDerivAt_const 0 _)
  have hyx : fderiv ℝ y x = ContinuousLinearMap.id ℝ E - fderiv ℝ J x :=
    ((hasFDerivAt_id x).sub (hJ.differentiable (by simp) x).hasFDerivAt).fderiv
  obtain ⟨w, hw⟩ := hs (innerSL ℝ (y x))
  have h2 := DFunLike.congr_fun hd0 w
  have h3 := DFunLike.congr_fun h1 w.1
  rw [fderiv_oddPerturbation hJ hf hχ] at h3
  have h4 : fderiv ℝ f₀ x w.1 + (χ x * (Ψ (x, a) (fderiv ℝ y x w.1) + fderiv ℝ Ψ (x, a) w (y x)) +
      Ψ (x, a) (y x) * fderiv ℝ χ x w.1) = 0 := h2
  rw [hval, hw, hyx] at h4
  have h5 : fderiv ℝ f₀ x w.1 + (χ x * (a (w.1 - fderiv ℝ J x w.1) + innerSL ℝ (y x) (y x)) +
      a (x - J x) * fderiv ℝ χ x w.1) = 0 := h4
  have h6 : χ x * innerSL ℝ (y x) (y x) = 0 := by
    have h3' : fderiv ℝ f₀ x w.1 + (χ x * a (w.1 - fderiv ℝ J x w.1) +
      a (x - J x) * fderiv ℝ χ x w.1) = 0 := h3
    linarith
  exact (mul_ne_zero hx' (inner_self_ne_zero.2 (hy0 _ hp))) h6

/-- The image of a map with a source of smaller dimension is a null set. -/
theorem measure_image_param_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (ν : Measure (E →L[ℝ] ℝ)) [ν.IsAddHaarMeasure] (hf : ContDiff ℝ ∞ f₀) (hχ : ContDiff ℝ ∞ χ)
    (i : W →L[ℝ] E) (π : E →L[ℝ] W) {s : E → E} {O : Set E}
    (hO : ∀ w ∈ O, ContDiffAt ℝ 2 s w ∧ (fderiv ℝ s w).IsInvertible ∧ χ (s w) ≠ 0)
    (hdim : 2 * finrank ℝ W < finrank ℝ E) :
    ν ((fun q : W × (W →L[ℝ] ℝ) => (q.2.comp π).comp (fderiv ℝ s (i q.1)).inverse -
      (2 * χ (s (i q.1)))⁻¹ • fderiv ℝ f₀ (s (i q.1))) '' {q | i q.1 ∈ O}) = 0 := by
  have hE := FiniteDimensional.completeSpace ℝ E
  refine DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank ν (fun q hq => ?_) ?_
  · obtain ⟨k1, k2, k3⟩ := hO _ hq
    have hq1 : DifferentiableAt ℝ (fun q : W × (W →L[ℝ] ℝ) => i q.1) q :=
      i.differentiableAt.comp q differentiableAt_fst
    have l1 : DifferentiableAt ℝ (fun q : W × (W →L[ℝ] ℝ) => s (i q.1)) q :=
      (k1.differentiableAt (by simp)).comp q hq1
    have l2 : DifferentiableAt ℝ (fun q : W × (W →L[ℝ] ℝ) =>
        (fderiv ℝ s (i q.1)).inverse) q :=
      DifferentiableAt.comp (g := ContinuousLinearMap.inverse)
        (f := fun q : W × (W →L[ℝ] ℝ) => fderiv ℝ s (i q.1)) q
        ((k2.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp))
        (DifferentiableAt.comp (g := fderiv ℝ s) q
          ((k1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) hq1)
    have l3 : DifferentiableAt ℝ (fun q : W × (W →L[ℝ] ℝ) => fderiv ℝ f₀ (s (i q.1))) q :=
      ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) _).comp q l1
    have l4 : DifferentiableAt ℝ (fun q : W × (W →L[ℝ] ℝ) => (2 * χ (s (i q.1)))⁻¹) q :=
      (((hχ.differentiable (by simp) _).comp q l1).const_mul 2).inv
        (mul_ne_zero two_ne_zero k3)
    exact (((differentiableAt_snd.clm_comp (differentiableAt_const π)).clm_comp l2).sub
      (l4.smul l3)).differentiableWithinAt
  · have k1 : finrank ℝ (W →L[ℝ] ℝ) = finrank ℝ W :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).finrank_eq.symm.trans
        Subspace.dual_finrank_eq
    rwa [Module.finrank_prod, k1, finrank_continuousDual, ← two_mul]

/-- **Regular points of the fixed set**, for almost all `a`, if its dimension at all points is
less than `dim E / 2`. -/
theorem exists_null_set_fixed [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (ν : Measure (E →L[ℝ] ℝ)) [ν.IsAddHaarMeasure] (hJ : ContDiff ℝ ∞ J)
    (hi : Function.Involutive J) (hf : ContDiff ℝ ∞ f₀) (hχ : ContDiff ℝ ∞ χ)
    (hdim : ∀ x, J x = x → 2 * finrank ℝ (fixedSpace J x) < finrank ℝ E) :
    ν {a | ∃ x, J x = x ∧ χ x ≠ 0 ∧ fderiv ℝ (oddPerturbation J f₀ χ a) x = 0} = 0 := by
  have hE := FiniteDimensional.completeSpace ℝ E
  let B : E → Set (E →L[ℝ] ℝ) := fun x =>
    {a | J x = x ∧ χ x ≠ 0 ∧ fderiv ℝ (oddPerturbation J f₀ χ a) x = 0}
  -- it is enough to consider the points near one point
  suffices h : ∀ x₀ ∈ {x | J x = x ∧ χ x ≠ 0}, ∃ U ∈ 𝓝 x₀, ν (⋃ x ∈ U, B x) = 0 by
    choose! U hU h0 using h
    obtain ⟨t, htF, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := {x | J x = x ∧ χ x ≠ 0}) (f := U) fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx)
    refine measure_mono_null ?_ ((measure_biUnion_null_iff htc).2 fun x hx => h0 x (htF hx))
    rintro a ⟨x, hx, hx', h1⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht ⟨hx, hx'⟩)
    exact mem_iUnion₂.2 ⟨y, hy, mem_iUnion₂.2 ⟨x, hxy, hx, hx', h1⟩⟩
  rintro x₀ ⟨hx₀, hχ₀⟩
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_linearizing_inverse hJ hi hx₀
  have ht : (0 : E) ∈ e.target := h2 ▸ e.map_source h1
  have hx0 : e.symm 0 = x₀ := by rw [← h2, e.left_inv h1]
  let L := fderiv ℝ J x₀
  have hL : ∀ u, L (L u) = u := fun u => by
    have hd := (hJ.differentiable (by simp) x₀).hasFDerivAt
    have hd' : HasFDerivAt J (fderiv ℝ J x₀) (J x₀) := by rwa [hx₀]
    have h6 := (hd'.comp x₀ hd).unique
      ((hasFDerivAt_id x₀).congr_of_eventuallyEq (.of_forall hi))
    exact DFunLike.congr_fun h6 u
  let W : Submodule ℝ E := fixedSpace J x₀
  let π : E →L[ℝ] W := ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E + L)).codRestrict W fun u => by
    change L ((1 / 2 : ℝ) • (u + L u)) = (1 / 2 : ℝ) • (u + L u)
    rw [map_smul, map_add, hL, add_comm]
  have hπ : ∀ u, (π u : E) = (1 / 2 : ℝ) • (u + L u) := fun _ => rfl
  let Θ : W × (W →L[ℝ] ℝ) → (E →L[ℝ] ℝ) := fun q =>
    (q.2.comp π).comp (fderiv ℝ e.symm q.1).inverse -
      (2 * χ (e.symm q.1))⁻¹ • fderiv ℝ f₀ (e.symm q.1)
  -- the good points of the chart
  have hgood : ∀ᶠ w in 𝓝 (0 : E), w ∈ e.target ∧ ContDiffAt ℝ 2 e.symm w ∧
      (fderiv ℝ e.symm w).IsInvertible ∧ χ (e.symm w) ≠ 0 := by
    refine (e.open_target.eventually_mem ht).and (((h3.of_le (m := 2) (by simp)).eventually
      (by simp)).and (.and ?_ ?_))
    · have hc : ContinuousAt (fderiv ℝ e.symm) 0 := h3.continuousAt_fderiv (by simp)
      refine hc.eventually ?_
      rw [h4.fderiv]
      exact ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ E)
    · refine (hχ.continuous.continuousAt.comp h3.continuousAt).eventually_ne ?_
      rwa [Function.comp_apply, hx0]
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 hgood
  refine ⟨e.source ∩ e ⁻¹' O, (e.continuousAt h1).preimage_mem_nhds
    (hOo.mem_nhds (by rwa [h2])) |> inter_mem (e.open_source.mem_nhds h1), measure_mono_null ?_
      (measure_image_param_eq_zero ν hf hχ W.subtypeL π (fun w hw => (hO w hw).2) (hdim x₀ hx₀))⟩
  intro a ha
  obtain ⟨x, ⟨hxe, hxO⟩, hx, hx', hder⟩ := mem_iUnion₂.1 ha
  let w := e x
  have hw : e.symm w = x := e.left_inv hxe
  have hwW : w ∈ W := by
    have := (h5 x hxe).2
    rw [hx] at this
    exact this.symm
  obtain ⟨k0, k1, ⟨M, hM⟩, -⟩ := hO w hxO
  -- the derivative of `J` at `x`
  have hJT : ∀ u, fderiv ℝ J x (M u) = M (L u) := fun u => by
    have hd1 : HasFDerivAt e.symm (M : E →L[ℝ] E) w := by
      rw [hM]; exact (k1.differentiableAt (by simp)).hasFDerivAt
    have hLw : L w = w := hwW
    have hd1' : HasFDerivAt e.symm (M : E →L[ℝ] E) (L w) := by rwa [hLw]
    have hd2 : HasFDerivAt J (fderiv ℝ J x) (e.symm w) := by
      rw [hw]; exact (hJ.differentiable (by simp) x).hasFDerivAt
    have hd3 := hd2.comp w hd1
    have hd4 := hd1'.comp w L.hasFDerivAt
    refine DFunLike.congr_fun (hd3.unique (hd4.congr_of_eventuallyEq ?_)) u
    filter_upwards [e.open_target.mem_nhds k0] with z hz
    have := h5 (e.symm z) (e.map_target hz)
    rw [e.right_inv hz] at this
    exact ((e.left_inv this.1).symm.trans (congrArg e.symm this.2))
  refine ⟨(⟨w, hwW⟩, (a.comp (M : E →L[ℝ] E)).comp W.subtypeL), hxO, ?_⟩
  ext v
  obtain ⟨u, rfl⟩ := M.surjective v
  have k4 : (fderiv ℝ e.symm w).inverse (M u) = u := by
    rw [← hM, ContinuousLinearMap.inverse_equiv]
    exact M.symm_apply_apply u
  have k5 := DFunLike.congr_fun hder (M u)
  rw [fderiv_oddPerturbation hJ hf hχ, hx, sub_self, map_zero, zero_mul, add_zero, hJT,
    map_sub] at k5
  have k6 : fderiv ℝ f₀ x (M u) + χ x * (a (M u) - a (M (L u))) = 0 := k5
  change a (M (π ((fderiv ℝ e.symm w).inverse (M u)) : E)) -
    (2 * χ (e.symm w))⁻¹ * fderiv ℝ f₀ (e.symm w) (M u) = a (M u)
  rw [k4, hw, hπ, map_smul, map_smul, map_add, map_add, smul_eq_mul]
  field_simp
  linarith

/-- **Odd functions that are regular at their zeros.** Let `J` be a smooth involution whose fixed
set has dimension less than `dim E / 2` at all points, `f₀` a smooth function with `f₀ ∘ J = -f₀`
and `χ ≥ 0` a smooth function with `χ ∘ J = χ`, such that `f₀` is regular at its zeros in `{χ = 0}`.
Then there is a smooth function `f` that is regular at all zeros, with `f ∘ J = -f` and `f = f₀`
on `{χ = 0}`. -/
theorem exists_odd_regular (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J)
    (hf : ContDiff ℝ ∞ f₀) (hfJ : ∀ x, f₀ (J x) = -f₀ x) (hχ : ContDiff ℝ ∞ χ)
    (hχJ : ∀ x, χ (J x) = χ x) (hχ0 : ∀ x, 0 ≤ χ x)
    (hdim : ∀ x, J x = x → 2 * finrank ℝ (fixedSpace J x) < finrank ℝ E)
    (hreg : ∀ x, χ x = 0 → f₀ x = 0 → fderiv ℝ f₀ x ≠ 0) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f (J x) = -f x) ∧ (∀ x, f x = 0 → fderiv ℝ f x ≠ 0) ∧
      ∀ x, χ x = 0 → f x = f₀ x := by
  borelize (E →L[ℝ] ℝ)
  let ν : Measure (E →L[ℝ] ℝ) := Measure.addHaar
  have h0 := measure_union_null (exists_null_set_off_fixed ν hJ hf hχ)
    (exists_null_set_fixed ν hJ hi hf hχ hdim)
  obtain ⟨a, ha⟩ := (measure_eq_zero_iff_ae_notMem.1 h0).exists
  refine ⟨oddPerturbation J f₀ χ a, contDiff_oddPerturbation hJ hf hχ a,
    oddPerturbation_apply_neg hi hfJ hχJ a, fun x hx hd => ?_, fun x hx => by
      simp [oddPerturbation, hx]⟩
  by_cases h1 : χ x = 0
  · have h2 : fderiv ℝ χ x = 0 := IsLocalMin.fderiv_eq_zero
      (.of_forall fun z => h1.trans_le (hχ0 z))
    refine hreg x h1 (by simpa [oddPerturbation, h1] using hx) (ContinuousLinearMap.ext fun v => ?_)
    have h3 := DFunLike.congr_fun hd v
    rw [fderiv_oddPerturbation hJ hf hχ, h1, h2] at h3
    simpa using h3
  · by_cases h2 : J x = x
    · exact ha (.inr ⟨x, h2, h1, hd⟩)
    · exact ha (.inl ⟨x, h2, h1, hx, hd⟩)

end TopComb
