module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.LogConcave
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Integral.SymmetricConvexComparison
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Comparison of intersections of slabs with products of log-concave functions

Let `u i` be finitely many vectors of a Euclidean space `E` and `K` the intersection of the slabs
`{x | |⟪u i, x⟫| ≤ 1}`. If `F i` are even log-concave functions on the real line with `F i ≤ 1` and
`∫ F i ≤ 2`, then `∫ ∏ F i ⟪u i, x⟫ dx ≤ vol K`.

The functions `F i` are replaced one after another by the indicator function `G` of `[-1, 1]`. For
symmetric intervals `s` one has `∫_s F i ≤ ∫_s G`. By the Prékopa–Leindler inequality the
integral of an even log-concave function over the hyperplanes orthogonal to `u i` is an even
log-concave function of the height, hence a mixture of indicator functions of symmetric intervals.

## Main results

* `TopComb.lintegral_mul_comp_inner_le`: one step of the replacement.
* `TopComb.lintegral_prod_comp_inner_le`: the comparison for products of functions of `⟪u i, x⟫`.
* `TopComb.lintegral_prod_comp_inner_le_volume_slabs`: the comparison with slabs.
* `TopComb.volume_slabs_eq_top`: the intersection has infinite volume if the `u i` do not span `E`.

## References

* M. Meyer, A. Pajor, *Sections of the unit ball of `L_p^n`*, J. Funct. Anal. 80 (1988), 109–123.
* K. Ball, A. Pajor, *Convex bodies with few faces*, Proc. Amer. Math. Soc. 110 (1990), 225–231.
-/

public section

open MeasureTheory Set Module Submodule
open scoped ENNReal RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_comp_mul_left_eq {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ t, F (a * t) = ENNReal.ofReal a⁻¹ * ∫⁻ t, F t := by
  rw [← lintegral_map hF (measurable_const_mul a), Real.map_volume_mul_left ha.ne',
    lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.2 ha)]

/-- Integration along a direction `u` of length one, first over the hyperplanes orthogonal to
`u`. -/
theorem lintegral_eq_lintegral_height {u : E} (hu : ‖u‖ = 1) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ r : ℝ, ∫⁻ y : (ℝ ∙ u)ᗮ, f ((y : E) + r • u) := by
  rw [TauCeti.lintegral_eq_lintegral_lintegral_line u hu hf.aemeasurable, lintegral_lintegral_swap]
  exact (hf.comp (by fun_prop : Measurable fun q : (ℝ ∙ u)ᗮ × ℝ ↦
    (q.1 : E) + q.2 • u)).aemeasurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The height of a point over the hyperplane orthogonal to a unit vector. -/
theorem inner_add_smul_eq {u : E} (hu : ‖u‖ = 1) (y : (ℝ ∙ u)ᗮ) (r : ℝ) :
    ⟪u, (y : E) + r • u⟫ = r := by
  rw [inner_add_right, mem_orthogonal_singleton_iff_inner_right.1 y.2,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

/-- **Replacement of one factor.** Let `F` and `G` be functions on the line with `F 0 ≤ G 0` and
`∫_s F ≤ ∫_s G` for all symmetric intervals `s`. Then `∫ F ⟪u, x⟫ H(x) dx ≤ ∫ G ⟪u, x⟫ H(x) dx` for
every even log-concave function `H` on `E`. -/
theorem lintegral_mul_comp_inner_le {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (h0 : F 0 ≤ G 0) (h : ∀ s : Set ℝ, MeasurableSet s → Convex ℝ s → (∀ x ∈ s, -x ∈ s) →
      ∫⁻ t in s, F t ≤ ∫⁻ t in s, G t) (u : E) {H : E → ℝ≥0∞} (hH : Measurable H)
    (hlc : TauCeti.LogConcave H) (he : ∀ x, H (-x) = H x) :
    ∫⁻ x, F ⟪u, x⟫ * H x ≤ ∫⁻ x, G ⟪u, x⟫ * H x := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [inner_zero_left]
    exact lintegral_mono fun x ↦ mul_le_mul_left h0 _
  set a := ‖u‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hu
  set e := a⁻¹ • u with he'
  have he1 : ‖e‖ = 1 := by
    rw [he', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha0.ne']
  have hue : u = a • e := by rw [he', smul_inv_smul₀ ha0.ne']
  set k : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ y : (ℝ ∙ e)ᗮ, H ((y : E) + r • e) with hk
  have hm2 : Measurable fun q : ℝ × (ℝ ∙ e)ᗮ ↦ H ((q.2 : E) + q.1 • e) :=
    hH.comp (by fun_prop)
  have hkm : Measurable k := hm2.lintegral_prod_right'
  have hklc : TauCeti.LogConcave k := by
    refine TauCeti.LogConcave.lintegral_prod_right
      (fun θ h1 h2 ↦ TauCeti.hasPrekopaLeindler_volume _ h1 h2) hm2 ?_
    let L : ℝ × (ℝ ∙ e)ᗮ →ₗ[ℝ] E := (LinearMap.toSpanSingleton ℝ E e).coprod (ℝ ∙ e)ᗮ.subtype
    have : (fun q : ℝ × (ℝ ∙ e)ᗮ ↦ H ((q.2 : E) + q.1 • e)) = H ∘ L := by
      ext q
      simp [L, add_comm]
    rw [this]
    exact hlc.comp_linearMap L
  have hke (r : ℝ) : k (-r) = k r := by
    simp only [hk]
    rw [← lintegral_neg_eq_self]
    refine lintegral_congr fun y ↦ ?_
    rw [← he]
    congr 1
    simp [add_comm]
  have key {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
      ∫⁻ x, Φ ⟪u, x⟫ * H x = ENNReal.ofReal a⁻¹ * ∫⁻ r, k (a⁻¹ * r) ∂volume.withDensity Φ := by
    have hk' : Measurable fun r ↦ k (a⁻¹ * r) := hkm.comp (measurable_const_mul _)
    rw [lintegral_eq_lintegral_height he1 (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ hΦ hk',
      ← lintegral_comp_mul_left_eq ha0 (hΦ.mul hk')]
    refine lintegral_congr fun r ↦ ?_
    have h1 (y : (ℝ ∙ e)ᗮ) : ⟪u, (y : E) + r • e⟫ = a * r := by
      conv_lhs => rw [hue]
      rw [real_inner_smul_left, inner_add_smul_eq he1]
    simp only [h1, Pi.mul_apply, inv_mul_cancel_left₀ ha0.ne']
    exact lintegral_const_mul _ (hm2.comp measurable_prodMk_left)
  rw [key hF, key hG]
  refine mul_le_mul' le_rfl ?_
  refine TauCeti.lintegral_le_lintegral_of_forall_convex (fun s hs hsc hsn ↦ ?_)
    (hkm.comp (measurable_const_mul _)) ?_ fun r ↦ ?_
  · rw [withDensity_apply _ hs, withDensity_apply _ hs]
    exact h s hs hsc hsn
  · exact hklc.comp_linearMap (LinearMap.mulLeft ℝ a⁻¹)
  · simp only [mul_neg, hke]

variable {ι : Type*}

/-- **Comparison of products.** Let `F i` and `G i` be even log-concave functions on the line with
`F i 0 ≤ G i 0` and `∫_s F i ≤ ∫_s G i` for all symmetric intervals `s`. Then
`∫ ∏ F i ⟪u i, x⟫ dx ≤ ∫ ∏ G i ⟪u i, x⟫ dx`. -/
theorem lintegral_prod_comp_inner_le (S : Finset ι) {F G : ι → ℝ → ℝ≥0∞}
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (hFl : ∀ i, TauCeti.LogConcave (F i)) (hGl : ∀ i, TauCeti.LogConcave (G i))
    (hFe : ∀ i t, F i (-t) = F i t) (hGe : ∀ i t, G i (-t) = G i t)
    (h0 : ∀ i, F i 0 ≤ G i 0) (h : ∀ i (s : Set ℝ), MeasurableSet s → Convex ℝ s →
      (∀ x ∈ s, -x ∈ s) → ∫⁻ t in s, F i t ≤ ∫⁻ t in s, G i t) (u : ι → E) :
    ∫⁻ x, ∏ i ∈ S, F i ⟪u i, x⟫ ≤ ∫⁻ x, ∏ i ∈ S, G i ⟪u i, x⟫ := by
  classical
  have hlin {Φ : ℝ → ℝ≥0∞} (hΦ : TauCeti.LogConcave Φ) (v : E) :
      TauCeti.LogConcave fun x : E ↦ Φ ⟪v, x⟫ := hΦ.comp_linearMap (innerSL ℝ v).toLinearMap
  have hprod : ∀ T : Finset ι, TauCeti.LogConcave fun x : E ↦ ∏ i ∈ T, F i ⟪u i, x⟫ := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using TauCeti.logConcave_const (E := E) 1
    | insert j T hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hlin (hFl j) (u j)).mul ih
  have main : ∀ T : Finset ι, ∀ H : E → ℝ≥0∞, Measurable H → TauCeti.LogConcave H →
      (∀ x, H (-x) = H x) → ∫⁻ x, (∏ i ∈ T, F i ⟪u i, x⟫) * H x ≤
        ∫⁻ x, (∏ i ∈ T, G i ⟪u i, x⟫) * H x := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro H _ _ _; simp
    | insert j T hj ih =>
      intro H hH hHl hHe
      simp only [Finset.prod_insert hj]
      have hFm (i : ι) : Measurable fun x : E ↦ F i ⟪u i, x⟫ := (hF i).comp (by fun_prop)
      have hGm (i : ι) : Measurable fun x : E ↦ G i ⟪u i, x⟫ := (hG i).comp (by fun_prop)
      calc ∫⁻ x, F j ⟪u j, x⟫ * (∏ i ∈ T, F i ⟪u i, x⟫) * H x
          = ∫⁻ x, F j ⟪u j, x⟫ * ((∏ i ∈ T, F i ⟪u i, x⟫) * H x) := by simp only [mul_assoc]
        _ ≤ ∫⁻ x, G j ⟪u j, x⟫ * ((∏ i ∈ T, F i ⟪u i, x⟫) * H x) := by
          refine lintegral_mul_comp_inner_le (hF j) (hG j) (h0 j) (h j) (u j)
            ((Finset.measurable_fun_prod T fun i _ ↦ hFm i).mul hH) ((hprod T).mul hHl) fun x ↦ ?_
          simp only [inner_neg_right, hFe, hHe]
        _ = ∫⁻ x, (∏ i ∈ T, F i ⟪u i, x⟫) * (G j ⟪u j, x⟫ * H x) :=
          lintegral_congr fun x ↦ by ring
        _ ≤ ∫⁻ x, (∏ i ∈ T, G i ⟪u i, x⟫) * (G j ⟪u j, x⟫ * H x) := by
          refine ih _ ((hGm j).mul hH) ((hlin (hGl j) (u j)).mul hHl) fun x ↦ ?_
          simp only [inner_neg_right, hGe, hHe]
        _ = _ := lintegral_congr fun x ↦ by ring
  simpa using main S (fun _ ↦ 1) measurable_const (TauCeti.logConcave_const 1) fun _ ↦ rfl

/-- An even function `F ≤ 1` on the line with integral at most `2` has at most the integral of the
indicator function of `[-1, 1]` over every symmetric interval. -/
private theorem setLIntegral_le_indicator_Icc {F : ℝ → ℝ≥0∞} (h1 : ∀ t, F t ≤ 1)
    (h2 : ∫⁻ t, F t ≤ 2) {s : Set ℝ} (hsc : Convex ℝ s)
    (hsn : ∀ x ∈ s, -x ∈ s) :
    ∫⁻ t in s, F t ≤ ∫⁻ t in s, (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1) t := by
  rw [lintegral_indicator_const measurableSet_Icc, one_mul,
    Measure.restrict_apply measurableSet_Icc]
  by_cases h : s ⊆ Icc (-1) 1
  · rw [inter_eq_right.2 h]
    calc ∫⁻ t in s, F t ≤ ∫⁻ _ in s, 1 := lintegral_mono fun t ↦ h1 t
      _ = volume s := setLIntegral_one s
  · obtain ⟨x, hx, hx1⟩ := not_subset.1 h
    have h3 : Icc (-1 : ℝ) 1 ⊆ s := by
      intro y hy
      have hx2 : 1 < |x| := by
        by_contra! h4
        exact hx1 (abs_le.1 h4)
      have h5 : |x| ∈ s ∧ -|x| ∈ s := by
        rcases abs_choice x with h6 | h6 <;> rw [h6]
        · exact ⟨hx, hsn x hx⟩
        · exact ⟨hsn x hx, by simpa using hx⟩
      exact hsc.ordConnected.out h5.2 h5.1 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [inter_eq_left.2 h3, Real.volume_Icc]
    refine (setLIntegral_le_lintegral s F).trans (h2.trans ?_)
    norm_num

/-- **Comparison with slabs.** Let `F i` be even log-concave functions on the line with `F i ≤ 1`
and `∫ F i ≤ 2`. Then `∫ ∏ F i ⟪u i, x⟫ dx` is at most the volume of the intersection of the slabs
`{x | |⟪u i, x⟫| ≤ 1}`. -/
theorem lintegral_prod_comp_inner_le_volume_slabs [Fintype ι] {F : ι → ℝ → ℝ≥0∞}
    (hF : ∀ i, Measurable (F i)) (hFl : ∀ i, TauCeti.LogConcave (F i))
    (hFe : ∀ i t, F i (-t) = F i t) (h1 : ∀ i t, F i t ≤ 1) (h2 : ∀ i, ∫⁻ t, F i t ≤ 2)
    (u : ι → E) :
    ∫⁻ x, ∏ i, F i ⟪u i, x⟫ ≤ volume {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} := by
  classical
  have hK : MeasurableSet {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  refine (lintegral_prod_comp_inner_le Finset.univ
    (G := fun _ ↦ (Icc (-1 : ℝ) 1).indicator fun _ ↦ 1) hF
    (fun _ ↦ measurable_const.indicator measurableSet_Icc) hFl
    (fun _ ↦ (convex_Icc _ _).logConcave_indicator 1) hFe (fun _ t ↦ ?_) (fun i ↦ ?_)
    (fun i s _ hsc hsn ↦ setLIntegral_le_indicator_Icc (h1 i) (h2 i) hsc hsn) u).trans ?_
  · simp only [indicator_apply, mem_Icc]
    congr 1
    exact propext ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  · simpa [indicator_apply] using h1 i 0
  · rw [← lintegral_indicator_one hK]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : ∀ i, |⟪u i, x⟫| ≤ 1
    · rw [indicator_of_mem (by exact hx)]
      exact Finset.prod_le_one fun i _ ↦ indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · exact zero_le
      · exact indicator_of_notMem (fun h ↦ hi.not_ge (abs_le.2 h)) _

/-- An intersection of slabs that contains a line has infinite volume. -/
theorem volume_slabs_eq_top [Finite ι] {u : ι → E} (h : span ℝ (range u) ≠ ⊤) :
    volume {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} = ⊤ := by
  obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot
    (mt orthogonal_eq_bot_iff.1 h)
  set e := ‖w‖⁻¹ • w with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  have hue (i : ι) : ⟪u i, e⟫ = 0 := by
    rw [he, real_inner_smul_right, (mem_orthogonal _ w).1 hw _ (subset_span (mem_range_self i)),
      mul_zero]
  set K := {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} with hK
  have hKm : MeasurableSet K := by
    simp only [hK, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  set S := {y : (ℝ ∙ e)ᗮ | (y : E) ∈ K} with hS
  have hSm : MeasurableSet S := measurable_subtype_coe hKm
  have hS0 : volume S ≠ 0 := by
    have ho : IsOpen {y : (ℝ ∙ e)ᗮ | ∀ i, |⟪u i, (y : E)⟫| < 1} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
    have hsub : {y : (ℝ ∙ e)ᗮ | ∀ i, |⟪u i, (y : E)⟫| < 1} ⊆ S := by
      intro y hy
      simp only [hS, hK, mem_ofPred_eq] at hy ⊢
      exact fun i ↦ (hy i).le
    exact fun h0 ↦ (ho.measure_pos volume ⟨0, by simp⟩).ne' (measure_mono_null hsub h0)
  rw [← lintegral_indicator_one hKm,
    lintegral_eq_lintegral_height he1 (measurable_one.indicator hKm)]
  have h3 (r : ℝ) : ∫⁻ y : (ℝ ∙ e)ᗮ, K.indicator 1 ((y : E) + r • e) = volume S := by
    rw [← lintegral_indicator_one hSm]
    refine lintegral_congr fun y ↦ ?_
    have h4 : (y : E) + r • e ∈ K ↔ y ∈ S := by
      simp only [hS, hK, mem_ofPred_eq, inner_add_right, real_inner_smul_right, hue, mul_zero,
        add_zero]
    by_cases h5 : y ∈ S
    · rw [indicator_of_mem h5, indicator_of_mem (h4.2 h5)]; rfl
    · rw [indicator_of_notMem h5, indicator_of_notMem (mt h4.1 h5)]
  simp only [h3, lintegral_const, Real.volume_univ]
  exact ENNReal.mul_top hS0

end TopComb
