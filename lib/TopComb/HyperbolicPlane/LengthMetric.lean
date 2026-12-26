module

public import TopComb.HyperbolicPlane.ModelBridge
public import TopComb.LengthStructures.Finsler
public import TopComb.LengthStructures.Speed
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
public import TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic
public import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Density
public import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The hyperbolic metric as a length metric

The metric of the upper half-plane is the metric of the conformal length structure in which a path
`γ = x + iy` has the length `∫ |γ'(t)| / y(t) dt`, and the metric of the disc of curvature `-1` is
that of the length `∫ 2 |γ'(t)| / (1 - |γ(t)|²) dt`.

Both follow from a general statement on a metric space `X` with an injective map `ι` to a normed
space: if `d(x', x) / ‖ι x' - ι x‖` tends to `f(x)` as `x' → x`, then a path `γ` for which `ι ∘ γ`
is piecewise continuously differentiable has the length `∫ f(γ(t)) ‖(ι ∘ γ)'(t)‖ dt`.

## Main results

* `eVariationOn_eq_lintegral_of_ratio`, `pathEDist_comap_conformal_eq_edist`: the general statement.
* `tendsto_dist_div_norm_sub`: `d(w, z) / |w - z| → 1 / Im z` in the upper half-plane.
* `eVariationOn_eq_lintegral_im`: the length of a piecewise continuously differentiable path in `ℍ`.
* `pathEDist_conformal_im`: the infimum of the lengths is the distance of `ℍ`.
* `eVariationOn_poincareDisc_eq_lintegral`, `pathEDist_conformal_poincareDisc`: the same for the
  disc.
* `contDiff_coe_geodesicLine`: the geodesic lines of `ℍ` are smooth curves in the plane.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Section 5.3.1.
-/

@[expose] public section

open Set Filter Complex TauCeti MeasureTheory TopComb.LengthStructures TopComb.MetricConvergence
open scoped UpperHalfPlane ComplexConjugate Topology ENNReal MatrixGroups Manifold ContDiff

noncomputable section

namespace TopComb.HyperbolicPlane

/-! ### Conformal embeddings of metric spaces -/

section Ratio

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : X → E}
  {f : X → ℝ} {γ : ℝ → X} {a b : ℝ}

/-- If `d(y, x) / ‖ι y - ι x‖` tends to `f x` as `y → x`, then a path `γ` for which `ι ∘ γ` is
piecewise continuously differentiable has the length `∫ f(γ) ‖(ι ∘ γ)'‖`. -/
theorem eVariationOn_eq_lintegral_of_ratio (hι : Function.Injective ι) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x)
    (h : ∀ x, Tendsto (fun y ↦ dist y x / ‖ι y - ι x‖) (𝓝[≠] x) (𝓝 (f x)))
    (hγ : ContinuousOn γ (Icc a b)) (hγ' : IsPiecewiseC1 (ι ∘ γ) a b) :
    eVariationOn γ (Icc a b) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (f (γ t)) * ‖deriv (ι ∘ γ) t‖ₑ := by
  induction hγ' with
  | @of a b hab hC =>
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hlt
    have hd : ContinuousOn (derivWithin (ι ∘ γ) (Icc a b)) (Icc a b) :=
      hC.continuousOn_derivWithin hU le_rfl
    have hv : ContinuousOn (fun t ↦ f (γ t) * ‖derivWithin (ι ∘ γ) (Icc a b) t‖) (Icc a b) :=
      (hf.comp_continuousOn hγ).mul hd.norm
    have key := eVariationOn_eq_integral_of_tendsto_speed (γ := γ) hab hv fun t ht ↦ ?_
    · rw [key, intervalIntegral.integral_of_le hab,
        ofReal_integral_eq_lintegral_ofReal
          ((hv.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun t ↦ mul_nonneg (hf0 _) (norm_nonneg _))]
      refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
      filter_upwards [volume.ae_ne b] with t htb ht
      rw [ENNReal.ofReal_mul (hf0 _), ofReal_norm,
        derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))]
    · -- The quotient of the distances, extended by its limit.
      classical
      let r : X → ℝ := fun y ↦ if y = γ t then f (γ t) else dist y (γ t) / ‖ι y - ι (γ t)‖
      have hr : ContinuousAt r (γ t) := by
        have h1 : r = Function.update (fun y ↦ dist y (γ t) / ‖ι y - ι (γ t)‖) (γ t) (f (γ t)) := by
          ext y
          simp only [r, Function.update_apply]
        rw [h1, continuousAt_update_same]
        exact h _
      have hr0 : r (γ t) = f (γ t) := ite_eq_left rfl
      have hrd (y : X) : dist y (γ t) = r y * ‖ι y - ι (γ t)‖ := by
        by_cases hy : y = γ t
        · simp [hy]
        · have : ‖ι y - ι (γ t)‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hι.ne hy))
          simp only [r, ite_eq_right hy]
          field_simp
      have h2 : Tendsto (fun s ↦ r (γ s)) (𝓝[Icc a b \ {t}] t) (𝓝 (f (γ t))) := by
        rw [← hr0]
        exact hr.tendsto.comp ((hγ t ht).mono_left (nhdsWithin_mono _ sdiff_subset))
      have h3 : HasDerivWithinAt (ι ∘ γ) (derivWithin (ι ∘ γ) (Icc a b) t) (Icc a b) t :=
        ((hC.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
      have h4 := (hasDerivWithinAt_iff_tendsto_slope.1 h3).norm
      refine (h2.mul h4).congr fun s ↦ ?_
      rw [hrd (γ s), slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
      simp only [Function.comp_apply]
      ring
  | @trans a c b h1 h2 ih ih' =>
    have h3 := eVariationOn.Icc_add_Icc γ h1.le h2.le (mem_univ c)
    simp only [univ_inter] at h3
    rw [← h3, ih (hγ.mono (Icc_subset_Icc_right h2.le)),
      ih' (hγ.mono (Icc_subset_Icc_left h1.le)), ← Ioc_union_Ioc_eq_Ioc h1.le h2.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- If moreover every two points are joined by an isometric path whose image under `ι` is
continuously differentiable, then the distance of `X` is the infimum of the lengths
`∫ F(δ) ‖δ'‖` of the paths `δ = ι ∘ γ`, where `F (ι x) = f x`. -/
theorem pathEDist_comap_conformal_eq_edist (hι : Function.Injective ι) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x)
    (h : ∀ x, Tendsto (fun y ↦ dist y x / ‖ι y - ι x‖) (𝓝[≠] x) (𝓝 (f x)))
    (hgeo : ∀ x y : X, ∃ γ : ℝ → X, Isometry γ ∧ ContDiff ℝ 1 (ι ∘ γ) ∧ γ 0 = x ∧ γ (dist x y) = y)
    {F : E → ℝ≥0∞} (hF : ∀ x, F (ι x) = ENNReal.ofReal (f x)) (x y : X) :
    ((LengthStructure.conformal F).comap ι).pathEDist x y = edist x y := by
  have hlen {γ : ℝ → X} {a b : ℝ} (hγ : ((LengthStructure.conformal F).comap ι).Adm γ a b) :
      ((LengthStructure.conformal F).comap ι).len γ a b = eVariationOn γ (Icc a b) := by
    rw [eVariationOn_eq_lintegral_of_ratio hι hf hf0 h hγ.1 hγ.2, LengthStructure.comap_len,
      LengthStructure.conformal_len]
    simp only [Function.comp_apply, hF]
  refine le_antisymm ?_ (LengthStructure.le_pathEDist_iff.2 fun γ a b hγ hx hy ↦ ?_)
  · obtain ⟨γ, h1, h2, h3, h4⟩ := hgeo x y
    have h5 : ((LengthStructure.conformal F).comap ι).Adm γ 0 (dist x y) :=
      ⟨h1.continuous.continuousOn, .of dist_nonneg h2.contDiffOn⟩
    have h6 := LengthStructure.pathEDist_le_len h5
    rw [h3, h4, hlen h5] at h6
    refine h6.trans ?_
    have h7 := (h1.lipschitzWith.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id)
      (s := Icc 0 (dist x y)) (mapsTo_univ _ _)
    rw [ENNReal.coe_one, one_mul, Function.comp_id] at h7
    refine h7.trans ?_
    have h8 := (monotoneOn_id (s := Icc 0 (dist x y))).eVariationOn_eq
      (left_mem_Icc.2 dist_nonneg) (right_mem_Icc.2 dist_nonneg)
    rw [inter_self] at h8
    refine h8.le.trans ?_
    simp [edist_dist]
  · rw [hlen hγ, ← hx, ← hy]
    have hab := hγ.2.le
    exact eVariationOn.edist_le γ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)

end Ratio

/-! ### The upper half-plane -/

/-- The quotient of the hyperbolic and the Euclidean distance tends to `1 / Im z` at `z`. -/
theorem tendsto_dist_div_norm_sub (z : ℍ) :
    Tendsto (fun w : ℍ ↦ dist w z / ‖(w : ℂ) - z‖) (𝓝[≠] z) (𝓝 z.im⁻¹) := by
  have h1 : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.arsinh u) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_arsinh 0).tendsto_slope_zero
    simpa using h
  let s : ℍ → ℝ := fun w ↦ 2 * √(w.im * z.im)
  have hs : Continuous s := by fun_prop
  have hs0 (w : ℍ) : 0 < s w := by
    have := w.im_pos
    have := z.im_pos
    positivity
  have hsz : s z = 2 * z.im := by
    simp only [s, Real.sqrt_mul_self z.im_pos.le]
  let u : ℍ → ℝ := fun w ↦ ‖(w : ℂ) - z‖ / s w
  have hu : Tendsto u (𝓝[≠] z) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous u := Continuous.div (by fun_prop) hs fun w ↦ (hs0 w).ne'
      have h3 : u z = 0 := by simp [u]
      rw [← h3]
      exact h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have : (w : ℂ) - z ≠ 0 := sub_ne_zero.2 fun h ↦ hw (UpperHalfPlane.ext h)
      exact div_ne_zero (norm_ne_zero_iff.2 this) (hs0 w).ne'
  have h4 : Tendsto (fun w ↦ 2 * (s w)⁻¹) (𝓝[≠] z) (𝓝 (2 * (s z)⁻¹)) :=
    ((hs.inv₀ fun w ↦ (hs0 w).ne').const_mul 2).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h5 := (h1.comp hu).mul h4
  rw [hsz, one_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have h6 : ‖(w : ℂ) - z‖ ≠ 0 :=
    norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ hw (UpperHalfPlane.ext h))
  have h7 := (hs0 w).ne'
  rw [UpperHalfPlane.dist_eq, dist_eq_norm]
  simp only [Function.comp_apply, u]
  change (‖(w : ℂ) - z‖ / s w)⁻¹ * Real.arsinh (‖(w : ℂ) - z‖ / s w) * (2 * (s w)⁻¹) =
    2 * Real.arsinh (‖(w : ℂ) - z‖ / s w) / ‖(w : ℂ) - z‖
  field_simp

/-- **The hyperbolic length.** A path `γ` in the upper half-plane that is piecewise continuously
differentiable as a path in the plane has the length `∫ |γ'(t)| / Im γ(t) dt`. -/
theorem eVariationOn_eq_lintegral_im {γ : ℝ → ℍ} {a b : ℝ}
    (hγ : IsPiecewiseC1 (fun t ↦ (γ t : ℂ)) a b) : eVariationOn γ (Icc a b) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (γ t).im⁻¹ * ‖deriv (fun t ↦ (γ t : ℂ)) t‖ₑ :=
  eVariationOn_eq_lintegral_of_ratio (ι := ((↑) : ℍ → ℂ)) (f := fun z ↦ z.im⁻¹)
    UpperHalfPlane.coe_injective (UpperHalfPlane.continuous_im.inv₀ fun z ↦ z.im_ne_zero)
    (fun z ↦ (inv_pos.2 z.im_pos).le) tendsto_dist_div_norm_sub
    (UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 hγ.continuousOn) hγ

/-- The geodesic lines of the upper half-plane are smooth curves in the plane. -/
theorem contDiff_coe_geodesicLine {n : ℕ∞ω} (g : PSL(2, ℝ)) :
    ContDiff ℝ n fun t ↦ (UpperHalfPlane.geodesicLine g t : ℂ) := by
  rw [← contMDiff_iff_contDiff]
  have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ((↑) : ℍ → ℂ) := by
    intro z
    exact contMDiff_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe z
  exact h1.comp (UpperHalfPlane.contMDiff_geodesicLine g)

/-- **The metric of the upper half-plane is a length metric**: the distance of two points is the
infimum of the lengths `∫ |γ'(t)| / Im γ(t) dt` of the piecewise continuously differentiable paths
in the upper half-plane that join them. -/
theorem pathEDist_conformal_im (z w : ℍ) :
    ((LengthStructure.conformal fun z : ℂ ↦ ENNReal.ofReal z.im⁻¹).comap
      ((↑) : ℍ → ℂ)).pathEDist z w = edist z w :=
  pathEDist_comap_conformal_eq_edist (f := fun z ↦ z.im⁻¹) UpperHalfPlane.coe_injective
    (UpperHalfPlane.continuous_im.inv₀ fun z ↦ z.im_ne_zero) (fun z ↦ (inv_pos.2 z.im_pos).le)
    tendsto_dist_div_norm_sub (fun x y ↦ by
      obtain ⟨g, h1, h2⟩ := UpperHalfPlane.exists_geodesicLine_zero_eq_and_dist_eq x y
      exact ⟨_, UpperHalfPlane.isometry_geodesicLine g, contDiff_coe_geodesicLine g, h1, h2⟩)
    (fun _ ↦ rfl) z w

/-! ### The disc -/

/-- The point of the complex plane given by a point of the disc of curvature `-1`. -/
def discCoe (w : ScaledSpace 2 PoincareDisc) : ℂ :=
  (PoincareDisc.toUnitDisc ((toScaled 2).symm w) : ℂ)

theorem discCoe_injective : Function.Injective discCoe :=
  Complex.UnitDisc.coe_injective.comp
    (PoincareDisc.toUnitDisc.injective.comp (toScaled 2).symm.injective)

theorem norm_discCoe_lt_one (w : ScaledSpace 2 PoincareDisc) : ‖discCoe w‖ < 1 :=
  (PoincareDisc.toUnitDisc ((toScaled 2).symm w)).norm_lt_one

theorem range_discCoe : range discCoe = Metric.ball 0 1 := by
  ext z
  rw [mem_ball_zero_iff]
  refine ⟨?_, fun h ↦ ⟨toScaled 2 (Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk z h)), ?_⟩⟩
  · rintro ⟨w, rfl⟩
    exact norm_discCoe_lt_one w
  · simp [discCoe]

theorem continuous_discCoe : Continuous discCoe :=
  Complex.UnitDisc.continuous_coe.comp (PoincareDisc.continuous_toUnitDisc.comp
    (scaledHomeomorph (X := PoincareDisc) (two_ne_zero (α := ℝ))).symm.continuous)

theorem isEmbedding_discCoe : Topology.IsEmbedding discCoe := by
  have h : discCoe = ((↑) : Complex.UnitDisc → ℂ) ∘ PoincareDisc.toUnitDiscHomeomorph ∘
      (scaledHomeomorph (X := PoincareDisc) (two_ne_zero (α := ℝ))).symm :=
    funext fun w ↦ by
      rw [Function.comp_apply, Function.comp_apply, PoincareDisc.toUnitDiscHomeomorph_apply]
      rfl
  rw [h]
  exact Complex.UnitDisc.isEmbedding_coe.comp (PoincareDisc.toUnitDiscHomeomorph.isEmbedding.comp
    (scaledHomeomorph (X := PoincareDisc) (two_ne_zero (α := ℝ))).symm.isEmbedding)

/-- The distance of the disc of curvature `-1` is `2 artanh |(z - w) / (1 - w̄ z)|`. -/
theorem dist_eq_two_mul_hyperbolicDist (z w : ScaledSpace 2 PoincareDisc) :
    dist z w = 2 * hyperbolicDist (discCoe z) (discCoe w) := by
  rw [dist_scaledSpace, abs_two, PoincareDisc.dist_eq]
  rfl

theorem discCoe_inversionIsometryEquiv (z : ℍ) :
    discCoe (inversionIsometryEquiv z) = EuclideanGeometry.inversion (-I) √2 (z : ℂ) :=
  coe_inversionIsometryEquiv z

theorem discCoe_cayleyIsometryEquiv (z τ : ℍ) :
    discCoe (cayleyIsometryEquiv z τ) = (τ - z) / (τ - conj (z : ℂ)) :=
  coe_cayleyIsometryEquiv z τ

/-- The quotient of the distance of the disc and the Euclidean distance tends to `2 / (1 - |z|²)`
at `z`. -/
theorem tendsto_dist_div_norm_sub_disc (z : ScaledSpace 2 PoincareDisc) :
    Tendsto (fun w ↦ dist w z / ‖discCoe w - discCoe z‖) (𝓝[≠] z)
      (𝓝 (2 / (1 - ‖discCoe z‖ ^ 2))) := by
  have h1 := (tendsto_hyperbolicDist_div_norm_sub (norm_discCoe_lt_one z)).const_mul 2
  have h2 : Tendsto discCoe (𝓝[≠] z) (𝓝[≠] discCoe z) :=
    continuous_discCoe.continuousAt.tendsto.inf
      (tendsto_principal_principal.2 fun w hw ↦ discCoe_injective.ne hw)
  refine (h1.comp h2).congr fun w ↦ ?_
  rw [Function.comp_apply, dist_comm, dist_eq_two_mul_hyperbolicDist, mul_div_assoc]

private theorem continuous_two_div :
    Continuous fun z : ScaledSpace 2 PoincareDisc ↦ 2 / (1 - ‖discCoe z‖ ^ 2) :=
  continuous_const.div (continuous_const.sub (continuous_discCoe.norm.pow 2)) fun z ↦ by
    have := norm_discCoe_lt_one z
    nlinarith [norm_nonneg (discCoe z)]

private theorem two_div_nonneg (z : ScaledSpace 2 PoincareDisc) :
    0 ≤ 2 / (1 - ‖discCoe z‖ ^ 2) := by
  have := norm_discCoe_lt_one z
  exact div_nonneg zero_le_two (by nlinarith [norm_nonneg (discCoe z)])

/-- **The hyperbolic length in the disc.** A path `γ` in the disc of curvature `-1` that is
piecewise continuously differentiable in the plane has the length
`∫ 2 |γ'(t)| / (1 - |γ(t)|²) dt`. -/
theorem eVariationOn_poincareDisc_eq_lintegral {γ : ℝ → ScaledSpace 2 PoincareDisc} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hγ' : IsPiecewiseC1 (discCoe ∘ γ) a b) :
    eVariationOn γ (Icc a b) = ∫⁻ t in Ioc a b,
      ENNReal.ofReal (2 / (1 - ‖discCoe (γ t)‖ ^ 2)) * ‖deriv (discCoe ∘ γ) t‖ₑ :=
  eVariationOn_eq_lintegral_of_ratio discCoe_injective continuous_two_div two_div_nonneg
    tendsto_dist_div_norm_sub_disc hγ hγ'

/-- Every two points of the disc are joined by an isometric smooth curve. -/
theorem exists_isometry_contDiff_disc (z w : ScaledSpace 2 PoincareDisc) :
    ∃ γ : ℝ → ScaledSpace 2 PoincareDisc,
      Isometry γ ∧ ContDiff ℝ 1 (discCoe ∘ γ) ∧ γ 0 = z ∧ γ (dist z w) = w := by
  obtain ⟨x, rfl⟩ := inversionIsometryEquiv.surjective z
  obtain ⟨y, rfl⟩ := inversionIsometryEquiv.surjective w
  obtain ⟨g, h1, h2⟩ := UpperHalfPlane.exists_geodesicLine_zero_eq_and_dist_eq x y
  refine ⟨inversionIsometryEquiv ∘ UpperHalfPlane.geodesicLine g,
    inversionIsometryEquiv.isometry.comp (UpperHalfPlane.isometry_geodesicLine g), ?_,
    congrArg _ h1, ?_⟩
  · have h : discCoe ∘ inversionIsometryEquiv ∘ UpperHalfPlane.geodesicLine g =
        fun t ↦ EuclideanGeometry.inversion (-I) √2 (UpperHalfPlane.geodesicLine g t : ℂ) :=
      funext fun t ↦ discCoe_inversionIsometryEquiv _
    rw [h]
    refine contDiff_const.inversion contDiff_const (contDiff_coe_geodesicLine g) fun t ht ↦ ?_
    have h3 := (UpperHalfPlane.geodesicLine g t).im_pos
    rw [← UpperHalfPlane.coe_im, ht] at h3
    norm_num at h3
  · rw [inversionIsometryEquiv.dist_eq, Function.comp_apply, h2]

/-- **The metric of the disc is a length metric**: the distance of two points of the disc of
curvature `-1` is the infimum of the lengths `∫ 2 |γ'(t)| / (1 - |γ(t)|²) dt` of the piecewise
continuously differentiable paths in the disc that join them. -/
theorem pathEDist_conformal_poincareDisc (z w : ScaledSpace 2 PoincareDisc) :
    ((LengthStructure.conformal fun z : ℂ ↦ ENNReal.ofReal (2 / (1 - ‖z‖ ^ 2))).comap
      discCoe).pathEDist z w = edist z w :=
  pathEDist_comap_conformal_eq_edist (f := fun z ↦ 2 / (1 - ‖discCoe z‖ ^ 2)) discCoe_injective
    continuous_two_div two_div_nonneg tendsto_dist_div_norm_sub_disc
    exists_isometry_contDiff_disc (fun _ ↦ rfl) z w

end TopComb.HyperbolicPlane
