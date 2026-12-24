module

public import TopComb.TransformationGroups.CircleDegrees.DirectSums
public import TopComb.EquivariantHomotopy.LefschetzIndex.SphereClass

/-!
# One-point compactifications and radial maps

Let `V` be a finite-dimensional normed space. The inverse of the stereographic projection is a
homeomorphism of the one-point compactification `S^V` onto the unit sphere of `V ⊕ ℝ`
(`TopComb.poleHomeomorph`). It is natural for linear isometries. Therefore a map `f : S^V → S^W`
defines a radial map `V ⊕ ℝ → W ⊕ ℝ` (`TopComb.poleRadialMap`). For a self-map of `S^E`, where
`E` has real dimension at least two, the degree of this radial map is the degree of the map in
cohomology (`TopComb.degree_poleRadialMap`).
-/

@[expose] public section

noncomputable section

open Metric Module Topology Filter
open scoped OnePoint

namespace TopComb

section Pole

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The inverse of the stereographic projection, `v ↦ (2v, |v|² - 1) / (|v|² + 1)`, `∞ ↦ (0, 1)`. -/
def poleFun (p : OnePoint V) : WithLp 2 (V × ℝ) :=
  p.elim (WithLp.toLp 2 (0, 1)) fun v ↦ WithLp.toLp 2 ((2 / (‖v‖ ^ 2 + 1)) • v,
    (‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 + 1))

theorem poleFun_infty : poleFun (∞ : OnePoint V) = WithLp.toLp 2 (0, 1) := rfl

theorem poleFun_coe (v : V) : poleFun (v : OnePoint V) = WithLp.toLp 2 ((2 / (‖v‖ ^ 2 + 1)) • v,
    (‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 + 1)) := rfl

theorem poleFun_mem (p : OnePoint V) : poleFun p ∈ sphere (0 : WithLp 2 (V × ℝ)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    WithLp.prod_norm_sq_eq_of_L2]
  induction p using OnePoint.rec with
  | infty =>
    change ‖(0 : V)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 = 1 ^ 2
    simp
  | coe v =>
    change ‖(2 / (‖v‖ ^ 2 + 1)) • v‖ ^ 2 + ‖(‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 + 1)‖ ^ 2 = 1 ^ 2
    have h : 0 < ‖v‖ ^ 2 + 1 := by positivity
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / (‖v‖ ^ 2 + 1)), Real.norm_eq_abs,
      sq_abs]
    field_simp
    ring

theorem poleFun_injective : Function.Injective (poleFun (V := V)) := by
  have h1 : ∀ w : V, poleFun (w : OnePoint V) ≠ poleFun ∞ := fun w h ↦ by
    have h2 : (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = 1 := congrArg WithLp.snd h
    have h3 : (0 : ℝ) < ‖w‖ ^ 2 + 1 := by positivity
    rw [div_eq_one_iff_eq h3.ne'] at h2
    linarith
  intro p q h
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => exact (h1 w h.symm).elim
  | coe w =>
    induction q using OnePoint.rec with
    | infty => exact (h1 w h).elim
    | coe w' =>
      have h2 : (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = (‖w'‖ ^ 2 - 1) / (‖w'‖ ^ 2 + 1) :=
        congrArg WithLp.snd h
      have h3 : (2 / (‖w‖ ^ 2 + 1)) • w = (2 / (‖w'‖ ^ 2 + 1)) • w' := congrArg WithLp.fst h
      have h4 : (0 : ℝ) < ‖w‖ ^ 2 + 1 := by positivity
      have h5 : (0 : ℝ) < ‖w'‖ ^ 2 + 1 := by positivity
      have h6 : ‖w‖ ^ 2 = ‖w'‖ ^ 2 := by
        rw [div_eq_div_iff h4.ne' h5.ne'] at h2
        linarith
      rw [h6] at h3
      exact congrArg _ (smul_right_injective V (div_pos two_pos h5).ne' h3)

theorem exists_poleFun_eq {x : WithLp 2 (V × ℝ)} (hx : x ∈ sphere (0 : WithLp 2 (V × ℝ)) 1) :
    ∃ p, poleFun p = x := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, one_pow] at hx
  have h1 := norm_nonneg x.fst
  by_cases ht : x.snd = 1
  · refine ⟨∞, WithLp.ofLp_injective 2 (Prod.ext ?_ ht.symm)⟩
    have h2 : ‖x.fst‖ = 0 := by
      rw [ht] at hx
      nlinarith
    exact (norm_eq_zero.1 h2).symm
  · have ht1 : 0 < 1 - x.snd := by
      have : x.snd ≤ 1 := by nlinarith
      exact sub_pos.2 (this.lt_of_ne ht)
    have h2 : ‖(1 - x.snd)⁻¹ • x.fst‖ ^ 2 + 1 = 2 / (1 - x.snd) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      linarith
    have h3 : ‖(1 - x.snd)⁻¹ • x.fst‖ ^ 2 - 1 = 2 / (1 - x.snd) - 2 := by linarith
    refine ⟨((1 - x.snd)⁻¹ • x.fst : V), WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · change (2 / (‖(1 - x.snd)⁻¹ • x.fst‖ ^ 2 + 1)) • (1 - x.snd)⁻¹ • x.fst = x.fst
      rw [h2, smul_smul]
      have : 2 / (2 / (1 - x.snd)) * (1 - x.snd)⁻¹ = 1 := by field_simp
      rw [this, one_smul]
    · change (‖(1 - x.snd)⁻¹ • x.fst‖ ^ 2 - 1) / (‖(1 - x.snd)⁻¹ • x.fst‖ ^ 2 + 1) = x.snd
      rw [h2, h3]
      field_simp
      ring

/-- The map of the direct sums with `ℝ` given by a linear isometry. -/
def isometryCone (i : V →ₗᵢ[ℝ] W) (x : WithLp 2 (V × ℝ)) : WithLp 2 (W × ℝ) :=
  WithLp.toLp 2 (i x.fst, x.snd)

/-- The stereographic projection is natural for linear isometries. -/
theorem poleFun_map (i : V →ₗᵢ[ℝ] W) (p : OnePoint V) :
    poleFun (OnePoint.map i p) = isometryCone i (poleFun p) := by
  induction p using OnePoint.rec with
  | infty => exact congrArg (WithLp.toLp 2) (Prod.ext (map_zero i).symm rfl)
  | coe v =>
    change poleFun ((i v : W) : OnePoint W) = _
    rw [poleFun_coe, i.norm_map]
    exact congrArg (WithLp.toLp 2) (Prod.ext (map_smul i _ v).symm rfl)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

theorem continuous_poleFun : Continuous (poleFun (V := V)) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  rw [OnePoint.continuous_iff]
  have hc : Continuous fun v : V ↦ ‖v‖ := continuous_norm
  have hpos : ∀ w : V, ‖w‖ ^ 2 + 1 ≠ 0 := fun w ↦ by positivity
  refine ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun w : V ↦ ‖w‖) (cocompact V) atTop := tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun r : ℝ ↦ 2 * r⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    have ha : Tendsto (fun w : V ↦ (2 / (‖w‖ ^ 2 + 1)) • w) (cocompact V) (𝓝 0) := by
      refine squeeze_zero_norm (fun w ↦ ?_) (h2.comp h1)
      have h4 := norm_nonneg w
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      change _ ≤ 2 * ‖w‖⁻¹
      rcases h4.eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) h0]
        nlinarith
    have hb : Tendsto (fun w : V ↦ (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1)) (cocompact V) (𝓝 1) := by
      have h3 : Tendsto (fun r : ℝ ↦ 1 - 2 * (r ^ 2 + 1)⁻¹) atTop (𝓝 1) := by
        have h4 : Tendsto (fun r : ℝ ↦ r ^ 2 + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
        simpa using ((tendsto_inv_atTop_zero.comp h4).const_mul (2 : ℝ)).const_sub 1
      refine (h3.comp h1).congr fun w ↦ ?_
      change 1 - 2 * (‖w‖ ^ 2 + 1)⁻¹ = (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1)
      have := hpos w
      field_simp
      ring
    exact ((WithLp.prod_continuous_toLp 2 V ℝ).tendsto ((0 : V), (1 : ℝ))).comp (ha.prodMk_nhds hb)
  · exact (WithLp.prod_continuous_toLp 2 V ℝ).comp
      (((continuous_const.div ((hc.pow 2).add continuous_const) hpos).smul
        continuous_id).prodMk (((hc.pow 2).sub continuous_const).div
          ((hc.pow 2).add continuous_const) hpos))

variable (V) in
/-- **The stereographic projection**, as a homeomorphism of `S^V` onto the unit sphere of
`V ⊕ ℝ`. -/
def poleHomeomorph : OnePoint V ≃ₜ sphere (0 : WithLp 2 (V × ℝ)) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (fun p ↦ ⟨poleFun p, poleFun_mem p⟩)
    ⟨fun _ _ h ↦ poleFun_injective (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨p, hp⟩ := exists_poleFun_eq x.2
      exact ⟨p, Subtype.ext hp⟩⟩) (continuous_poleFun.subtype_mk _)

theorem coe_poleHomeomorph (p : OnePoint V) :
    (poleHomeomorph V p : WithLp 2 (V × ℝ)) = poleFun p := rfl

/-- **The radial map** `V ⊕ ℝ → W ⊕ ℝ` given by a map `S^V → S^W`. -/
def poleRadialMap (f : C(OnePoint V, OnePoint W)) :
    RadialMap (WithLp 2 (V × ℝ)) (WithLp 2 (W × ℝ)) :=
  RadialMap.ofSphereMap (((poleHomeomorph W : C(_, _)).comp f).comp (poleHomeomorph V).symm)

theorem poleRadialMap_poleFun (f : C(OnePoint V, OnePoint W)) (p : OnePoint V) :
    poleRadialMap f (poleFun p) = poleFun (f p) := by
  refine (RadialMap.ofSphereMap_coe _ (poleHomeomorph V p)).trans ?_
  change poleFun (f ((poleHomeomorph V).symm (poleHomeomorph V p))) = _
  rw [Homeomorph.symm_apply_apply]

omit [FiniteDimensional ℝ V] in
/-- Two radial maps on `V ⊕ ℝ` agree if they agree on the image of `S^V`. -/
theorem RadialMap.eq_of_poleFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : RadialMap (WithLp 2 (V × ℝ)) F} (h : ∀ p, a (poleFun p) = b (poleFun p)) : a = b :=
  RadialMap.ext_sphere fun x ↦ by
    obtain ⟨p, hp⟩ := exists_poleFun_eq x.2
    rw [← hp, h]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem norm_isometryCone (i : V →ₗᵢ[ℝ] W) (x : WithLp 2 (V × ℝ)) : ‖isometryCone i x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (· ^ 2 + _) (i.norm_map _)

/-- The map `V ⊕ ℝ → W ⊕ ℝ` given by an isometry as a radial map. -/
def coneIsometry (i : V →ₗᵢ[ℝ] W) : RadialMap (WithLp 2 (V × ℝ)) (WithLp 2 (W × ℝ)) where
  toFun := isometryCone i
  continuous_toFun := (WithLp.prod_continuous_toLp 2 W ℝ).comp
    ((i.continuous.comp (WithLp.continuous_fst 2 V ℝ)).prodMk (WithLp.continuous_snd 2 V ℝ))
  norm_map' := norm_isometryCone i
  map_smul' c _ x := congrArg (WithLp.toLp 2) (Prod.ext (map_smul i c x.fst) rfl)

/-- The radial maps given by maps of one-point compactifications are natural for isometries. -/
theorem poleRadialMap_isometryCone {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (i : V' →ₗᵢ[ℝ] V) (j : W' →ₗᵢ[ℝ] W) {f : C(OnePoint V, OnePoint W)}
    {f' : C(OnePoint V', OnePoint W')} (h : ∀ p, f (OnePoint.map i p) = OnePoint.map j (f' p))
    (x : WithLp 2 (V' × ℝ)) :
    poleRadialMap f (isometryCone i x) = isometryCone j (poleRadialMap f' x) := by
  have h1 : (poleRadialMap f).comp (coneIsometry i) = (coneIsometry j).comp (poleRadialMap f') :=
    RadialMap.eq_of_poleFun fun p ↦ by
      change poleRadialMap f (isometryCone i (poleFun p)) =
        isometryCone j (poleRadialMap f' (poleFun p))
      rw [← poleFun_map, poleRadialMap_poleFun, poleRadialMap_poleFun, h, poleFun_map]
  exact DFunLike.congr_fun h1 x

end Pole

/-- The degree of the radial map `E ⊕ ℝ → E ⊕ ℝ` given by a self-map of `S^E` is the degree of this
map in cohomology. -/
theorem degree_poleRadialMap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hE : finrank ℝ E = m + 2) (f : C(OnePoint E, OnePoint E)) :
    (poleRadialMap f).degree = selfMapDegree (m + 2) f := by
  have hF : finrank ℝ (WithLp 2 (E × ℝ)) = m + 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, finrank_prod, hE, finrank_self]
  have : Nontrivial (WithLp 2 (E × ℝ)) := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let g : C(sphere (0 : WithLp 2 (E × ℝ)) 1, sphere (0 : WithLp 2 (E × ℝ)) 1) :=
    ((poleHomeomorph E : C(_, _)).comp f).comp (poleHomeomorph E).symm
  have hg (p) : poleHomeomorph E (f p) = g (poleHomeomorph E p) := by
    change _ = poleHomeomorph E (f ((poleHomeomorph E).symm (poleHomeomorph E p)))
    rw [Homeomorph.symm_apply_apply]
  obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (V := WithLp 2 (E × ℝ)) (n := m) hF
  rw [poleRadialMap, RadialMap.degree_ofSphereMap,
    selfMapDegree_eq_of_semiconj (poleHomeomorph E) hg, selfMapDegree_eq o,
    mapDegree_eq_sphereDegree hF]

end TopComb
