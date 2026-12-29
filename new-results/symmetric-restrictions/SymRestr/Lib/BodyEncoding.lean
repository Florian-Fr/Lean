module

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Squared distance functions of convex bodies

A nonempty compact convex set `L` in the ball of radius `R₀` in a Euclidean space is encoded by the
function `Ψ_L(u) = dist(Ru, L)²` on the unit sphere, where `R > R₀` is fixed. Convex bodies carry
the Hausdorff distance `dist L L'`.

* `SymRestr.dist_le_iff_innerSupportFun`: the Hausdorff distance of convex bodies is the maximum of
  `|h_L(u) - h_{L'}(u)|` over the unit vectors `u`;
* `SymRestr.encoding`: the function `Ψ_L`;
* `SymRestr.lemma_6_1_i`, `SymRestr.lemma_6_1_i_lipschitz`, `SymRestr.lemma_6_1_ii`,
  `SymRestr.lemma_6_1_ii_contDiff`, `SymRestr.lemma_6_1_iii`: **Lemma 6.1**;
* `SymRestr.greatCircle`, `SymRestr.HasLipschitzCircleDeriv`: the unit-speed great circles, and the
  functions on the sphere whose derivatives along them are Lipschitz.
-/

@[expose] public section

noncomputable section

open Set Metric RealInnerProductSpace

namespace SymRestr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The Hausdorff distance and support functions -/

theorem abs_innerSupportFun_sub_le [CompleteSpace E] (K L : ConvexBody E) (u : E) :
    |K.innerSupportFun u - L.innerSupportFun u| ≤ dist K L * ‖u‖ := by
  have key (A B : ConvexBody E) : A.innerSupportFun u - B.innerSupportFun u ≤ dist A B * ‖u‖ := by
    rw [sub_le_iff_le_add']
    refine A.innerSupportFun_le_iff.2 fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
    have h1 : ‖x - y‖ ≤ dist A B := by
      rw [← dist_eq_norm, ← hxy, ← ConvexBody.hausdorffDist_coe]
      exact infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top
    have h2 : ⟪x, u⟫ = ⟪y, u⟫ + ⟪x - y, u⟫ := by rw [inner_sub_left]; ring
    rw [h2]
    refine add_le_add (B.inner_le_innerSupportFun u hy) ((real_inner_le_norm _ _).trans ?_)
    gcongr
  exact abs_sub_le_iff.2 ⟨key K L, dist_comm K L ▸ key L K⟩

/-- **The Hausdorff distance of convex bodies** is the maximum of `|h_K(u) - h_L(u)|` over the unit
vectors `u`, where `h_K(u) = max_{z ∈ K} ⟨z, u⟩`. -/
theorem dist_le_iff_innerSupportFun [CompleteSpace E] (K L : ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    dist K L ≤ r ↔ ∀ u : E, ‖u‖ = 1 → |K.innerSupportFun u - L.innerSupportFun u| ≤ r := by
  refine ⟨fun h u hu => (abs_innerSupportFun_sub_le K L u).trans (by rwa [hu, mul_one]),
    fun h => ?_⟩
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((nonempty_closedBall.2 zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
  rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] at hf
  simp only [← ConvexBody.innerSupportFun_eq_supportFun_toDual]
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hr
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := h (‖v‖⁻¹ • v) (norm_smul_inv_norm hv)
  have h2 : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]
  rw [h2, ConvexBody.innerSupportFun_smul_of_nonneg _ _ (norm_nonneg v),
    ConvexBody.innerSupportFun_smul_of_nonneg _ _ (norm_nonneg v), ← mul_sub, abs_mul, abs_norm]
  exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans h1

/-! ### The nearest point -/

theorem exists_nearest (L : ConvexBody E) (z : E) : ∃ p ∈ L, infDist z (L : Set E) = ‖z - p‖ ∧
    ∀ y ∈ L, ⟪z - p, y - p⟫ ≤ 0 := by
  obtain ⟨p, hp, h⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty z
  refine ⟨p, hp, h.trans (dist_eq_norm _ _), ?_⟩
  have h1 : ‖z - p‖ = ⨅ w : (L : Set E), ‖z - w‖ := by
    rw [← dist_eq_norm, ← h, infDist_eq_iInf]
    simp only [dist_eq_norm]
  exact (norm_eq_iInf_iff_real_inner_le_zero L.convex hp).1 h1

/-- The point of the convex body `L` nearest to `z`. -/
def nearest (L : ConvexBody E) (z : E) : E := (exists_nearest L z).choose

theorem nearest_mem (L : ConvexBody E) (z : E) : nearest L z ∈ L :=
  (exists_nearest L z).choose_spec.1

theorem infDist_eq_nearest (L : ConvexBody E) (z : E) :
    infDist z (L : Set E) = ‖z - nearest L z‖ :=
  (exists_nearest L z).choose_spec.2.1

theorem inner_nearest_le (L : ConvexBody E) (z : E) {y : E} (hy : y ∈ L) :
    ⟪z - nearest L z, y - nearest L z⟫ ≤ 0 :=
  (exists_nearest L z).choose_spec.2.2 y hy

/-- The nearest-point map is firmly nonexpansive. -/
theorem norm_sq_nearest_le (L : ConvexBody E) (z z' : E) :
    ‖nearest L z - nearest L z'‖ ^ 2 +
      ‖(z - nearest L z) - (z' - nearest L z')‖ ^ 2 ≤ ‖z - z'‖ ^ 2 := by
  have h1 := inner_nearest_le L z (nearest_mem L z')
  have h2 := inner_nearest_le L z' (nearest_mem L z)
  set p := nearest L z
  set p' := nearest L z'
  have h3 : z - z' = (p - p') + ((z - p) - (z' - p')) := by abel
  have h4 : ⟪p - p', (z - p) - (z' - p')⟫ = -⟪z - p, p' - p⟫ - ⟪z' - p', p - p'⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  rw [h3, norm_add_sq_real, h4]
  linarith

theorem norm_sub_nearest_sub_le (L : ConvexBody E) (z z' : E) :
    ‖(z - nearest L z) - (z' - nearest L z')‖ ≤ ‖z - z'‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have := norm_sq_nearest_le L z z'
  have := sq_nonneg ‖nearest L z - nearest L z'‖
  linarith

/-- The function `z ↦ dist(z, L)²` has the gradient `2(z - Πz)`, where `Π` is the nearest-point
map. -/
theorem hasFDerivAt_infDist_sq (L : ConvexBody E) (z : E) :
    HasFDerivAt (fun z => infDist z (L : Set E) ^ 2)
      (innerSL ℝ ((2 : ℝ) • (z - nearest L z))) z := by
  have key (h : E) : |infDist (z + h) (L : Set E) ^ 2 - infDist z (L : Set E) ^ 2 -
      ⟪(2 : ℝ) • (z - nearest L z), h⟫| ≤ ‖h‖ ^ 2 := by
    have hz := infDist_eq_nearest L z
    have hz' := infDist_eq_nearest L (z + h)
    have h1 : infDist (z + h) (L : Set E) ≤ ‖z + h - nearest L z‖ :=
      (infDist_le_dist_of_mem (nearest_mem L z)).trans_eq (dist_eq_norm _ _)
    have h2 : infDist z (L : Set E) ≤ ‖z - nearest L (z + h)‖ :=
      (infDist_le_dist_of_mem (nearest_mem L (z + h))).trans_eq (dist_eq_norm _ _)
    have h3 := pow_le_pow_left₀ infDist_nonneg h1 2
    have h4 := pow_le_pow_left₀ infDist_nonneg h2 2
    have h5 : z + h - nearest L z = (z - nearest L z) + h := by abel
    have h6 : z - nearest L (z + h) = (z + h - nearest L (z + h)) - h := by abel
    rw [h5, norm_add_sq_real, ← hz] at h3
    rw [h6, norm_sub_sq_real, ← hz'] at h4
    have h7 : ⟪z - nearest L z, h⟫ ≤ ⟪z + h - nearest L (z + h), h⟫ := by
      have h8 := inner_nearest_le L z (nearest_mem L (z + h))
      have h9 := inner_nearest_le L (z + h) (nearest_mem L z)
      have h10 : ⟪z + h - nearest L (z + h), h⟫ - ⟪z - nearest L z, h⟫ =
          ‖(z + h - nearest L (z + h)) - (z - nearest L z)‖ ^ 2 -
            ⟪z - nearest L z, nearest L (z + h) - nearest L z⟫ -
            ⟪z + h - nearest L (z + h), nearest L z - nearest L (z + h)⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          real_inner_comm]
        ring
      have := sq_nonneg ‖(z + h - nearest L (z + h)) - (z - nearest L z)‖
      linarith
    rw [inner_smul_left, abs_le]
    simp only [conj_trivial]
    constructor <;> linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound 1 (.of_forall fun h => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  rw [one_mul, Real.norm_of_nonneg (sq_nonneg ‖h‖), Real.norm_eq_abs]
  exact key h

/-! ### Great circles -/

/-- The unit-speed great circle `t ↦ cos t · u + sin t · w`, for orthonormal `u`, `w`. -/
def greatCircle {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫ = 0) (t : ℝ) :
    sphere (0 : E) 1 :=
  ⟨Real.cos t • u + Real.sin t • w, mem_sphere_zero_iff_norm.2 (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, norm_smul, norm_smul, hu, hw,
      inner_smul_left, inner_smul_right, huw]
    simp [Real.cos_sq_add_sin_sq])⟩

theorem coe_greatCircle {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫ = 0) (t : ℝ) :
    (greatCircle hu hw huw t : E) = Real.cos t • u + Real.sin t • w := rfl

/-- The function `ψ` on the unit sphere is differentiable along every unit-speed great circle, and
the derivative is Lipschitz with the constant `Γ`. -/
def HasLipschitzCircleDeriv (Γ : ℝ) (ψ : sphere (0 : E) 1 → ℝ) : Prop :=
  ∀ (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫ = 0), ∃ ψ' : ℝ → ℝ,
    (∀ t, HasDerivAt (fun t => ψ (greatCircle hu hw huw t)) (ψ' t) t) ∧
      ∀ t t', |ψ' t - ψ' t'| ≤ Γ * |t - t'|

/-! ### The encoding -/

/-- The function `Ψ_L(u) = dist(Ru, L)²` on the unit sphere. -/
def encoding (R : ℝ) (L : ConvexBody E) : C(sphere (0 : E) 1, ℝ) where
  toFun u := infDist (R • (u : E)) (L : Set E) ^ 2
  continuous_toFun := ((continuous_infDist_pt _).comp
    (continuous_const.smul continuous_subtype_val)).pow 2

theorem encoding_apply (R : ℝ) (L : ConvexBody E) (u : sphere (0 : E) 1) :
    encoding R L u = infDist (R • (u : E)) (L : Set E) ^ 2 := rfl

/-- The action of a linear isometry on the unit sphere. -/
def sphereMap (g : E ≃ₗᵢ[ℝ] E) : C(sphere (0 : E) 1, sphere (0 : E) 1) where
  toFun u := ⟨g u, mem_sphere_zero_iff_norm.2 ((g.norm_map _).trans (norm_eq_of_mem_sphere u))⟩
  continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_sphereMap (g : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) :
    (sphereMap g u : E) = g u := rfl

variable {R R₀ : ℝ}

/-- **Lemma 6.1(i)**, equivariance: `Ψ_{gL} = Ψ_L ∘ g⁻¹`. -/
theorem lemma_6_1_i (R : ℝ) (L : ConvexBody E) (g : E ≃ₗᵢ[ℝ] E) :
    encoding R (L.map (g : E →L[ℝ] E)) = (encoding R L).comp (sphereMap g.symm) := by
  ext u
  rw [ContinuousMap.comp_apply, encoding_apply, encoding_apply, ConvexBody.coe_map, coe_sphereMap,
    ← map_smul]
  congr 1
  have h := infDist_image (α := E) (β := E) (Φ := g) g.isometry (x := g.symm (R • (u : E)))
    (t := (L : Set E))
  rw [g.apply_symm_apply] at h
  exact h

variable [FiniteDimensional ℝ E]

/-- **Lemma 6.1(i)**, continuity: `‖Ψ_L - Ψ_{L'}‖ ≤ 2(R + R₀) d_H(L, L')` for convex bodies in the
ball of radius `R₀`. -/
theorem lemma_6_1_i_lipschitz (hR₀ : 0 ≤ R₀) (hR : R₀ < R) {L L' : ConvexBody E}
    (hL : ∀ z ∈ L, ‖z‖ ≤ R₀) (hL' : ∀ z ∈ L', ‖z‖ ≤ R₀) :
    ‖encoding R L - encoding R L'‖ ≤ 2 * (R + R₀) * dist L L' := by
  have hR' : 0 < R := hR₀.trans_lt hR
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
  have hz : ‖R • (u : E)‖ = R := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hR'.le]
  have hb {M : ConvexBody E} (hM : ∀ z ∈ M, ‖z‖ ≤ R₀) :
      infDist (R • (u : E)) (M : Set E) ≤ R + R₀ := by
    obtain ⟨z, hz'⟩ := M.nonempty
    refine (infDist_le_dist_of_mem hz').trans ((dist_eq_norm _ _).trans_le ?_)
    exact (norm_sub_le _ _).trans (add_le_add hz.le (hM z hz'))
  have hd : |infDist (R • (u : E)) (L : Set E) - infDist (R • (u : E)) (L' : Set E)| ≤
      dist L L' := by
    have h1 := infDist_le_infDist_add_hausdorffDist (x := R • (u : E))
      (ConvexBody.hausdorffEDist_ne_top (K := L) (L := L'))
    have h2 := infDist_le_infDist_add_hausdorffDist (x := R • (u : E))
      (ConvexBody.hausdorffEDist_ne_top (K := L') (L := L))
    rw [ConvexBody.hausdorffDist_coe] at h1 h2
    rw [dist_comm] at h2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  rw [ContinuousMap.sub_apply, encoding_apply, encoding_apply, sq_sub_sq, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (add_nonneg infDist_nonneg infDist_nonneg)]
  exact mul_le_mul (by linarith [hb hL, hb hL']) hd (abs_nonneg _) (by positivity)

omit [FiniteDimensional ℝ E] in
/-- **Lemma 6.1(ii)**, regularity: `Ψ_L` is the restriction of the continuously differentiable
function `u ↦ dist(Ru, L)²` to the unit sphere. -/
theorem lemma_6_1_ii_contDiff (R : ℝ) (L : ConvexBody E) :
    ContDiff ℝ 1 fun u : E => infDist (R • u) (L : Set E) ^ 2 := by
  have h : ContDiff ℝ 1 fun z : E => infDist z (L : Set E) ^ 2 := by
    refine contDiff_one_iff_hasFDerivAt.2 ⟨_, ?_, hasFDerivAt_infDist_sq L⟩
    refine (innerSL ℝ).continuous.comp (continuous_const.smul ?_)
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun z z' => by
      simpa [dist_eq_norm] using norm_sub_nearest_sub_le L z z').continuous
  exact h.comp (contDiff_const.smul contDiff_id)

omit [FiniteDimensional ℝ E] in
/-- **Lemma 6.1(ii)**: along every unit-speed great circle the derivative of `Ψ_L` is Lipschitz with
the constant `4R² + 2RR₀`, for a convex body `L` in the ball of radius `R₀`. -/
theorem lemma_6_1_ii (hR₀ : 0 ≤ R₀) (hR : R₀ < R) {L : ConvexBody E} (hL : ∀ z ∈ L, ‖z‖ ≤ R₀) :
    HasLipschitzCircleDeriv (4 * R ^ 2 + 2 * R * R₀) (encoding R L) := by
  intro u w hu hw huw
  have hR' : 0 < R := hR₀.trans_lt hR
  -- the derivative of the great circle
  let c (t : ℝ) : E := Real.cos t • u + Real.sin t • w
  let c' (t : ℝ) : E := Real.cos t • w - Real.sin t • u
  have hc (t : ℝ) : HasDerivAt c (c' t) t := by
    have h := ((Real.hasDerivAt_cos t).smul_const u).add ((Real.hasDerivAt_sin t).smul_const w)
    convert! h using 1
    simp only [c', neg_smul]
    abel
  have hnorm (a b : ℝ) : ‖a • u + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hu, hw, inner_smul_left, inner_smul_right, huw]
    simp
  have hnc (t : ℝ) : ‖c t‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hnorm, Real.cos_sq_add_sin_sq, one_pow]
  have hnc' (t : ℝ) : ‖c' t‖ = 1 := by
    have h : c' t = (-Real.sin t) • u + Real.cos t • w := by simp only [c', neg_smul]; abel
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, h, hnorm, neg_sq, Real.sin_sq_add_cos_sq, one_pow]
  -- chords are shorter than arcs
  have harc (a b : ℝ) : 2 - 2 * Real.cos (a - b) ≤ (a - b) ^ 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := a - b)]
  have hchord (t t' : ℝ) : ‖c t - c t'‖ ≤ |t - t'| := by
    have h : c t - c t' = (Real.cos t - Real.cos t') • u + (Real.sin t - Real.sin t') • w := by
      simp only [c, sub_smul]; abel
    rw [← abs_norm, ← sq_le_sq, h, hnorm]
    refine le_trans (le_of_eq ?_) (harc t t')
    rw [Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq t + Real.sin_sq_add_cos_sq t'
  have hchord' (t t' : ℝ) : ‖c' t - c' t'‖ ≤ |t - t'| := by
    have h : c' t - c' t' = (Real.sin t' - Real.sin t) • u + (Real.cos t - Real.cos t') • w := by
      simp only [c', sub_smul]; abel
    rw [← abs_norm, ← sq_le_sq, h, hnorm]
    refine le_trans (le_of_eq ?_) (harc t t')
    rw [Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq t + Real.sin_sq_add_cos_sq t'
  let G (t : ℝ) : E := R • c t - nearest L (R • c t)
  refine ⟨fun t => ⟪(2 : ℝ) • G t, R • c' t⟫, fun t => ?_, fun t t' => ?_⟩
  · exact (hasFDerivAt_infDist_sq L (R • c t)).comp_hasDerivAt t ((hc t).const_smul R)
  have hG : ‖G t‖ ≤ R + R₀ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hL _ (nearest_mem L _)))
    rw [norm_smul, hnc, mul_one, Real.norm_of_nonneg hR'.le]
  have hG' : ‖G t - G t'‖ ≤ R * |t - t'| := by
    refine (norm_sub_nearest_sub_le L _ _).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR'.le]
    exact mul_le_mul_of_nonneg_left (hchord t t') hR'.le
  have h1 : ⟪(2 : ℝ) • G t, R • c' t⟫ - ⟪(2 : ℝ) • G t', R • c' t'⟫ =
      2 * R * (⟪G t, c' t - c' t'⟫ + ⟪G t - G t', c' t'⟫) := by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial]
    ring
  have h2 : |⟪G t, c' t - c' t'⟫| ≤ (R + R₀) * |t - t'| :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hG (hchord' t t') (norm_nonneg _)
      (by positivity))
  have h3 : |⟪G t - G t', c' t'⟫| ≤ R * |t - t'| := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hnc', mul_one]
  rw [h1, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 * R * |⟪G t, c' t - c' t'⟫ + ⟪G t - G t', c' t'⟫|
      ≤ 2 * R * ((R + R₀) * |t - t'| + R * |t - t'|) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add h2 h3)
    _ = (4 * R ^ 2 + 2 * R * R₀) * |t - t'| := by ring

omit [FiniteDimensional ℝ E] in
/-- A point of `L` at distance `h` from `L'` gives a point of the sphere of radius `R` where the
squared distances differ by at least `2(R - R₀)h`. -/
theorem exists_infDist_sq_sub_ge (hR : R₀ < R) {L L' : ConvexBody E} (hL : ∀ z ∈ L, ‖z‖ ≤ R₀)
    {z₀ : E} (hz₀ : z₀ ∈ L) (hh : 0 < infDist z₀ (L' : Set E)) : ∃ z : E, ‖z‖ = R ∧
      2 * (R - R₀) * infDist z₀ (L' : Set E) ≤
        infDist z (L' : Set E) ^ 2 - infDist z (L : Set E) ^ 2 := by
  have h0 := hL z₀ hz₀
  have hR₀ : 0 ≤ R₀ := (norm_nonneg _).trans h0
  set h := infDist z₀ (L' : Set E) with hdef
  have h1 : ‖z₀ - nearest L' z₀‖ = h := (infDist_eq_nearest L' z₀).symm
  set v := h⁻¹ • (z₀ - nearest L' z₀) with hv
  have hnv : ‖v‖ = 1 := by
    rw [hv, norm_smul, h1, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hh.ne']
  obtain ⟨t, ht, htR⟩ : ∃ t ∈ Icc (0 : ℝ) (2 * R), ‖z₀ + t • v‖ = R := by
    have hc : ContinuousOn (fun t : ℝ => ‖z₀ + t • v‖) (Icc 0 (2 * R)) := by fun_prop
    refine intermediate_value_Icc (by linarith) hc ⟨?_, ?_⟩
    · simpa using h0.trans hR.le
    · have h2 := norm_sub_le (z₀ + (2 * R) • v) z₀
      rw [add_sub_cancel_left, norm_smul, hnv, mul_one, Real.norm_of_nonneg (by linarith)] at h2
      linarith
  refine ⟨z₀ + t • v, htR, ?_⟩
  have ht1 : R - R₀ ≤ t := by
    have h2 := norm_add_le z₀ (t • v)
    rw [htR, norm_smul, hnv, mul_one, Real.norm_of_nonneg ht.1] at h2
    linarith
  have h2 : infDist (z₀ + t • v) (L : Set E) ≤ t := by
    refine (infDist_le_dist_of_mem hz₀).trans_eq ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hnv, mul_one, Real.norm_of_nonneg ht.1]
  have h3 : t + h ≤ infDist (z₀ + t • v) (L' : Set E) := by
    refine (le_infDist (α := E) (s := (L' : Set E)) L'.nonempty).2 fun z' hz' => ?_
    have h4 : ⟪z' - nearest L' z₀, v⟫ ≤ 0 := by
      rw [real_inner_comm, hv, inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by simpa using hh.le) (inner_nearest_le L' z₀ hz')
    have h5 : ⟪z₀ - nearest L' z₀, v⟫ = h := by
      rw [hv, inner_smul_right, real_inner_self_eq_norm_sq, h1, sq, inv_mul_cancel_left₀ hh.ne']
    have h6 : ⟪z₀ + t • v - z', v⟫ = ⟪z₀ - nearest L' z₀, v⟫ + t - ⟪z' - nearest L' z₀, v⟫ := by
      have h7 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnv, one_pow]
      simp only [inner_sub_left, inner_add_left, inner_smul_left, h7, conj_trivial]
      ring
    have h7 := real_inner_le_norm (z₀ + t • v - z') v
    rw [hnv, mul_one, h6, h5] at h7
    rw [dist_eq_norm]
    linarith
  have h4 := pow_le_pow_left₀ infDist_nonneg h2 2
  have h5 := pow_le_pow_left₀ (by linarith [ht.1]) h3 2
  nlinarith

/-- **Lemma 6.1(iii)**: `d_H(L, L') ≤ ‖Ψ_L - Ψ_{L'}‖ / (2(R - R₀))` for convex bodies in the ball of
radius `R₀`. -/
theorem lemma_6_1_iii (hR : R₀ < R) {L L' : ConvexBody E}
    (hL : ∀ z ∈ L, ‖z‖ ≤ R₀) (hL' : ∀ z ∈ L', ‖z‖ ≤ R₀) :
    dist L L' ≤ ‖encoding R L - encoding R L'‖ / (2 * (R - R₀)) := by
  have key {M M' : ConvexBody E} (hM : ∀ z ∈ M, ‖z‖ ≤ R₀) {z₀ : E} (hz₀ : z₀ ∈ M) :
      infDist z₀ (M' : Set E) ≤ ‖encoding R M - encoding R M'‖ / (2 * (R - R₀)) := by
    have hpos : 0 < 2 * (R - R₀) := by linarith
    have hR' : 0 < R := ((norm_nonneg _).trans (hM z₀ hz₀)).trans_lt hR
    rcases (infDist_nonneg (x := z₀) (s := (M' : Set E))).eq_or_lt with h | h
    · rw [← h]
      positivity
    obtain ⟨z, hz, h1⟩ := exists_infDist_sq_sub_ge (L' := M') hR hM hz₀ h
    let u : sphere (0 : E) 1 := ⟨R⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, hz, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hR'.ne']⟩
    have hu : R • (u : E) = z := by
      change R • R⁻¹ • z = z
      rw [smul_smul, mul_inv_cancel₀ hR'.ne', one_smul]
    have h2 := (encoding R M - encoding R M').norm_coe_le_norm u
    rw [ContinuousMap.sub_apply, encoding_apply, encoding_apply, hu, Real.norm_eq_abs,
      abs_sub_comm] at h2
    rw [le_div_iff₀ hpos, mul_comm]
    exact h1.trans ((le_abs_self _).trans h2)
  rw [← ConvexBody.hausdorffDist_coe]
  refine hausdorffDist_le_of_infDist (by have := sub_pos.2 hR; positivity) (fun x hx => key hL hx)
    fun x hx => ?_
  rw [norm_sub_rev]
  exact key hL' hx

end SymRestr
