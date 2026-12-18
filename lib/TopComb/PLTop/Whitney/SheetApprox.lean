module

public import TopComb.PLTop.Whitney.KuhnLip
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

/-!
# PL approximation of a smooth sheet

The smooth-to-PL step of the Whitney move for an immersion (2107.09816, Theorem 1.7(b), track S3,
item F). A sheet is a map `F : I^p → V`, `C¹` on the unit cube `I^p = [0,1]^p`.

* `exists_flat_of_contDiffOn`: a `C¹` map is uniformly flat at small scales:
  `‖F x - F y - DF(x₀) (x - y)‖ ≤ η ‖x - y‖` for `x`, `y` near `x₀`.
* `exists_pos_mul_le_norm_sub`: a `C¹` map, injective on `I^p` with injective derivatives, is
  bi-Lipschitz on `I^p` (a linear lower bound `c ‖x - y‖ ≤ ‖F x - F y‖`).
* `exists_pl_sheet` (**secant approximation**): for two interior points `u₁ ≠ u₂` and `ε > 0`
  there is a PL map `G` on `I^p` that equals the tangent affine map of `F` near `u₁` and near
  `u₂`, such that `G - F` is `ε`-Lipschitz and `ε`-small on `I^p`. The map `G` is the Kuhn
  interpolation (`KuhnLip.lean`) of `F` made affine near `u₁`, `u₂` by sup-norm bumps.

Then `G` is injective whenever `ε` is below the bi-Lipschitz constant of `F`
(`injOn_add_of_le`, `PLTop/Whitney/Sweep.lean`).
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb

open MW.LinearFrame

variable {p : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem interior_unitCube_nonempty (p : ℕ) : (interior (unitCube p)).Nonempty :=
  ⟨fun _ => 1 / 2, by
    rw [interior_unitCube]
    exact fun i _ => ⟨by norm_num, by norm_num⟩⟩

theorem uniqueDiffOn_unitCube (p : ℕ) : UniqueDiffOn ℝ (unitCube p) :=
  uniqueDiffOn_convex (convex_unitCube p) (interior_unitCube_nonempty p)

theorem norm_sub_le_one_of_mem_unitCube {x y : Fin p → ℝ} (hx : x ∈ unitCube p)
    (hy : y ∈ unitCube p) : ‖x - y‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    have h1 := mem_unitCube_iff_forall.1 hx i
    have h2 := mem_unitCube_iff_forall.1 hy i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- A continuous function, positive on a compact set, has a positive lower bound there. -/
theorem exists_pos_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {g : X → ℝ} (hg : ContinuousOn g K) (hpos : ∀ z ∈ K, 0 < g z) :
    ∃ μ > 0, ∀ z ∈ K, μ ≤ g z := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn h hg
    exact ⟨g z₀, hpos z₀ hz₀, fun z hz => hmin hz⟩

/-! ### Tangent affine maps -/

/-- The affine map `u ↦ a + L (u - u₀)`. -/
def tangentAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : V) (L : E →L[ℝ] V)
    (u₀ : E) : E →ᵃ[ℝ] V where
  toFun u := a + L (u - u₀)
  linear := L
  map_vadd' u v := by
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe]
    rw [show v + u - u₀ = v + (u - u₀) by abel, map_add]
    abel

@[simp] theorem tangentAffine_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : V)
    (L : E →L[ℝ] V) (u₀ u : E) : tangentAffine a L u₀ u = a + L (u - u₀) := rfl

@[simp] theorem tangentAffine_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : V)
    (L : E →L[ℝ] V) (u₀ : E) : (tangentAffine a L u₀).linear = L := rfl

/-! ### Flatness and the bi-Lipschitz bound -/

/-- **Flatness of `C¹` maps** on the unit cube: uniformly in `x₀`, the map is `η`-close to its
derivative at `x₀` on a `δ`-neighbourhood of `x₀`. -/
theorem exists_flat_of_contDiffOn {F : (Fin p → ℝ) → V} (hF : ContDiffOn ℝ 1 F (unitCube p))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x₀ ∈ unitCube p, ∀ x ∈ unitCube p, ∀ y ∈ unitCube p, ‖x - x₀‖ ≤ δ →
      ‖y - x₀‖ ≤ δ → ‖F x - F y - fderivWithin ℝ F (unitCube p) x₀ (x - y)‖ ≤ η * ‖x - y‖ := by
  set S := unitCube p
  set D := fderivWithin ℝ F S
  have hD : ContinuousOn D S := hF.continuousOn_fderivWithin (uniqueDiffOn_unitCube p) le_rfl
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_unitCube p).uniformContinuousOn_of_continuous hD) η hη
  refine ⟨δ / 2, by positivity, fun x₀ hx₀ x hx y hy hxd hyd => ?_⟩
  set T := S ∩ closedBall x₀ (δ / 2)
  have hT : Convex ℝ T := (convex_unitCube p).inter (convex_closedBall _ _)
  have hderiv : ∀ z ∈ T, HasFDerivWithinAt F (D z) T z := fun z hz =>
    ((hF.differentiableOn one_ne_zero z hz.1).hasFDerivWithinAt).mono inter_subset_left
  have hbound : ∀ z ∈ T, ‖D z - D x₀‖ ≤ η := fun z hz => by
    have h := huc z hz.1 x₀ hx₀ (by
      rw [dist_eq_norm]
      linarith [mem_closedBall_iff_norm.1 hz.2])
    rw [dist_eq_norm] at h
    exact h.le
  exact hT.norm_image_sub_le_of_norm_hasFDerivWithin_le' hderiv hbound
    ⟨hy, mem_closedBall_iff_norm.2 hyd⟩ ⟨hx, mem_closedBall_iff_norm.2 hxd⟩

/-- **A `C¹` embedding of the cube is bi-Lipschitz**: if `F` is `C¹` and injective on `I^p` with
injective derivatives, then `c ‖x - y‖ ≤ ‖F x - F y‖` on `I^p` for some `c > 0`. -/
theorem exists_pos_mul_le_norm_sub {F : (Fin p → ℝ) → V} (hF : ContDiffOn ℝ 1 F (unitCube p))
    (hinj : InjOn F (unitCube p))
    (hD : ∀ u ∈ unitCube p, Function.Injective (fderivWithin ℝ F (unitCube p) u)) :
    ∃ c > 0, ∀ x ∈ unitCube p, ∀ y ∈ unitCube p, c * ‖x - y‖ ≤ ‖F x - F y‖ := by
  set S := unitCube p
  set D := fderivWithin ℝ F S
  have hDc : ContinuousOn D S := hF.continuousOn_fderivWithin (uniqueDiffOn_unitCube p) le_rfl
  -- a uniform lower bound for the derivatives
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_le_of_isCompact
    ((isCompact_unitCube p).prod (isCompact_sphere (0 : Fin p → ℝ) 1))
    (g := fun z : (Fin p → ℝ) × (Fin p → ℝ) => ‖D z.1 z.2‖)
    (((hDc.comp continuousOn_fst fun z (hz : z ∈ S ×ˢ sphere (0 : Fin p → ℝ) 1) =>
      hz.1).clm_apply continuousOn_snd).norm)
    (fun z hz => by
      refine norm_pos_iff.2 fun h => ?_
      have h0 : z.2 = 0 := hD z.1 hz.1 (h.trans (map_zero _).symm)
      have h1 := mem_sphere_zero_iff_norm.1 hz.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1)
  have hlow : ∀ u ∈ S, ∀ v, μ * ‖v‖ ≤ ‖D u v‖ := by
    intro u hu v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hw : (u, ‖v‖⁻¹ • v) ∈ S ×ˢ sphere (0 : Fin p → ℝ) 1 :=
      ⟨hu, mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hvn.ne'])⟩
    have h := hμle _ hw
    simp only [map_smul, norm_smul, norm_inv, norm_norm] at h
    rw [le_inv_mul_iff₀ hvn] at h
    linarith
  obtain ⟨δ, hδ, hflat⟩ := exists_flat_of_contDiffOn hF (half_pos hμ)
  -- the pairs at distance `≥ δ`
  set P := (S ×ˢ S) ∩ {z : (Fin p → ℝ) × (Fin p → ℝ) | δ ≤ ‖z.1 - z.2‖}
  have hPc : IsCompact P :=
    ((isCompact_unitCube p).prod (isCompact_unitCube p)).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  have hFc : ContinuousOn F S := hF.continuousOn
  obtain ⟨μ₂, hμ₂, hμ₂le⟩ := exists_pos_le_of_isCompact hPc
    (g := fun z : (Fin p → ℝ) × (Fin p → ℝ) => ‖F z.1 - F z.2‖)
    (((hFc.comp continuousOn_fst fun z (hz : z ∈ P) => hz.1.1).sub
      (hFc.comp continuousOn_snd fun z (hz : z ∈ P) => hz.1.2)).norm)
    (fun z hz => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      have := hinj hz.1.1 hz.1.2 h
      have h2 := hz.2
      simp only [mem_ofPred_eq, this, sub_self, norm_zero] at h2
      linarith)
  refine ⟨min (μ / 2) μ₂, lt_min (half_pos hμ) hμ₂, fun x hx y hy => ?_⟩
  rcases le_or_gt δ ‖x - y‖ with hfar | hnear
  · have h1 := hμ₂le (x, y) ⟨⟨hx, hy⟩, hfar⟩
    have h2 := norm_sub_le_one_of_mem_unitCube hx hy
    calc min (μ / 2) μ₂ * ‖x - y‖ ≤ μ₂ * 1 :=
          mul_le_mul (min_le_right _ _) h2 (norm_nonneg _) hμ₂.le
      _ ≤ ‖F x - F y‖ := by simpa using h1
  · have h1 := hflat x hx x hx y hy (by rw [sub_self, norm_zero]; exact hδ.le)
      (by rw [norm_sub_rev]; exact hnear.le)
    have h2 := hlow x hx (x - y)
    have h3 : ‖D x (x - y)‖ ≤ ‖F x - F y‖ + μ / 2 * ‖x - y‖ := by
      calc ‖D x (x - y)‖ = ‖(F x - F y) - (F x - F y - D x (x - y))‖ := by abel_nf
        _ ≤ ‖F x - F y‖ + ‖F x - F y - D x (x - y)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add le_rfl h1
    calc min (μ / 2) μ₂ * ‖x - y‖ ≤ μ / 2 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      _ ≤ ‖F x - F y‖ := by linarith

/-! ### Bumps -/

/-- The sup-norm bump at `u₀` of radius `r`: `1` on `closedBall u₀ r`, `0` off `ball u₀ (2r)`,
`1/r`-Lipschitz. -/
def bump {E : Type*} [NormedAddCommGroup E] (u₀ : E) (r : ℝ) (u : E) : ℝ :=
  max 0 (min 1 (2 - ‖u - u₀‖ / r))

section Bump

variable {E : Type*} [NormedAddCommGroup E]

theorem bump_nonneg (u₀ : E) (r : ℝ) (u : E) : 0 ≤ bump u₀ r u := le_max_left _ _

theorem bump_le_one (u₀ : E) (r : ℝ) (u : E) : bump u₀ r u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem bump_eq_one {u₀ u : E} {r : ℝ} (hr : 0 < r) (h : ‖u - u₀‖ ≤ r) : bump u₀ r u = 1 := by
  have : 1 ≤ 2 - ‖u - u₀‖ / r := by
    rw [le_sub_comm, div_le_iff₀ hr]
    linarith
  simp [bump, min_eq_left this]

theorem bump_eq_zero {u₀ u : E} {r : ℝ} (hr : 0 < r) (h : 2 * r ≤ ‖u - u₀‖) :
    bump u₀ r u = 0 := by
  have : 2 - ‖u - u₀‖ / r ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr]
    linarith
  simp only [bump]
  exact max_eq_left ((min_le_right _ _).trans this)

theorem abs_bump_sub_le (u₀ : E) {r : ℝ} (hr : 0 < r) (x y : E) :
    |bump u₀ r x - bump u₀ r y| ≤ ‖x - y‖ / r := by
  unfold bump
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min 1 (2 - ‖x - u₀‖ / r)) 0
    (min 1 (2 - ‖y - u₀‖ / r))
  have h2 := abs_min_sub_min_le_max (1 : ℝ) (2 - ‖x - u₀‖ / r) 1 (2 - ‖y - u₀‖ / r)
  have h3 : |(2 - ‖x - u₀‖ / r) - (2 - ‖y - u₀‖ / r)| ≤ ‖x - y‖ / r := by
    rw [show (2 - ‖x - u₀‖ / r) - (2 - ‖y - u₀‖ / r) = (‖y - u₀‖ - ‖x - u₀‖) / r by ring,
      abs_div, abs_of_pos hr]
    refine div_le_div_of_nonneg_right ?_ hr.le
    calc _ ≤ ‖(y - u₀) - (x - u₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖x - y‖ := by rw [sub_sub_sub_cancel_right, norm_sub_rev]
  simp only [sub_self, abs_zero] at h1 h2
  have hpos : 0 ≤ ‖x - y‖ / r := div_nonneg (norm_nonneg _) hr.le
  exact h1.trans (max_le hpos (h2.trans (max_le hpos h3)))

/-- A bump times a map that is `η`-Lipschitz and `2rη`-small on the support is `3η`-Lipschitz. -/
theorem norm_bump_smul_sub_le {g : E → V} {S : Set E} (u₀ : E) {r η : ℝ} (hr : 0 < r)
    (hη : 0 ≤ η)
    (hgL : ∀ x ∈ S, ∀ y ∈ S, ‖x - u₀‖ < 2 * r → ‖y - u₀‖ < 2 * r →
      ‖g x - g y‖ ≤ η * ‖x - y‖)
    (hgb : ∀ x ∈ S, ‖x - u₀‖ < 2 * r → ‖g x‖ ≤ 2 * r * η) :
    ∀ x ∈ S, ∀ y ∈ S, ‖bump u₀ r x • g x - bump u₀ r y • g y‖ ≤ 3 * η * ‖x - y‖ := by
  intro x hx y hy
  have hφ := abs_bump_sub_le u₀ hr x y
  have hdiff : ∀ z ∈ S, ‖z - u₀‖ < 2 * r →
      |bump u₀ r x - bump u₀ r y| * ‖g z‖ ≤ 2 * η * ‖x - y‖ := fun z hz hzr => by
    calc |bump u₀ r x - bump u₀ r y| * ‖g z‖ ≤ ‖x - y‖ / r * (2 * r * η) :=
          mul_le_mul hφ (hgb z hz hzr) (norm_nonneg _) (by positivity)
      _ = 2 * η * ‖x - y‖ := by field_simp
  have h0 : 0 ≤ η * ‖x - y‖ := by positivity
  by_cases hxr : ‖x - u₀‖ < 2 * r <;> by_cases hyr : ‖y - u₀‖ < 2 * r
  · have e : bump u₀ r x • g x - bump u₀ r y • g y =
        bump u₀ r x • (g x - g y) + (bump u₀ r x - bump u₀ r y) • g y := by
      rw [smul_sub, sub_smul]
      abel
    rw [e]
    calc _ ≤ ‖bump u₀ r x • (g x - g y)‖ + ‖(bump u₀ r x - bump u₀ r y) • g y‖ :=
          norm_add_le _ _
      _ = bump u₀ r x * ‖g x - g y‖ + |bump u₀ r x - bump u₀ r y| * ‖g y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (bump_nonneg _ _ _), Real.norm_eq_abs]
      _ ≤ 1 * (η * ‖x - y‖) + 2 * η * ‖x - y‖ :=
          add_le_add (mul_le_mul (bump_le_one _ _ _) (hgL x hx y hy hxr hyr) (norm_nonneg _)
            zero_le_one) (hdiff y hy hyr)
      _ = 3 * η * ‖x - y‖ := by ring
  · have hy0 : bump u₀ r y = 0 := bump_eq_zero hr (not_lt.1 hyr)
    have e : bump u₀ r x • g x - bump u₀ r y • g y = (bump u₀ r x - bump u₀ r y) • g x := by
      rw [hy0, zero_smul, sub_zero, sub_zero]
    rw [e, norm_smul, Real.norm_eq_abs]
    linarith [hdiff x hx hxr]
  · have hx0 : bump u₀ r x = 0 := bump_eq_zero hr (not_lt.1 hxr)
    have e : bump u₀ r x • g x - bump u₀ r y • g y = (bump u₀ r x - bump u₀ r y) • g y := by
      rw [hx0, zero_smul, zero_sub, zero_sub, neg_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    linarith [hdiff y hy hyr]
  · rw [bump_eq_zero hr (not_lt.1 hxr), bump_eq_zero hr (not_lt.1 hyr), zero_smul, zero_smul,
      sub_zero, norm_zero]
    positivity

end Bump

/-! ### The PL sheet -/

/-- **Secant approximation of a `C¹` sheet.** For a map `F`, `C¹` on `I^p`, two interior points
`u₁ ≠ u₂` and `ε > 0`, some PL map `G` on `I^p` equals the tangent affine map of `F` near `u₁` and
near `u₂`, and `G - F` is `ε`-Lipschitz and `ε`-small on `I^p`. -/
theorem exists_pl_sheet {F : (Fin p → ℝ) → V} (hF : ContDiffOn ℝ 1 F (unitCube p))
    {u₁ u₂ : Fin p → ℝ} (hu₁ : u₁ ∈ interior (unitCube p)) (hu₂ : u₂ ∈ interior (unitCube p))
    (hne : u₁ ≠ u₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (Fin p → ℝ) → V, TauCeti.IsPiecewiseAffineOn G (unitCube p) ∧
      (∀ᶠ u in 𝓝 u₁, G u = tangentAffine (F u₁) (fderivWithin ℝ F (unitCube p) u₁) u₁ u) ∧
      (∀ᶠ u in 𝓝 u₂, G u = tangentAffine (F u₂) (fderivWithin ℝ F (unitCube p) u₂) u₂ u) ∧
      (∀ x ∈ unitCube p, ∀ y ∈ unitCube p, ‖(G x - F x) - (G y - F y)‖ ≤ ε * ‖x - y‖) ∧
      (∀ u ∈ unitCube p, ‖G u - F u‖ ≤ ε) := by
  set S := unitCube p
  set D := fderivWithin ℝ F S
  set C : ℝ := 4 ^ (p + 1) + 2 with hCdef
  have hC : 0 < C := by positivity
  set η₀ := ε / (7 * C + 6) with hη₀def
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨δ, hδ, hflat⟩ := exists_flat_of_contDiffOn hF hη₀
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.isOpen_iff.1 isOpen_interior u₁ hu₁
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.isOpen_iff.1 isOpen_interior u₂ hu₂
  have hd12 : 0 < ‖u₁ - u₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set r := min (min ρ₁ ρ₂) (min (δ / 2) (‖u₁ - u₂‖ / 4)) with hrdef
  have hr : 0 < r := lt_min (lt_min hρ₁ hρ₂) (lt_min (half_pos hδ) (by positivity))
  have hrρ₁ : r ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrρ₂ : r ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrδ : 2 * r ≤ δ := by
    linarith [show r ≤ δ / 2 from (min_le_right _ _).trans (min_le_left _ _)]
  have hr12 : 4 * r ≤ ‖u₁ - u₂‖ := by
    linarith [show r ≤ ‖u₁ - u₂‖ / 4 from (min_le_right _ _).trans (min_le_right _ _)]
  -- the mesh
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4 / r) (2 / δ))
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hm
  have hmne : m ≠ 0 := by rintro rfl; simp at hm0
  have hmr : 1 / (m : ℝ) < r / 4 := by
    rw [div_lt_iff₀ hm0]
    have := (le_max_left _ _).trans_lt hm
    rw [div_lt_iff₀ hr] at this
    linarith
  have hmδ : 2 / (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ hm0]
    have := (le_max_right _ _).trans_lt hm
    rw [div_lt_iff₀ hδ] at this
    linarith
  -- the tangent maps and their differences with `F`
  set u : Fin 2 → Fin p → ℝ := ![u₁, u₂] with hudef
  set A : Fin 2 → (Fin p → ℝ) →ᵃ[ℝ] V := fun i => tangentAffine (F (u i)) (D (u i)) (u i)
    with hAdef
  have huS : ∀ i, u i ∈ S := fun i => by
    fin_cases i
    · exact interior_subset hu₁
    · exact interior_subset hu₂
  have hρ : ∀ i, ball (u i) r ⊆ S := fun i => by
    fin_cases i
    · exact fun x hx => interior_subset (hb₁ (ball_subset_ball hrρ₁ hx))
    · exact fun x hx => interior_subset (hb₂ (ball_subset_ball hrρ₂ hx))
  set g : Fin 2 → (Fin p → ℝ) → V := fun i x => A i x - F x with hgdef
  have hgL : ∀ i, ∀ x ∈ S, ∀ y ∈ S, ‖x - u i‖ < 2 * r → ‖y - u i‖ < 2 * r →
      ‖g i x - g i y‖ ≤ η₀ * ‖x - y‖ := by
    intro i x hx y hy hxr hyr
    have h := hflat (u i) (huS i) x hx y hy (by linarith) (by linarith)
    have e : g i x - g i y = -(F x - F y - D (u i) (x - y)) := by
      simp only [hgdef, hAdef, tangentAffine_apply, map_sub]
      abel
    rw [e, norm_neg]
    exact h
  have hg0 : ∀ i, g i (u i) = 0 := fun i => by simp [hgdef, hAdef]
  have hgb : ∀ i, ∀ x ∈ S, ‖x - u i‖ < 2 * r → ‖g i x‖ ≤ 2 * r * η₀ := by
    intro i x hx hxr
    have h := hgL i x hx (u i) (huS i) hxr (by rw [sub_self, norm_zero]; positivity)
    rw [hg0, sub_zero] at h
    calc ‖g i x‖ ≤ η₀ * ‖x - u i‖ := h
      _ ≤ η₀ * (2 * r) := mul_le_mul_of_nonneg_left hxr.le hη₀.le
      _ = 2 * r * η₀ := by ring
  -- the correction `e` and the map `Fa` made affine near `u₁`, `u₂`
  set e : (Fin p → ℝ) → V := fun x => ∑ i, bump (u i) r x • g i x with hedef
  set Fa : (Fin p → ℝ) → V := fun x => F x + e x with hFadef
  have heL : ∀ x ∈ S, ∀ y ∈ S, ‖e x - e y‖ ≤ 6 * η₀ * ‖x - y‖ := by
    intro x hx y hy
    have hi := fun i => norm_bump_smul_sub_le (u i) hr hη₀.le (hgL i) (hgb i) x hx y hy
    simp only [hedef, Fin.sum_univ_two]
    calc _ = ‖(bump (u 0) r x • g 0 x - bump (u 0) r y • g 0 y) +
          (bump (u 1) r x • g 1 x - bump (u 1) r y • g 1 y)‖ := by abel_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ 3 * η₀ * ‖x - y‖ + 3 * η₀ * ‖x - y‖ := add_le_add (hi 0) (hi 1)
      _ = 6 * η₀ * ‖x - y‖ := by ring
  have hFaflat : ∀ x₀ ∈ S, ∀ x ∈ S, ∀ y ∈ S, ‖x - x₀‖ ≤ 2 / m → ‖y - x₀‖ ≤ 2 / m →
      ‖Fa x - Fa y - D x₀ (x - y)‖ ≤ (7 * η₀) * ‖x - y‖ := by
    intro x₀ hx₀ x hx y hy hxd hyd
    have h1 := hflat x₀ hx₀ x hx y hy (hxd.trans hmδ) (hyd.trans hmδ)
    have h2 := heL x hx y hy
    calc ‖Fa x - Fa y - D x₀ (x - y)‖ = ‖(F x - F y - D x₀ (x - y)) + (e x - e y)‖ := by
          simp only [hFadef]
          abel_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ η₀ * ‖x - y‖ + 6 * η₀ * ‖x - y‖ := add_le_add h1 h2
      _ = 7 * η₀ * ‖x - y‖ := by ring
  -- near `u i`, `Fa` is the tangent map
  have hsep : ∀ i j, i ≠ j → 4 * r ≤ ‖u i - u j‖ := by
    intro i j hji
    fin_cases i <;> fin_cases j
    · exact absurd rfl hji
    · simpa [hudef] using hr12
    · simpa [hudef, norm_sub_rev] using hr12
    · exact absurd rfl hji
  have hFaA : ∀ i, ∀ y, ‖y - u i‖ < r → Fa y = A i y := by
    intro i y hyr
    have h1 : bump (u i) r y = 1 := bump_eq_one hr hyr.le
    have hj : ∀ j, j ≠ i → bump (u j) r y = 0 := by
      intro j hji
      refine bump_eq_zero hr ?_
      have hu := hsep i j (Ne.symm hji)
      have := norm_sub_le (u i - y) (u j - y)
      rw [sub_sub_sub_cancel_right, norm_sub_rev (u i) y, norm_sub_rev (u j) y] at this
      linarith
    simp only [hFadef, hedef, Fin.sum_univ_two]
    fin_cases i
    · have h0 : bump (u 1) r y = 0 := hj 1 (by decide)
      simp only [Fin.zero_eta, Fin.isValue] at h1
      rw [h1, h0, one_smul, zero_smul, add_zero]
      simp [hgdef]
    · have h0 : bump (u 0) r y = 0 := hj 0 (by decide)
      simp only [Fin.mk_one, Fin.isValue] at h1
      rw [h1, h0, one_smul, zero_smul, zero_add]
      simp [hgdef]
  set G := kuhnInterp m Fa with hGdef
  have hGA : ∀ i, ∀ᶠ x in 𝓝 (u i), G x = A i x := by
    intro i
    filter_upwards [ball_mem_nhds (u i) (half_pos hr)] with x hx
    have hxS : x ∈ S := hρ i (ball_subset_ball (by linarith) hx)
    refine kuhnInterp_eq_of_eqOn_affine hmne (A i) hxS fun y _ hyx => hFaA i y ?_
    rw [mem_ball, dist_eq_norm] at hx
    calc ‖y - u i‖ = ‖(y - x) + (x - u i)‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖x - u i‖ := norm_add_le _ _
      _ < r / 4 + r / 2 := add_lt_add (hyx.trans hmr) hx
      _ ≤ r := by linarith
  have hlip : ∀ x ∈ S, ∀ y ∈ S, ‖(G x - F x) - (G y - F y)‖ ≤ ε * ‖x - y‖ := by
    intro x hx y hy
    have h1 := norm_kuhnErr_sub_le hmne D (by positivity : (0 : ℝ) ≤ 7 * η₀) hFaflat hx hy
    have h2 := heL x hx y hy
    calc ‖(G x - F x) - (G y - F y)‖ =
          ‖((kuhnInterp m Fa x - Fa x) - (kuhnInterp m Fa y - Fa y)) + (e x - e y)‖ := by
          simp only [hGdef, hFadef]
          abel_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ (4 ^ (p + 1) + 2) * (7 * η₀) * ‖x - y‖ + 6 * η₀ * ‖x - y‖ := add_le_add h1 h2
      _ = (7 * C + 6) * η₀ * ‖x - y‖ := by rw [hCdef]; ring
      _ = ε * ‖x - y‖ := by
          rw [hη₀def]
          field_simp
  have hG1 : G u₁ - F u₁ = 0 := by
    have := (hGA 0).self_of_nhds
    simp only [hudef, hAdef, Matrix.cons_val_zero] at this
    rw [this, tangentAffine_apply, sub_self, map_zero, add_zero, sub_self]
  refine ⟨G, MW.LinearFrame.isPiecewiseAffineOn_kuhnInterp m Fa S, ?_, ?_, hlip, ?_⟩
  · simpa [hudef, hAdef] using hGA 0
  · simpa [hudef, hAdef] using hGA 1
  · intro x hx
    have h := hlip x hx u₁ (interior_subset hu₁)
    rw [hG1, sub_zero] at h
    calc ‖G x - F x‖ ≤ ε * ‖x - u₁‖ := h
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          (norm_sub_le_one_of_mem_unitCube hx (interior_subset hu₁)) hε.le
      _ = ε := mul_one ε

end TopComb
