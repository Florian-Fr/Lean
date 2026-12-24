module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial homeomorphisms and extension by the identity

* `TopComb.radialHomeomorph`: the homeomorphism `x ↦ c(‖x‖) x` of a finite-dimensional normed space,
  for a positive continuous function `c` such that `t ↦ t c(t)` is strictly increasing and unbounded
  on `[0, ∞)`.
* `TopComb.exists_radial_squeeze`: for `0 < b < R` and `0 < ε < 1` a homeomorphism which is
  multiplication by `ε` on the ball of radius `b` and the identity outside the ball of radius `R`.
* `TopComb.exists_radial_squeeze_rel`: a homeomorphism with compact support which is the identity
  near `0` and carries a given ball into a given smaller one.
* `TopComb.exists_homeomorph_extend`: a homeomorphism with compact support of an open subset of a
  Hausdorff space extends by the identity.
-/

@[expose] public section

open Set Topology Filter Metric

namespace TopComb

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_radial {c : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < c t) (x : E) :
    ‖c ‖x‖ • x‖ = ‖x‖ * c ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (hpos _ (norm_nonneg x)).le, mul_comm]

theorem radial_bijective {c : ℝ → ℝ} (hc : Continuous c) (hpos : ∀ t, 0 ≤ t → 0 < c t)
    (hmono : StrictMonoOn (fun t => t * c t) (Ici 0))
    (htop : Tendsto (fun t => t * c t) atTop atTop) :
    Function.Bijective fun x : E => c ‖x‖ • x := by
  constructor
  · intro x y (hxy : c ‖x‖ • x = c ‖y‖ • y)
    have h1 : ‖x‖ * c ‖x‖ = ‖y‖ * c ‖y‖ := by
      rw [← norm_radial hpos, ← norm_radial hpos, hxy]
    have h2 : ‖x‖ = ‖y‖ := hmono.injOn (norm_nonneg x) (norm_nonneg y) h1
    rw [h2] at hxy
    exact smul_right_injective E (hpos _ (norm_nonneg y)).ne' hxy
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    obtain ⟨t, ht, hty⟩ : ∃ t ∈ Ici (0 : ℝ), t * c t = ‖y‖ :=
      intermediate_value_Ici (continuous_id.mul hc).continuousOn htop (by simp)
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have hn : ‖(t / ‖y‖) • y‖ = t := by
      rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hy']
    refine ⟨(t / ‖y‖) • y, ?_⟩
    simp only [hn]
    rw [smul_smul, mul_div_assoc', mul_comm (c t), hty, div_self hy', one_smul]

/-- A bijective map of a finite-dimensional normed space which has a limit `∞` at infinity is a
homeomorphism. -/
theorem exists_homeomorph_of_tendsto_norm [FiniteDimensional ℝ E] {f : E → E} (hf : Continuous f)
    (hb : Function.Bijective f) (ht : Tendsto (fun x => ‖f x‖) (cocompact E) atTop) :
    ∃ g : E ≃ₜ E, ⇑g = f := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hp : IsProperMap f := isProperMap_iff_tendsto_cocompact.2
    ⟨hf, tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : E) (by simpa using ht)⟩
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf hp.isClosedMap, rfl⟩

/-- **Radial homeomorphisms**: `x ↦ c(‖x‖) x` is a homeomorphism of a finite-dimensional normed
space if `c` is continuous, positive on `[0, ∞)`, and `t ↦ t c(t)` is strictly increasing on
`[0, ∞)` with limit `∞`. -/
theorem exists_radial_homeomorph [FiniteDimensional ℝ E] {c : ℝ → ℝ} (hc : Continuous c)
    (hpos : ∀ t, 0 ≤ t → 0 < c t) (hmono : StrictMonoOn (fun t => t * c t) (Ici 0))
    (htop : Tendsto (fun t => t * c t) atTop atTop) :
    ∃ g : E ≃ₜ E, ∀ x, g x = c ‖x‖ • x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨g, hg⟩ := exists_homeomorph_of_tendsto_norm (f := fun x : E => c ‖x‖ • x)
    ((hc.comp continuous_norm).smul continuous_id) (radial_bijective hc hpos hmono htop) (by
      simp only [norm_radial hpos]
      exact htop.comp tendsto_norm_cocompact_atTop)
  exact ⟨g, fun x => congrFun hg x⟩

/-- **Radial squeezing**: for `0 < b < R` and `0 < ε < 1` there is a homeomorphism which is
multiplication by `ε` on the closed ball of radius `b`, the identity outside the ball of radius `R`,
and does not increase the norm. -/
theorem exists_radial_squeeze [FiniteDimensional ℝ E] {b R ε : ℝ} (hb : 0 < b) (hbR : b < R)
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ g : E ≃ₜ E, (∀ x, ‖x‖ ≤ b → g x = ε • x) ∧ (∀ x, R ≤ ‖x‖ → g x = x) ∧
      ∀ x, ‖g x‖ ≤ ‖x‖ := by
  have hR : 0 < R - b := sub_pos.2 hbR
  let c : ℝ → ℝ := fun t => min 1 (max ε (R * (1 - b / max t b) / (R - b)))
  have hmax (t : ℝ) : 0 < max t b := lt_max_of_lt_right hb
  have hc : Continuous c := by
    refine continuous_const.min (continuous_const.max ?_)
    refine (continuous_const.mul (continuous_const.sub ?_)).div_const _
    exact continuous_const.div (continuous_id.max continuous_const) fun t => (hmax t).ne'
  have hpos (t : ℝ) (_ : 0 ≤ t) : 0 < c t := lt_min one_pos (lt_max_of_lt_left hε)
  have hle (t : ℝ) : c t ≤ 1 := min_le_left _ _
  have hct (t : ℝ) (ht : 0 ≤ t) :
      t * c t = min t (max (ε * t) (R / (R - b) * (t - b))) := by
    rcases ht.eq_or_lt with rfl | ht0
    · rw [zero_mul, mul_zero, zero_sub, max_eq_left, min_self]
      have := mul_pos (div_pos (hb.trans hbR) hR) hb
      linarith
    · change t * min 1 (max ε _) = _
      rw [mul_min_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht, mul_one, mul_comm t ε]
      rcases le_total t b with htb | htb
      · rw [max_eq_right htb, div_self hb.ne', sub_self, mul_zero, zero_div, mul_zero,
          max_eq_left (mul_pos hε ht0).le, max_eq_left]
        have : R / (R - b) * (t - b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_pos (hb.trans hbR) hR).le (by linarith)
        exact this.trans (mul_pos hε ht0).le
      · rw [max_eq_left htb]
        congr 2
        field_simp
  have hmono : StrictMonoOn (fun t => t * c t) (Ici 0) := by
    have h (x y : ℝ) (hxy : x < y) : min x (max (ε * x) (R / (R - b) * (x - b))) <
        min y (max (ε * y) (R / (R - b) * (y - b))) :=
      min_lt_min hxy (max_lt_max (mul_lt_mul_of_pos_left hxy hε)
        (mul_lt_mul_of_pos_left (by linarith) (div_pos (hb.trans hbR) hR)))
    intro x hx y hy hxy
    simp only [hct x hx, hct y hy]
    exact h x y hxy
  have hbig (t : ℝ) (ht : R ≤ t) : c t = 1 := by
    refine min_eq_left (le_max_of_le_right ?_)
    have h0 : 0 < t := hb.trans (hbR.trans_le ht)
    rw [max_eq_left (hbR.le.trans ht), le_div_iff₀ hR, one_mul, mul_sub, mul_one, mul_div_assoc']
    have : R * b / t ≤ b := by
      rw [div_le_iff₀ h0, mul_comm R]
      exact mul_le_mul_of_nonneg_left ht hb.le
    linarith
  have htop : Tendsto (fun t => t * c t) atTop atTop := by
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop R] with t ht
    rw [hbig t ht, mul_one, id]
  obtain ⟨g, hg⟩ := exists_radial_homeomorph (E := E) hc hpos hmono htop
  refine ⟨g, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · have h1 : c ‖x‖ = ε := by
      change min 1 (max ε _) = ε
      rw [max_eq_right hx, div_self hb.ne', sub_self, mul_zero, zero_div, max_eq_left hε.le,
        min_eq_right hε1.le]
    rw [hg, h1]
  · rw [hg, hbig _ hx, one_smul]
  · rw [hg, norm_radial hpos]
    exact mul_le_of_le_one_right (norm_nonneg x) (hle _)

/-- **Squeezing relative to a neighbourhood of the origin**: for `e > 0` and every radius `r` there
is a homeomorphism with compact support which is the identity near `0` and carries the closed ball
of radius `r` into the ball of radius `e`. -/
theorem exists_radial_squeeze_rel [FiniteDimensional ℝ E] {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∃ g : E ≃ₜ E, (∃ d > 0, ∀ x, ‖x‖ ≤ d → g x = x) ∧ (∃ R, ∀ x, R ≤ ‖x‖ → g x = x) ∧
      ∀ x, ‖x‖ ≤ r → ‖g x‖ < e := by
  let b := max r e
  have hb : 0 < b := lt_max_of_lt_right he
  let ε := min (1 / 2) (e / (2 * b))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨g₁, h1, h2, h3⟩ := exists_radial_squeeze (E := E) hb (lt_add_one b) hε hε1
  obtain ⟨g₂, k1, k2, k3⟩ := exists_radial_squeeze (E := E) (b := e / 4) (R := e / 2)
    (by linarith) (by linarith) hε hε1
  have heb : ε * b ≤ e / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le).trans (le_of_eq ?_)
    field_simp
  refine ⟨g₁.trans g₂.symm, ⟨e / 4, by linarith, fun x hx => ?_⟩, ⟨max (b + 1) (e / 2),
    fun x hx => ?_⟩, fun x hx => ?_⟩
  · have hx' : ‖x‖ ≤ b := hx.trans ((by linarith : e / 4 ≤ e).trans (le_max_right _ _))
    rw [Homeomorph.trans_apply, h1 x hx', ← k1 x hx, Homeomorph.symm_apply_apply]
  · rw [Homeomorph.trans_apply, h2 x ((le_max_left _ _).trans hx), Homeomorph.symm_apply_eq,
      k2 x ((le_max_right _ _).trans hx)]
  · have hg : ‖g₁ x‖ ≤ e / 2 := by
      rw [h1 x (hx.trans (le_max_left _ _)), norm_smul, Real.norm_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) hε.le).trans heb
    by_contra! h
    rw [Homeomorph.trans_apply] at h
    have h4 := k2 (g₂.symm (g₁ x)) (by linarith)
    rw [Homeomorph.apply_symm_apply] at h4
    rw [← h4] at h
    linarith

end Radial

/-- **Extension by the identity**: let `φ` be an open embedding of `X` in a Hausdorff space `Y` and
`g` a homeomorphism of `X` which is the identity outside a compact set `K`. Then there is a
homeomorphism of `Y` which is `φ g φ⁻¹` on the image of `φ` and the identity outside `φ(K)`. -/
theorem exists_homeomorph_extend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {φ : X → Y} (hφ : IsOpenEmbedding φ) (g : X ≃ₜ X) {K : Set X} (hK : IsCompact K)
    (hg : ∀ x ∉ K, g x = x) :
    ∃ Θ : Y ≃ₜ Y, (∀ x, Θ (φ x) = φ (g x)) ∧ ∀ y ∉ φ '' K, Θ y = y := by
  have key (g : X ≃ₜ X) (hg : ∀ x ∉ K, g x = x) : ∃ F : Y → Y, Continuous F ∧
      (∀ x, F (φ x) = φ (g x)) ∧ ∀ y ∉ φ '' K, F y = y := by
    let F : Y → Y := Function.extend φ (φ ∘ g) id
    have h1 (x) : F (φ x) = φ (g x) := hφ.injective.extend_apply _ _ x
    have h2 (y) (hy : y ∉ φ '' K) : F y = y := by
      by_cases h : ∃ x, φ x = y
      · obtain ⟨x, rfl⟩ := h
        rw [h1, hg x fun hx => hy (mem_image_of_mem φ hx)]
      · exact Function.extend_apply' _ _ _ h
    refine ⟨F, continuous_iff_continuousAt.2 fun y => ?_, h1, h2⟩
    by_cases h : y ∈ range φ
    · obtain ⟨x, rfl⟩ := h
      rw [hφ.continuousAt_iff.symm]
      exact ((hφ.continuous.comp g.continuous).congr fun x => (h1 x).symm).continuousAt
    · have hy : y ∈ (φ '' K)ᶜ := fun hy => h (image_subset_range _ _ hy)
      refine continuousAt_id.congr ?_
      filter_upwards [(hK.image hφ.continuous).isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact (h2 z hz).symm
  have hg' (x) (hx : x ∉ K) : g.symm x = x := by
    rw [Homeomorph.symm_apply_eq, hg x hx]
  obtain ⟨F, hF, h1, h2⟩ := key g hg
  obtain ⟨F', hF', h1', h2'⟩ := key g.symm hg'
  have hinv (F F' : Y → Y) (g : X ≃ₜ X) (h1 : ∀ x, F (φ x) = φ (g x)) (h2 : ∀ y ∉ φ '' K, F y = y)
      (h1' : ∀ x, F' (φ x) = φ (g.symm x)) (h2' : ∀ y ∉ φ '' K, F' y = y) (y) : F' (F y) = y := by
    by_cases h : y ∈ φ '' K
    · obtain ⟨x, -, rfl⟩ := h
      rw [h1, h1', g.symm_apply_apply]
    · rw [h2 y h, h2' y h]
  exact ⟨⟨⟨F, F', hinv F F' g h1 h2 h1' h2', hinv F' F g.symm h1' h2' h1 h2⟩, hF, hF'⟩, h1, h2⟩

end TopComb
