module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# The push map `Ψ`

Let `V` be a real inner-product space with a linear map `J` such that `⟪J y, y⟫ = 0` and
`‖J y‖ = ‖y‖`, and let `pt : ι → V` be finitely many unit vectors, pairwise at distance `≥ 2δ`,
with `0 < δ < 1`. Each point carries a flag `tw`. With `s = ‖x‖`, `x̂ = x / s`, put

`Ψ(x) = x − ∑ᵢ ([tw i] 2 χ(s) μ(‖x̂ − yᵢ‖) ⟪x, J yᵢ⟫ J yᵢ + κ(s) ρ(‖x̂ − yᵢ‖) yᵢ)`.

Here `ρ = 1` on `[0, δ/4]` and `0` beyond `δ/2`; `μ = 1` on `[0, δ/2]` and `0` beyond `δ`;
`χ = 0` on `[0, 1/2]` and `1` on `[1, ∞)`; `κ(s) = 4 max(s - 1, 0)`.

* `continuous_psi`;
* `psi_eq_zero_iff`: the zeros are `0` and `(4/3) yᵢ`.

This replaces the degree step of [AKS, Prop. 3.3], which pushes an orbit through the origin. Here
each pushed point `yᵢ` becomes a zero `(4/3) yᵢ` of `Ψ`, and the flag `tw` adds the term in `J yᵢ`,
which reverses the local sign of that zero (`PushDegree.lean`).
-/

noncomputable section

open Finset Metric

namespace AdmissiblePrescribable.AKS

/-- Clamp to `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

theorem clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp01_of_le_zero {t : ℝ} (h : t ≤ 0) : clamp01 t = 0 :=
  max_eq_left (min_le_of_right_le h)

theorem clamp01_of_one_le {t : ℝ} (h : 1 ≤ t) : clamp01 t = 1 := by
  simp [clamp01, min_eq_left h]

theorem clamp01_pos {t : ℝ} (h : 0 < clamp01 t) : 0 < t := by
  by_contra h'
  rw [clamp01_of_le_zero (not_lt.1 h')] at h
  exact lt_irrefl _ h

theorem clamp01_eq_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right h1, max_eq_right h0]

/-- `ρ`: `1` on `[0, δ/4]`, `0` beyond `δ/2`. -/
def bumpR (δ d : ℝ) : ℝ := clamp01 (2 - 4 * d / δ)

/-- `μ`: `1` on `[0, δ/2]`, `0` beyond `δ`. -/
def bumpM (δ d : ℝ) : ℝ := clamp01 (2 - 2 * d / δ)

/-- `χ`: `0` on `[0, 1/2]`, `1` on `[1, ∞)`. -/
def cutX (s : ℝ) : ℝ := clamp01 (2 * s - 1)

/-- `κ(s) = 4 max(s - 1, 0)`. -/
def kap (s : ℝ) : ℝ := 4 * max (s - 1) 0

theorem continuous_bumpR (δ : ℝ) : Continuous (bumpR δ) :=
  continuous_clamp01.comp (continuous_const.sub ((continuous_const.mul continuous_id).div_const _))

theorem continuous_bumpM (δ : ℝ) : Continuous (bumpM δ) :=
  continuous_clamp01.comp (continuous_const.sub ((continuous_const.mul continuous_id).div_const _))

theorem continuous_cutX : Continuous cutX :=
  continuous_clamp01.comp ((continuous_const.mul continuous_id).sub continuous_const)

theorem continuous_kap : Continuous kap :=
  continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)

theorem bumpR_eq_one {δ d : ℝ} (hδ : 0 < δ) (hd : d ≤ δ / 4) : bumpR δ d = 1 := by
  refine clamp01_of_one_le ?_
  have : 4 * d / δ ≤ 1 := by rw [div_le_one hδ]; linarith
  linarith

theorem bumpR_eq_zero {δ d : ℝ} (hδ : 0 < δ) (hd : δ / 2 ≤ d) : bumpR δ d = 0 := by
  refine clamp01_of_le_zero ?_
  have : 2 ≤ 4 * d / δ := by rw [le_div_iff₀ hδ]; linarith
  linarith

theorem bumpM_eq_one {δ d : ℝ} (hδ : 0 < δ) (hd : d ≤ δ / 2) : bumpM δ d = 1 := by
  refine clamp01_of_one_le ?_
  have : 2 * d / δ ≤ 1 := by rw [div_le_one hδ]; linarith
  linarith

theorem bumpM_eq_zero {δ d : ℝ} (hδ : 0 < δ) (hd : δ ≤ d) : bumpM δ d = 0 := by
  refine clamp01_of_le_zero ?_
  have : 2 ≤ 2 * d / δ := by rw [le_div_iff₀ hδ]; linarith
  linarith

theorem bumpR_lt {δ d : ℝ} (hδ : 0 < δ) (h : 0 < bumpR δ d) : d < δ / 2 := by
  by_contra h'
  rw [bumpR_eq_zero hδ (not_lt.1 h')] at h
  exact lt_irrefl _ h

theorem cutX_eq_zero {s : ℝ} (hs : s ≤ 1 / 2) : cutX s = 0 := clamp01_of_le_zero (by linarith)

theorem cutX_eq_one {s : ℝ} (hs : 1 ≤ s) : cutX s = 1 := clamp01_of_one_le (by linarith)

theorem kap_eq_zero {s : ℝ} (hs : s ≤ 1) : kap s = 0 := by
  simp [kap, max_eq_right (by linarith : s - 1 ≤ 0)]

theorem kap_of_one_le {s : ℝ} (hs : 1 ≤ s) : kap s = 4 * (s - 1) := by
  simp [kap, max_eq_left (by linarith : 0 ≤ s - 1)]

theorem kap_nonneg (s : ℝ) : 0 ≤ kap s := by
  unfold kap; positivity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The term of one point `y` with flag `tw`. -/
def pushTerm (J : V →L[ℝ] V) (δ : ℝ) (y : V) (tw : Bool) (x : V) : V :=
  (if tw then (2 * cutX ‖x‖ * bumpM δ ‖‖x‖⁻¹ • x - y‖ * ⟪x, J y⟫) • J y else 0) +
    (kap ‖x‖ * bumpR δ ‖‖x‖⁻¹ • x - y‖) • y

/-- `Ψ(x) = x − ∑ᵢ pushTerm(yᵢ, twᵢ, x)`. -/
def psi {ι : Type*} [Fintype ι] (J : V →L[ℝ] V) (δ : ℝ) (pt : ι → V) (tw : ι → Bool)
    (x : V) : V :=
  x - ∑ i, pushTerm J δ (pt i) (tw i) x

theorem pushTerm_of_norm_lt (J : V →L[ℝ] V) (δ : ℝ) (y : V) (tw : Bool) {x : V}
    (hx : ‖x‖ ≤ 1 / 2) : pushTerm J δ y tw x = 0 := by
  have h1 : cutX ‖x‖ = 0 := cutX_eq_zero hx
  have h2 : kap ‖x‖ = 0 := kap_eq_zero (by linarith)
  simp [pushTerm, h1, h2]

theorem continuous_pushTerm (J : V →L[ℝ] V) (δ : ℝ) (y : V) (tw : Bool) :
    Continuous (pushTerm J δ y tw) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have : pushTerm J δ y tw =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : V) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      rw [mem_ball_zero_iff] at hz
      exact pushTerm_of_norm_lt J δ y tw hz.le
    rw [continuousAt_congr this]
    exact continuousAt_const
  · have hn : ContinuousAt (fun z : V => ‖z‖⁻¹ • z) x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id
    have hd : ContinuousAt (fun z : V => ‖‖z‖⁻¹ • z - y‖) x :=
      (hn.sub continuousAt_const).norm
    unfold pushTerm
    refine ContinuousAt.add ?_ ?_
    · cases tw
      · exact continuousAt_const
      · simp only [ite_true]
        refine ContinuousAt.smul ?_ continuousAt_const
        refine ((continuousAt_const.mul (continuous_cutX.continuousAt.comp
          continuous_norm.continuousAt)).mul ((continuous_bumpM δ).continuousAt.comp hd)).mul ?_
        exact (continuous_id.inner continuous_const).continuousAt
    · exact ((continuous_kap.continuousAt.comp continuous_norm.continuousAt).mul
        ((continuous_bumpR δ).continuousAt.comp hd)).smul continuousAt_const

theorem continuous_psi {ι : Type*} [Fintype ι] (J : V →L[ℝ] V) (δ : ℝ) (pt : ι → V)
    (tw : ι → Bool) : Continuous (psi J δ pt tw) :=
  continuous_id.sub (continuous_finsetSum _ fun i _ => continuous_pushTerm J δ (pt i) (tw i))

/-! ## Zeros -/

/-- The hypotheses on the data. -/
structure PushHyp {ι : Type*} (J : V →L[ℝ] V) (δ : ℝ) (pt : ι → V) : Prop where
  inner_J_self : ∀ y, ⟪J y, y⟫ = 0
  norm_J : ∀ y, ‖J y‖ = ‖y‖
  norm_pt : ∀ i, ‖pt i‖ = 1
  delta_pos : 0 < δ
  delta_lt : δ < 1
  sep : ∀ i j, i ≠ j → 2 * δ ≤ ‖pt i - pt j‖

namespace PushHyp

variable {ι : Type*} {J : V →L[ℝ] V} {δ : ℝ} {pt : ι → V} {tw : ι → Bool}

theorem inner_self_J (h : PushHyp J δ pt) (y : V) : ⟪y, J y⟫ = 0 := by
  rw [real_inner_comm]; exact h.inner_J_self y

/-- A unit vector `u` within `δ` of `pt i` is at distance `≥ δ` from every other point. -/
theorem far_of_near (h : PushHyp J δ pt) {u : V} {i : ι} (hu : ‖u - pt i‖ < δ) (j : ι)
    (hji : j ≠ i) : δ ≤ ‖u - pt j‖ := by
  have h1 := h.sep j i hji
  have h2 : ‖pt j - pt i‖ ≤ ‖u - pt j‖ + ‖u - pt i‖ := by
    calc ‖pt j - pt i‖ = ‖(u - pt i) - (u - pt j)‖ := by congr 1; abel
      _ ≤ ‖u - pt i‖ + ‖u - pt j‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

theorem pushTerm_far (h : PushHyp J δ pt) (y : V) (tw : Bool) {x : V}
    (hx : δ ≤ ‖‖x‖⁻¹ • x - y‖) : pushTerm J δ y tw x = 0 := by
  have h1 : bumpM δ ‖‖x‖⁻¹ • x - y‖ = 0 := bumpM_eq_zero h.delta_pos hx
  have h2 : bumpR δ ‖‖x‖⁻¹ • x - y‖ = 0 := bumpR_eq_zero h.delta_pos (by linarith [h.delta_pos])
  simp [pushTerm, h1, h2]

/-- Near `pt i` only the term of `i` survives. -/
theorem psi_eq_of_near [Fintype ι] (h : PushHyp J δ pt) {x : V} {i : ι}
    (hx : ‖‖x‖⁻¹ • x - pt i‖ < δ) :
    psi J δ pt tw x = x - pushTerm J δ (pt i) (tw i) x := by
  unfold psi
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    exact h.pushTerm_far _ _ (h.far_of_near hx j hj)
  · simp

/-- Away from all points, `Ψ = id`. -/
theorem psi_eq_of_far [Fintype ι] (h : PushHyp J δ pt) {x : V} (hx : ∀ i, δ ≤ ‖‖x‖⁻¹ • x - pt i‖) :
    psi J δ pt tw x = x := by
  unfold psi
  rw [Finset.sum_eq_zero fun i _ => h.pushTerm_far _ _ (hx i), sub_zero]

theorem norm_J_sub (h : PushHyp J δ pt) (i : ι) (c : ℝ) (hc : c = 1 ∨ c = -1) :
    ‖c • J (pt i) - pt i‖ = Real.sqrt 2 := by
  have hJ := h.norm_J (pt i)
  have hn := h.norm_pt i
  rw [← Real.sqrt_sq (norm_nonneg _), @norm_sub_sq_real, norm_smul, inner_smul_left,
    h.inner_J_self, hJ, hn]
  rcases hc with rfl | rfl <;> norm_num

/-- **The zero set.** `Ψ x = 0` iff `x = 0` or `x = (4/3) • pt i`. -/
theorem psi_eq_zero_iff [Fintype ι] (h : PushHyp J δ pt) (x : V) :
    psi J δ pt tw x = 0 ↔ x = 0 ∨ ∃ i, x = (4 / 3 : ℝ) • pt i := by
  constructor
  · intro hz
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    by_cases hnear : ∃ i, ‖‖x‖⁻¹ • x - pt i‖ < δ
    · obtain ⟨i, hi⟩ := hnear
      refine ⟨i, ?_⟩
      rw [h.psi_eq_of_near hi, sub_eq_zero] at hz
      set y := pt i
      set m := bumpM δ ‖‖x‖⁻¹ • x - y‖ with hmdef
      set ρ := bumpR δ ‖‖x‖⁻¹ • x - y‖ with hρdef
      have hy : ‖y‖ = 1 := h.norm_pt i
      have hJJ : ⟪J y, J y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_J, hy]; norm_num
      set a : ℝ := if tw i then 2 * cutX ‖x‖ * m * ⟪x, J y⟫ else 0 with ha
      set c : ℝ := kap ‖x‖ * ρ with hcdef
      have hx : x = a • J y + c • y := by
        refine hz.trans ?_
        unfold pushTerm
        by_cases ht : tw i <;> simp [ha, ht, hmdef, hρdef, hcdef]
      have hxJ : ⟪x, J y⟫ = a := by
        have e : ⟪x, J y⟫ = ⟪a • J y + c • y, J y⟫ := by rw [← hx]
        rw [e, inner_add_left, inner_smul_left, inner_smul_left, hJJ, h.inner_self_J]
        simp
      by_cases hc : ⟪x, J y⟫ = 0
      · have ha0 : a = 0 := by rw [← hxJ, hc]
        rw [ha0, zero_smul, zero_add] at hx
        have hpos : 0 < c := by
          rcases lt_trichotomy c 0 with hl | he | hg
          · exact absurd hl (not_lt.2 (mul_nonneg (kap_nonneg _) (clamp01_nonneg _)))
          · rw [he, zero_smul] at hx; exact absurd hx hx0
          · exact hg
        have hnx : ‖x‖ = c := by
          rw [hx, norm_smul, hy, mul_one, Real.norm_of_nonneg hpos.le]
        have hxhat : ‖x‖⁻¹ • x = y := by
          rw [hnx]
          rw [hx]
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        have hρ : ρ = 1 := by
          rw [hρdef, hxhat, sub_self, norm_zero]
          exact bumpR_eq_one h.delta_pos (by linarith [h.delta_pos])
        have hck : c = kap ‖x‖ := by rw [hcdef, hρ, mul_one]
        have h1 : 1 ≤ ‖x‖ := by
          by_contra h'
          rw [kap_eq_zero (not_le.1 h').le] at hck
          linarith
        rw [kap_of_one_le h1] at hck
        have h43 : c = 4 / 3 := by linarith
        rw [hx, h43]
      · exfalso
        have htw : tw i = true := by
          by_contra hf
          rw [Bool.not_eq_true] at hf
          have : a = 0 := by rw [ha, hf]; simp
          exact hc (hxJ.trans this)
        have hcm : 2 * cutX ‖x‖ * m = 1 := by
          have e : a = 2 * cutX ‖x‖ * m * ⟪x, J y⟫ := by rw [ha, htw]; simp
          rw [← hxJ] at e
          have e2 : (2 * cutX ‖x‖ * m - 1) * ⟪x, J y⟫ = 0 := by linarith
          rcases mul_eq_zero.1 e2 with h0 | h0
          · linarith
          · exact absurd h0 hc
        have hκρ : c = 0 := by
          by_cases hρ0 : ρ = 0
          · rw [hcdef, hρ0, mul_zero]
          · have hρpos : 0 < ρ := lt_of_le_of_ne (clamp01_nonneg _) (Ne.symm hρ0)
            have hlt := bumpR_lt h.delta_pos hρpos
            have hm1 : m = 1 := by rw [hmdef]; exact bumpM_eq_one h.delta_pos hlt.le
            rw [hm1, mul_one] at hcm
            have hlt1 : ‖x‖ < 1 := by
              by_contra h'
              rw [cutX_eq_one (not_lt.1 h')] at hcm
              norm_num at hcm
            rw [hcdef, kap_eq_zero hlt1.le, zero_mul]
        rw [hκρ, zero_smul, add_zero] at hx
        have ha0 : a ≠ 0 := by rw [← hxJ]; exact hc
        have hnx : ‖x‖ = |a| := by
          rw [hx, norm_smul, h.norm_J, hy, mul_one, Real.norm_eq_abs]
        have hsgn : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ‖x‖⁻¹ • x = e • J y := by
          rcases lt_or_gt_of_ne ha0 with hl | hg
          · refine ⟨-1, Or.inr rfl, ?_⟩
            rw [hnx]; rw [hx]
            rw [smul_smul, abs_of_neg hl]; congr 1; field_simp
          · refine ⟨1, Or.inl rfl, ?_⟩
            rw [hnx]; rw [hx]
            rw [smul_smul, abs_of_pos hg]; congr 1; field_simp
        obtain ⟨e, he, hxe⟩ := hsgn
        rw [hxe, h.norm_J_sub i e he] at hi
        have : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith [h.delta_lt]
    · push Not at hnear
      rw [h.psi_eq_of_far hnear] at hz
      exact absurd hz hx0
  · rintro (rfl | ⟨i, rfl⟩)
    · simp [psi, pushTerm_of_norm_lt J δ _ _ (by simp : ‖(0 : V)‖ ≤ 1 / 2)]
    · have hy : ‖pt i‖ = 1 := h.norm_pt i
      have hn : ‖(4 / 3 : ℝ) • pt i‖ = 4 / 3 := by
        rw [norm_smul, hy]; norm_num
      have hhat : ‖(4 / 3 : ℝ) • pt i‖⁻¹ • (4 / 3 : ℝ) • pt i = pt i := by
        rw [hn, smul_smul]; norm_num
      have hnear : ‖‖(4 / 3 : ℝ) • pt i‖⁻¹ • (4 / 3 : ℝ) • pt i - pt i‖ < δ := by
        rw [hhat, sub_self, norm_zero]; exact h.delta_pos
      rw [h.psi_eq_of_near hnear, sub_eq_zero]
      unfold pushTerm
      rw [hhat, sub_self, norm_zero, bumpR_eq_one h.delta_pos (by linarith [h.delta_pos]), hn,
        kap_of_one_le (by norm_num)]
      have hin : ⟪(4 / 3 : ℝ) • pt i, J (pt i)⟫ = 0 := by
        rw [inner_smul_left, h.inner_self_J]; simp
      split_ifs <;> simp [hin] <;> norm_num

end PushHyp

end AdmissiblePrescribable.AKS
