module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# The comparison theorem of Sturm and the equation of Riccati

The equation `g'' = -K g` with a function `K` describes the length of normal Jacobi fields on a
surface with Gaussian curvature `K`. Two solutions are compared for two functions `K₀ ≤ K₁`: larger
curvature gives smaller solutions. The function with the smaller curvature may have values in an
inner product space `F`; then `K₀` is a bound for the quadratic form, `-⟪y'', y⟫ ≤ K₀ ‖y‖ ^ 2`.

The proof does not need that the solution for `K₀` is positive. If `u = g' / g` for the solution `g`
for `K₁`, then `‖y‖ ^ 2 * u - ⟪y', y⟫` has the derivative
`(K₀ - K₁) ‖y‖ ^ 2 - ‖y' - u • y‖ ^ 2 ≤ 0`, and it tends to zero at the common zero of `y` and `g`.
The same computation proves the theorem of Rauch for operators; it is stated for an arbitrary
function `u` with a Riccati inequality in `mul_norm_sq_le_inner_of_riccati`.

## Main results

* `SturmData.monotoneOn_norm_div`, `SturmData.mul_le_mul_norm`: `‖y‖ / g` is increasing, and
  `‖y' a‖ g ≤ g' a ‖y‖`.
* `pos_of_sturm`, `le_of_sturm`, `div_le_div_of_sturm`: the same for two real functions, with the
  consequence that the solution for the smaller curvature is positive as long as the other is.
* `exists_eq_zero_of_sturm`: the solution for the larger curvature has its first zero not later.
* `hasDerivAt_neg_logDeriv`, `riccati_le_of_le_left`, `riccati_le_of_le_right`: the equation
  `u' = u ^ 2 + K` for `u = -g' / g`, and the comparison of its solutions to both sides of the
  initial parameter.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace TopComb.CurvatureComparison

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : ℝ}

/-! ### Two lemmas on functions of one variable -/

/-- If `N D' ≤ N' D` with `D > 0`, then `N / D` is increasing. -/
theorem monotoneOn_div_of_mul_deriv_le {N N' D D' : ℝ → ℝ}
    (hN : ∀ t ∈ Ioo a b, HasDerivAt N (N' t) t) (hD : ∀ t ∈ Ioo a b, HasDerivAt D (D' t) t)
    (hD0 : ∀ t ∈ Ioo a b, 0 < D t) (h : ∀ t ∈ Ioo a b, N t * D' t ≤ N' t * D t) :
    MonotoneOn (fun t => N t / D t) (Ioo a b) := by
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun t => N t / D t)
      ((N' t * D t - N t * D' t) / D t ^ 2) t := fun t ht =>
    (hN t ht).div (hD t ht) (hD0 t ht).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (f' := fun t => (N' t * D t - N t * D' t) / D t ^ 2) ?_ ?_ <;> rw [interior_Ioo]
  · exact fun t ht => (hd t ht).hasDerivWithinAt
  · exact fun t ht => div_nonneg (sub_nonneg.2 (h t ht)) (sq_nonneg _)

/-- **The comparison lemma for a Riccati inequality.** Let `y` be a function on `(a, b)` with values
in an inner product space and `u` a real function with `(u' + u ^ 2) ‖y‖ ^ 2 ≤ ⟪y'', y⟫`. If
`u ‖y‖ ^ 2 - ⟪y', y⟫` has arbitrarily small values, or negative values, near `a`, then
`u ‖y‖ ^ 2 ≤ ⟪y', y⟫` on `(a, b)`. -/
theorem mul_norm_sq_le_inner_of_riccati {y y' y'' : ℝ → F} {u u' : ℝ → ℝ}
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t) (hy' : ∀ t ∈ Ioo a b, HasDerivAt y' (y'' t) t)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (h : ∀ t ∈ Ioo a b, (u' t + u t ^ 2) * ‖y t‖ ^ 2 ≤ ⟪y'' t, y t⟫_ℝ)
    (ha : ∀ ε > 0, ∃ᶠ t in 𝓝[>] a, u t * ‖y t‖ ^ 2 - ⟪y' t, y t⟫_ℝ ≤ ε) :
    ∀ t ∈ Ioo a b, u t * ‖y t‖ ^ 2 ≤ ⟪y' t, y t⟫_ℝ := by
  set φ : ℝ → ℝ := fun t => u t * ‖y t‖ ^ 2 - ⟪y' t, y t⟫_ℝ
  have hd : ∀ t ∈ Ioo a b, HasDerivAt φ (u' t * ‖y t‖ ^ 2 + u t * (2 * ⟪y t, y' t⟫_ℝ) -
      (⟪y' t, y' t⟫_ℝ + ⟪y'' t, y t⟫_ℝ)) t := fun t ht =>
    ((hu t ht).mul (hy t ht).norm_sq).sub ((hy' t ht).inner ℝ (hy t ht))
  have hanti : AntitoneOn φ (Ioo a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (f' := fun t => u' t * ‖y t‖ ^ 2 + u t * (2 * ⟪y t, y' t⟫_ℝ) -
        (⟪y' t, y' t⟫_ℝ + ⟪y'' t, y t⟫_ℝ)) ?_ ?_ <;> rw [interior_Ioo]
    · exact fun t ht => (hd t ht).hasDerivWithinAt
    · intro t ht
      -- The derivative is at most `-‖y' - u • y‖ ^ 2`.
      have h1 : 0 ≤ ‖y' t - u t • y t‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs] at h1
      have h2 := h t ht
      rw [real_inner_self_eq_norm_sq, real_inner_comm (y' t) (y t)]
      linarith
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs, hst⟩ := ((ha ε hε).and_eventually (Ioo_mem_nhdsGT ht.1)).exists
  have h1 : φ t ≤ φ s := hanti ⟨hst.1, hst.2.trans ht.2⟩ ht hst.2.le
  have h2 : φ t ≤ ε := h1.trans hs
  simp only [φ] at h2
  linarith

/-! ### The comparison theorem of Sturm -/

/-- The data of the comparison theorem of Sturm on `[a, b]`: a function `y` with values in an inner
product space and `-⟪y'', y⟫ ≤ K₀ ‖y‖ ^ 2`, a real function `g`, positive in `(a, b)`, with
`g'' ≤ -K₁ g`, where `K₀ ≤ K₁`, and the initial values `y a = 0`, `g a = 0`, `g' a > 0`. Both
hypotheses on the second derivatives hold with equality for solutions of `y'' = -K₀ y` and
`g'' = -K₁ g`. -/
structure SturmData (y y' y'' : ℝ → F) (g g' g'' K₀ K₁ : ℝ → ℝ) (a b : ℝ) : Prop where
  deriv_left : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t
  deriv_deriv_left : ∀ t ∈ Icc a b, HasDerivWithinAt y' (y'' t) (Icc a b) t
  deriv_right : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t
  deriv_deriv_right : ∀ t ∈ Icc a b, HasDerivWithinAt g' (g'' t) (Icc a b) t
  left_le : ∀ t ∈ Ioo a b, -(K₀ t * ‖y t‖ ^ 2) ≤ ⟪y'' t, y t⟫_ℝ
  le_right : ∀ t ∈ Ioo a b, g'' t ≤ -(K₁ t * g t)
  curvature_le : ∀ t ∈ Ioo a b, K₀ t ≤ K₁ t
  pos : ∀ t ∈ Ioo a b, 0 < g t
  left_zero : y a = 0
  right_zero : g a = 0
  right_deriv_pos : 0 < g' a

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem hasDerivAt_of_Icc {f f' : ℝ → G}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) :
    ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := fun t ht =>
  (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- For `y a = 0` the quotient `(t - a)⁻¹ • y t` tends to `y' a`. -/
theorem tendsto_inv_smul_of_hasDerivWithinAt {y : ℝ → G} {v : G} (hab : a < b) (h0 : y a = 0)
    (hy : HasDerivWithinAt y v (Icc a b) a) :
    Tendsto (fun t => (t - a)⁻¹ • y t) (𝓝[>] a) (𝓝 v) := by
  have h1 : HasDerivWithinAt y v (Ioi a) a :=
    (hy.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)).mono Ioi_subset_Ici_self
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 h1
  refine h2.congr fun t => ?_
  rw [slope_def_module, h0, sub_zero]

end

namespace SturmData

variable {y y' y'' : ℝ → F} {g g' g'' K₀ K₁ : ℝ → ℝ}

/-- The logarithmic derivatives are ordered: `‖y‖ ^ 2 * g' ≤ ⟪y', y⟫ * g`. -/
theorem norm_sq_mul_le (h : SturmData y y' y'' g g' g'' K₀ K₁ a b) :
    ∀ t ∈ Ioo a b, ‖y t‖ ^ 2 * g' t ≤ ⟪y' t, y t⟫_ℝ * g t := by
  have hy := hasDerivAt_of_Icc h.deriv_left
  have hy' := hasDerivAt_of_Icc h.deriv_deriv_left
  have hg := hasDerivAt_of_Icc h.deriv_right
  have hg' := hasDerivAt_of_Icc h.deriv_deriv_right
  intro t ht
  have hab : a < b := ht.1.trans ht.2
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have key := mul_norm_sq_le_inner_of_riccati (u := fun t => g' t / g t)
    (u' := fun t => (g'' t * g t - g' t * g' t) / g t ^ 2) hy hy'
    (fun s hs => (hg' s hs).div (hg s hs) (h.pos s hs).ne') (fun s hs => ?_) (fun ε hε => ?_) t ht
  · have h1 := mul_le_mul_of_nonneg_right key (h.pos t ht).le
    have h2 : g' t / g t * ‖y t‖ ^ 2 * g t = ‖y t‖ ^ 2 * g' t := by
      field_simp [(h.pos t ht).ne']
    rwa [h2] at h1
  · have h0 := h.pos s hs
    refine le_trans ?_ (h.left_le s hs)
    have h1 : (g'' s * g s - g' s * g' s) / g s ^ 2 + (g' s / g s) ^ 2 = g'' s / g s := by
      field_simp
      ring
    have h2 : g'' s / g s ≤ -K₀ s := by
      rw [div_le_iff₀ h0]
      nlinarith [h.le_right s hs, h.curvature_le s hs]
    rw [h1, ← neg_mul]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  · -- `‖y‖ ^ 2 / g` tends to zero at `a`.
    have hy1 := (tendsto_inv_smul_of_hasDerivWithinAt hab h.left_zero (h.deriv_left a haI)).norm
    have hg1 := tendsto_inv_smul_of_hasDerivWithinAt hab h.right_zero (h.deriv_right a haI)
    have hIoi : 𝓝[>] a ≤ 𝓝[Icc a b] a := nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
    have hy0 : Tendsto y (𝓝[>] a) (𝓝 0) := by
      have := (h.deriv_left a haI).continuousWithinAt.tendsto.mono_left hIoi
      rwa [h.left_zero] at this
    have hy2 : Tendsto y' (𝓝[>] a) (𝓝 (y' a)) :=
      (h.deriv_deriv_left a haI).continuousWithinAt.tendsto.mono_left hIoi
    have hg2 : Tendsto g' (𝓝[>] a) (𝓝 (g' a)) :=
      (h.deriv_deriv_right a haI).continuousWithinAt.tendsto.mono_left hIoi
    have h1 : Tendsto (fun t => g' t / ((t - a)⁻¹ • g t) * (‖(t - a)⁻¹ • y t‖ * ‖y t‖) -
        ⟪y' t, y t⟫_ℝ) (𝓝[>] a) (𝓝 0) := by
      have := ((hg2.div hg1 h.right_deriv_pos.ne').mul (hy1.mul hy0.norm)).sub (hy2.inner hy0)
      simpa using this
    refine Eventually.frequently ?_
    filter_upwards [h1.eventually (gt_mem_nhds hε), Ioo_mem_nhdsGT hab] with s hs hsab
    refine (le_of_eq ?_).trans hs.le
    have h2 : 0 < s - a := sub_pos.2 hsab.1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h2, smul_eq_mul]
    field_simp [h2.ne', (h.pos s hsab).ne']

/-- **The comparison theorem of Sturm**, quotients: `‖y‖ / g` is increasing, where `y` belongs to
the smaller curvature. -/
theorem monotoneOn_norm_div (h : SturmData y y' y'' g g' g'' K₀ K₁ a b) :
    MonotoneOn (fun t => ‖y t‖ / g t) (Ioo a b) := by
  have hy := hasDerivAt_of_Icc h.deriv_left
  have hg := hasDerivAt_of_Icc h.deriv_right
  have h1 : MonotoneOn (fun t => ‖y t‖ ^ 2 / g t ^ 2) (Ioo a b) := by
    refine monotoneOn_div_of_mul_deriv_le (fun t ht => (hy t ht).norm_sq)
      (fun t ht => (hg t ht).pow 2) (fun t ht => pow_pos (h.pos t ht) 2) fun t ht => ?_
    have h2 := mul_le_mul_of_nonneg_right (h.norm_sq_mul_le t ht) (h.pos t ht).le
    rw [real_inner_comm]
    push_cast
    nlinarith
  intro s hs t ht hst
  have h2 := h1 hs ht hst
  simp only [← div_pow] at h2
  exact le_of_sq_le_sq h2 (div_nonneg (norm_nonneg _) (h.pos t ht).le)

/-- **The comparison theorem of Sturm**: `‖y' a‖ g ≤ g' a ‖y‖` on `[a, b]`, where `y` belongs to the
smaller curvature. -/
theorem mul_le_mul_norm (h : SturmData y y' y'' g g' g'' K₀ K₁ a b) :
    ∀ t ∈ Icc a b, ‖y' a‖ * g t ≤ g' a * ‖y t‖ := by
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with hab | hab
  · obtain rfl : t = a := le_antisymm (ht.2.trans hab.symm.le) ht.1
    simp [h.left_zero, h.right_zero]
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hy1 := (tendsto_inv_smul_of_hasDerivWithinAt hab h.left_zero (h.deriv_left a haI)).norm
  have hg1 := tendsto_inv_smul_of_hasDerivWithinAt hab h.right_zero (h.deriv_right a haI)
  have hlim := hy1.div hg1 h.right_deriv_pos.ne'
  have key : ∀ t ∈ Ioo a b, ‖y' a‖ * g t ≤ g' a * ‖y t‖ := by
    intro t ht
    have h1 : ‖y' a‖ / g' a ≤ ‖y t‖ / g t := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have h2 : 0 < s - a := sub_pos.2 hs.1
      refine (le_of_eq ?_).trans (h.monotoneOn_norm_div ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le)
      simp only [Pi.div_apply]
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h2, smul_eq_mul,
        mul_div_mul_left _ _ (inv_ne_zero h2.ne')]
    rw [div_le_div_iff₀ h.right_deriv_pos (h.pos t ht)] at h1
    linarith
  have hcy : ContinuousOn y (Icc a b) := fun t ht => (h.deriv_left t ht).continuousWithinAt
  have hcg : ContinuousOn g (Icc a b) := fun t ht => (h.deriv_right t ht).continuousWithinAt
  rw [← closure_Ioo hab.ne] at ht hcy hcg
  exact le_on_closure key (continuousOn_const.mul hcg) (continuousOn_const.mul hcy.norm) ht

end SturmData

section Real

variable {f f' f'' g g' g'' K₀ K₁ : ℝ → ℝ}

/-- The solution for the smaller curvature is positive as long as the solution for the larger
curvature is. -/
theorem pos_of_sturm (h : SturmData f f' f'' g g' g'' K₀ K₁ a b) (h0 : 0 < f' a) :
    ∀ t ∈ Ioo a b, 0 < f t := by
  intro t ht
  have hab : a < b := ht.1.trans ht.2
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hne : ∀ s ∈ Ioo a b, f s ≠ 0 := by
    intro s hs h1
    have h2 := h.mul_le_mul_norm s (Ioo_subset_Icc_self hs)
    rw [h1, norm_zero, mul_zero] at h2
    exact h2.not_gt (mul_pos (norm_pos_iff.2 h0.ne') (h.pos s hs))
  -- `f` is positive near `a`.
  have h1 := tendsto_inv_smul_of_hasDerivWithinAt hab h.left_zero (h.deriv_left a haI)
  obtain ⟨s, hs, hst⟩ := ((h1.eventually (lt_mem_nhds h0)).and (Ioo_mem_nhdsGT ht.1)).exists
  have hs0 : 0 < f s := by
    rw [smul_eq_mul] at hs
    exact pos_of_mul_pos_right hs (inv_nonneg.2 (sub_pos.2 hst.1).le)
  by_contra! hneg
  have hc : ContinuousOn f (Icc s t) := fun r hr =>
    ((h.deriv_left r ⟨hst.1.le.trans hr.1, hr.2.trans ht.2.le⟩).continuousWithinAt).mono
      (Icc_subset_Icc hst.1.le ht.2.le)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hst.2.le hc ⟨hneg, hs0.le⟩
  exact hne r ⟨hst.1.trans_le hr.1, hr.2.trans_lt ht.2⟩ hr0

/-- **The comparison theorem of Sturm.** Let `f'' = -K₀ f` and `g'' = -K₁ g` on `[a, b]` with
`K₀ ≤ K₁`, `f a = g a = 0` and `f' a = g' a > 0`, and let `g` be positive in `(a, b)`. Then `g ≤ f`
on `[a, b]`. -/
theorem le_of_sturm (h : SturmData f f' f'' g g' g'' K₀ K₁ a b) (h0 : f' a = g' a) :
    ∀ t ∈ Icc a b, g t ≤ f t := by
  have hpos : 0 < f' a := h0 ▸ h.right_deriv_pos
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with hab | hab
  · obtain rfl : t = a := le_antisymm (ht.2.trans hab.symm.le) ht.1
    rw [h.left_zero, h.right_zero]
  have key : ∀ t ∈ Ioo a b, g t ≤ f t := by
    intro t ht
    have h1 := h.mul_le_mul_norm t (Ioo_subset_Icc_self ht)
    rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (pos_of_sturm h hpos t ht).le, h0] at h1
    exact le_of_mul_le_mul_left h1 h.right_deriv_pos
  have hcf : ContinuousOn f (Icc a b) := fun t ht => (h.deriv_left t ht).continuousWithinAt
  have hcg : ContinuousOn g (Icc a b) := fun t ht => (h.deriv_right t ht).continuousWithinAt
  rw [← closure_Ioo hab.ne] at ht hcf hcg
  exact le_on_closure key hcg hcf ht

/-- The logarithmic derivatives in the comparison theorem of Sturm: `g' / g ≤ f' / f`. -/
theorem div_le_div_of_sturm (h : SturmData f f' f'' g g' g'' K₀ K₁ a b) (h0 : 0 < f' a) :
    ∀ t ∈ Ioo a b, g' t / g t ≤ f' t / f t := by
  intro t ht
  have hf := pos_of_sturm h h0 t ht
  have h1 := h.norm_sq_mul_le t ht
  rw [Real.norm_eq_abs, sq_abs, real_inner_eq_re_inner, RCLike.inner_apply] at h1
  simp only [conj_trivial, RCLike.re_to_real] at h1
  rw [div_le_div_iff₀ (h.pos t ht) hf]
  exact le_of_mul_le_mul_left (by linarith) hf

/-- **Zeros in the comparison theorem of Sturm.** Let `f'' = -K₀ f`, `g'' = -K₁ g` on `[a, b]` with
`K₀ ≤ K₁`, `f a = g a = 0`, `f' a > 0` and `g' a > 0`. If `f b = 0` and `a < b`, then `g` has a zero
in `(a, b]`: the first zero for the larger curvature is not later than the first zero for the
smaller curvature. -/
theorem exists_eq_zero_of_sturm (hab : a < b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f' (-(K₀ t * f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hg' : ∀ t ∈ Icc a b, HasDerivWithinAt g' (-(K₁ t * g t)) (Icc a b) t)
    (hK : ∀ t ∈ Ioo a b, K₀ t ≤ K₁ t) (hfa : f a = 0) (hga : g a = 0) (hf0 : 0 < f' a)
    (hg0 : 0 < g' a) (hfb : f b = 0) : ∃ t ∈ Ioc a b, g t = 0 := by
  by_contra! hne
  have hcg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousWithinAt
  have hpos : ∀ t ∈ Ioc a b, 0 < g t := by
    intro t ht
    have h1 := tendsto_inv_smul_of_hasDerivWithinAt hab hga (hg a (left_mem_Icc.2 hab.le))
    obtain ⟨s, hs, hst⟩ := ((h1.eventually (lt_mem_nhds hg0)).and (Ioo_mem_nhdsGT ht.1)).exists
    have hs0 : 0 < g s := by
      rw [smul_eq_mul] at hs
      exact pos_of_mul_pos_right hs (inv_nonneg.2 (sub_pos.2 hst.1).le)
    by_contra! hneg
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hst.2.le
      (hcg.mono (Icc_subset_Icc hst.1.le ht.2)) ⟨hneg, hs0.le⟩
    exact hne r ⟨hst.1.trans_le hr.1, hr.2.trans ht.2⟩ hr0
  have h : SturmData f f' (fun t => -(K₀ t * f t)) g g' (fun t => -(K₁ t * g t)) K₀ K₁ a b :=
    { deriv_left := hf
      deriv_deriv_left := hf'
      deriv_right := hg
      deriv_deriv_right := hg'
      left_le := fun t _ => by
        rw [real_inner_eq_re_inner, RCLike.inner_apply, Real.norm_eq_abs, sq_abs]
        simp only [conj_trivial, RCLike.re_to_real]
        exact le_of_eq (by ring)
      le_right := fun t _ => le_rfl
      curvature_le := hK
      pos := fun t ht => hpos t (Ioo_subset_Ioc_self ht)
      left_zero := hfa
      right_zero := hga
      right_deriv_pos := hg0 }
  have h1 := h.mul_le_mul_norm b (right_mem_Icc.2 hab.le)
  rw [hfb, norm_zero, mul_zero] at h1
  exact h1.not_gt (mul_pos (norm_pos_iff.2 hf0.ne') (hpos b (right_mem_Ioc.2 hab)))

end Real

/-! ### The equation of Riccati -/

section Riccati

variable {g g' u u' v v' K L : ℝ → ℝ} {t : ℝ}

/-- **The equation of Riccati**: if `g'' = -K g` and `g ≠ 0`, then `u = -g' / g` satisfies
`u' = u ^ 2 + K`. -/
theorem hasDerivAt_neg_logDeriv (hg : HasDerivAt g (g' t) t)
    (hg' : HasDerivAt g' (-(K t * g t)) t) (h0 : g t ≠ 0) :
    HasDerivAt (fun s => -(g' s / g s)) ((-(g' t / g t)) ^ 2 + K t) t := by
  refine (hg'.div hg h0).neg.congr_deriv ?_
  field_simp
  ring

private theorem riccati_aux (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hv' : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t) (huK : ∀ t ∈ Ioo a b, u t ^ 2 + K t ≤ u' t)
    (hvL : ∀ t ∈ Ioo a b, v' t ≤ v t ^ 2 + L t) (hLK : ∀ t ∈ Ioo a b, L t ≤ K t) :
    (u a - v a) * Real.exp (-(∫ t in a..b, -(u t + v t))) ≤ u b - v b := by
  have hq : ContinuousOn (fun t => -(u t + v t)) (Icc a b) := (hu.add hv).neg
  refine TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab (hu.sub hv)
    (hq.mono Ioo_subset_Icc_self) (hq.intervalIntegrable_of_Icc hab)
    (fun t ht => (hu' t ht).sub (hv' t ht)) fun t ht => ?_
  simp only [Pi.sub_apply]
  nlinarith [huK t ht, hvL t ht, hLK t ht]

/-- **Comparison for the equation of Riccati, to the right.** Let `u' = u ^ 2 + K` and
`v' = v ^ 2 + L` on `[a, b]` with `L ≤ K` (or with the inequalities `≥` and `≤`). If `v a ≤ u a`,
then `v ≤ u` on `[a, b]`. -/
theorem riccati_le_of_le_left (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) (hv' : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (huK : ∀ t ∈ Ioo a b, u t ^ 2 + K t ≤ u' t) (hvL : ∀ t ∈ Ioo a b, v' t ≤ v t ^ 2 + L t)
    (hLK : ∀ t ∈ Ioo a b, L t ≤ K t) (ha : v a ≤ u a) : ∀ t ∈ Icc a b, v t ≤ u t := by
  intro t ht
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have h1 := riccati_aux ht.1 (hu.mono (Icc_subset_Icc_right ht.2))
    (hv.mono (Icc_subset_Icc_right ht.2)) (fun s hs => hu' s (hsub hs))
    (fun s hs => hv' s (hsub hs)) (fun s hs => huK s (hsub hs)) (fun s hs => hvL s (hsub hs))
    fun s hs => hLK s (hsub hs)
  exact sub_nonneg.1 ((mul_nonneg (sub_nonneg.2 ha) (Real.exp_pos _).le).trans h1)

/-- **Comparison for the equation of Riccati, to the left.** Let `u' = u ^ 2 + K` and
`v' = v ^ 2 + L` on `[a, b]` with `L ≤ K` (or with the inequalities `≥` and `≤`). If `u b ≤ v b`,
then `u ≤ v` on `[a, b]`: before the initial parameter the larger curvature gives the smaller
solution. -/
theorem riccati_le_of_le_right (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) (hv' : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (huK : ∀ t ∈ Ioo a b, u t ^ 2 + K t ≤ u' t) (hvL : ∀ t ∈ Ioo a b, v' t ≤ v t ^ 2 + L t)
    (hLK : ∀ t ∈ Ioo a b, L t ≤ K t) (hb : u b ≤ v b) : ∀ t ∈ Icc a b, u t ≤ v t := by
  intro t ht
  have hsub : Ioo t b ⊆ Ioo a b := Ioo_subset_Ioo_left ht.1
  have h1 := riccati_aux ht.2 (hu.mono (Icc_subset_Icc_left ht.1))
    (hv.mono (Icc_subset_Icc_left ht.1)) (fun s hs => hu' s (hsub hs))
    (fun s hs => hv' s (hsub hs)) (fun s hs => huK s (hsub hs)) (fun s hs => hvL s (hsub hs))
    fun s hs => hLK s (hsub hs)
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_left (h1.trans (sub_nonpos.2 hb)) (Real.exp_pos _))

end Riccati

end TopComb.CurvatureComparison
