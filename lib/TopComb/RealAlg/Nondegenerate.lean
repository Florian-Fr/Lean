module

public import TopComb.RealAlg.Bezout
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Nondegenerate zeros of square polynomial systems

`card_le_prod_of_nondegenerate`: a finite set of nondegenerate common zeros of polynomials
`F_v`, `v : τ`, in the variables `τ`, every monomial of `F_v` of weighted degree `< w_v D_v`,
has at most `∏ D_v` elements. Each nondegenerate zero persists for the perturbed system
`F_v + ε X_v ^ D_v` and small `ε ≠ 0` (`eventually_exists_zero_add_smul`, from Mathlib's
`ApproximatesLinearOn`), which has at most `∏ D_v` zeros by the triangular Bézout bound
`card_le_prod_of_lead`.
-/

noncomputable section

open MvPolynomial Finsupp Module Set Metric Filter Topology
open scoped NNReal ContDiff

namespace TopComb.RealAlg

/-- The polynomial map `x ↦ (F_v(x))_v`. -/
def polyMap {τ κ : Type*} (F : κ → MvPolynomial τ ℝ) (x : τ → ℝ) : κ → ℝ :=
  fun v => eval x (F v)

theorem contDiff_polyMap {τ κ : Type*} [Fintype τ] [Fintype κ] (F : κ → MvPolynomial τ ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (polyMap F) :=
  contDiff_pi.2 fun v => (AnalyticOnNhd.eval_mvPolynomial (F v)).contDiff

theorem hasStrictFDerivAt_polyMap {τ κ : Type*} [Fintype τ] [Fintype κ]
    (F : κ → MvPolynomial τ ℝ) (x : τ → ℝ) :
    HasStrictFDerivAt (polyMap F) (fderiv ℝ (polyMap F) x) x :=
  (contDiff_polyMap F (n := 1)).contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero

/-- **Persistence of a nondegenerate zero.** If `f` has an invertible strict derivative at a
zero `a` and `g` is `C¹`, then for every `r > 0` and all `ε` near `0` the map `f + ε g` has a
zero in the closed ball of radius `r` about `a`. -/
theorem eventually_exists_zero_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : E → E} {f' : E ≃L[ℝ] E} {a : E}
    (hf : HasStrictFDerivAt f (f' : E →L[ℝ] E) a) (ha : f a = 0) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ x ∈ closedBall a r, f x + ε • g x = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Eventually.of_forall fun ε => ⟨a, mem_closedBall_self hr.le, Subsingleton.elim _ _⟩
  set N : ℝ≥0 := ‖(f'.symm : E →L[ℝ] E)‖₊
  have hN : 0 < (N : ℝ)⁻¹ := by
    have : (f'.symm : E →L[ℝ] E) ≠ 0 := by
      intro h
      obtain ⟨y, hy⟩ := exists_ne (0 : E)
      exact hy (by simpa using congrArg (fun L : E →L[ℝ] E => f' (L y)) h)
    have : 0 < (N : ℝ) := by simpa [N] using this
    positivity
  obtain ⟨s, has, hs, hfs⟩ := hf.approximates_deriv_on_open_nhds
  obtain ⟨K, t, ht, hgt⟩ := hg.contDiffAt.exists_lipschitzOnWith
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.isOpen_iff.mp hs a has
  obtain ⟨r₂, hr₂, hr₂t⟩ := Metric.mem_nhds_iff.mp ht
  set ρ := min r (min r₁ r₂) / 2
  have hρ : 0 < ρ := by positivity
  have hρr : ρ ≤ r := by
    have := min_le_left r (min r₁ r₂); simp only [ρ]; linarith
  have hball : closedBall a ρ ⊆ s ∩ t := by
    intro x hx
    have hx' : dist x a ≤ ρ := hx
    have h1 : ρ < r₁ := by
      have := (min_le_right r _).trans (min_le_left r₁ r₂); simp only [ρ]; linarith
    have h2 : ρ < r₂ := by
      have := (min_le_right r _).trans (min_le_right r₁ r₂); simp only [ρ]; linarith
    exact ⟨hr₁s (by simpa [Metric.mem_ball] using hx'.trans_lt h1),
      hr₂t (by simpa [Metric.mem_ball] using hx'.trans_lt h2)⟩
  -- the admissible `ε`
  have hpos : 0 < (N : ℝ)⁻¹ / 2 * ρ / (‖g a‖ + K * ρ + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with ε hε
  have hε' : ‖ε‖ * (‖g a‖ + K * ρ + 1) < (N : ℝ)⁻¹ / 2 * ρ := by
    have : ‖ε‖ < (N : ℝ)⁻¹ / 2 * ρ / (‖g a‖ + K * ρ + 1) := by
      simpa [Metric.mem_ball, dist_zero_right] using hε
    rwa [lt_div_iff₀ (by positivity)] at this
  set c : ℝ≥0 := ‖(f'.symm : E →L[ℝ] E)‖₊⁻¹ / 2 + ‖ε‖₊ * K
  have happrox : ApproximatesLinearOn (fun x => f x + ε • g x) (f' : E →L[ℝ] E)
      (closedBall a ρ) c := by
    intro x hx y hy
    have h1 := hfs x (hball hx).1 y (hball hy).1
    have h2 := hgt.norm_sub_le (hball hx).2 (hball hy).2
    calc ‖f x + ε • g x - (f y + ε • g y) - (f' : E →L[ℝ] E) (x - y)‖
        = ‖(f x - f y - (f' : E →L[ℝ] E) (x - y)) + ε • (g x - g y)‖ := by
          congr 1; rw [smul_sub]; abel
      _ ≤ ‖f x - f y - (f' : E →L[ℝ] E) (x - y)‖ + ‖ε‖ * ‖g x - g y‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_smul]
      _ ≤ ((‖(f'.symm : E →L[ℝ] E)‖₊⁻¹ / 2 : ℝ≥0) : ℝ) * ‖x - y‖ + ‖ε‖ * (K * ‖x - y‖) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = c * ‖x - y‖ := by simp only [c]; push_cast; ring
  have hsurj := happrox.surjOn_closedBall_of_nonlinearRightInverse
    f'.toNonlinearRightInverse hρ.le subset_rfl
  have hmem : (0 : E) ∈ closedBall (f a + ε • g a)
      (((f'.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - c) * ρ) := by
    rw [mem_closedBall, dist_comm, dist_zero_right, ha, zero_add, norm_smul]
    have : (f'.toNonlinearRightInverse.nnNorm : ℝ) = N := rfl
    rw [this]
    have hc : (c : ℝ) = (N : ℝ)⁻¹ / 2 + ‖ε‖ * K := by simp [c, N]
    rw [hc]
    have hKρ : 0 ≤ (K : ℝ) * ρ := by positivity
    nlinarith [norm_nonneg ε, norm_nonneg (g a)]
  obtain ⟨x, hx, hx0⟩ := hsurj hmem
  exact ⟨x, closedBall_subset_closedBall hρr hx, hx0⟩

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

omit [DecidableEq τ] in
/-- Points of a finite set have disjoint balls of a common positive radius. -/
theorem exists_pos_lt_dist (Z : Finset (τ → ℝ)) :
    ∃ r > 0, ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 2 * r < dist z z' := by
  set P := ((Z ×ˢ Z).filter fun p => p.1 ≠ p.2).image fun p => dist p.1 p.2
  rcases P.eq_empty_or_nonempty with hP | hP
  · refine ⟨1, one_pos, fun z hz z' hz' hne => ?_⟩
    have : dist z z' ∈ P := Finset.mem_image.mpr ⟨(z, z'), by simp [hz, hz', hne], rfl⟩
    simp [hP] at this
  · have hmin : 0 < P.min' hP := by
      obtain ⟨⟨z, z'⟩, hp, he⟩ := Finset.mem_image.mp (P.min'_mem hP)
      rw [← he]
      exact dist_pos.mpr (Finset.mem_filter.mp hp).2
    refine ⟨P.min' hP / 4, by positivity, fun z hz z' hz' hne => ?_⟩
    have : P.min' hP ≤ dist z z' :=
      P.min'_le _ (Finset.mem_image.mpr ⟨(z, z'), by simp [hz, hz', hne], rfl⟩)
    linarith

/-- **Nondegenerate zeros of a square polynomial system.** If every monomial of `F_v` has
weighted degree `< w_v D_v`, a finite set of common zeros of the `F_v` at which the derivative
of `x ↦ (F_v(x))_v` is onto has at most `∏ D_v` elements. -/
theorem card_le_prod_of_nondegenerate (w D : τ → ℕ) (F : τ → MvPolynomial τ ℝ)
    (hF : ∀ v, ∀ μ ∈ (F v).support, weight w μ < w v * D v) (Z : Finset (τ → ℝ))
    (hZ : ∀ z ∈ Z, polyMap F z = 0 ∧ Function.Surjective (fderiv ℝ (polyMap F) z)) :
    Z.card ≤ ∏ v, D v := by
  obtain ⟨r, hr, hrZ⟩ := exists_pos_lt_dist Z
  set g : (τ → ℝ) → τ → ℝ := fun x v => x v ^ D v
  have hg : ContDiff ℝ 1 g := contDiff_pi.2 fun v => ((contDiff_pi.1 contDiff_id) v).pow _
  have hev : ∀ z ∈ Z, ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ x ∈ closedBall z r, polyMap F x + ε • g x = 0 := by
    intro z hz
    obtain ⟨h0, hsurj⟩ := hZ z hz
    have hbij : Function.Bijective (fderiv ℝ (polyMap F) z) :=
      ⟨(LinearMap.injective_iff_surjective (f := (fderiv ℝ (polyMap F) z).toLinearMap)).mpr
        hsurj, hsurj⟩
    set e : (τ → ℝ) ≃L[ℝ] (τ → ℝ) :=
      (LinearEquiv.ofBijective (fderiv ℝ (polyMap F) z).toLinearMap hbij).toContinuousLinearEquiv
    have he : (e : (τ → ℝ) →L[ℝ] (τ → ℝ)) = fderiv ℝ (polyMap F) z := by ext x; rfl
    exact eventually_exists_zero_add_smul (he ▸ hasStrictFDerivAt_polyMap F z) h0 hg hr
  have hall : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      (∀ z ∈ Z, ∃ x ∈ closedBall z r, polyMap F x + ε • g x = 0) ∧ ε ∈ ({0}ᶜ : Set ℝ) :=
    (((Filter.eventually_all_finset Z).mpr hev).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨ε, hε, hε0⟩ := hall.exists
  choose! x hxball hx0 using hε
  -- the zeros of the perturbed system
  have hinj : Set.InjOn x Z := by
    intro z hz z' hz' hzz
    by_contra hne
    have h1 := hxball z hz
    have h2 := hxball z' hz'
    rw [mem_closedBall] at h1 h2
    have := hrZ z hz z' hz' hne
    have := dist_triangle_right z z' (x z)
    rw [hzz] at h1 this
    linarith [dist_comm z (x z'), dist_comm z' (x z')]
  have hcard := Finset.card_image_of_injOn hinj
  rw [← hcard]
  refine card_le_prod_of_lead w D (fun _ => ε) (fun _ => hε0) F hF _ fun y hy v => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  have := congrFun (hx0 z hz) v
  simp only [polyMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g] at this
  linarith

end TopComb.RealAlg
