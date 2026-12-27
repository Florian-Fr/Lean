module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# The maximum principle for products of real powers of absolute values

For holomorphic functions `f j` and exponents `u j ≥ 0` the function `z ↦ ∏ j, ‖f j z‖ ^ u j`
satisfies the maximum principle, although the product of the powers `f j ^ u j` has in general no
holomorphic branch on the whole domain.

* `TopComb.PolynomialPlanks.eventually_prod_rpow_norm_eq_of_isLocalMax`: at a local maximum with a
  positive value the function is locally constant.
* `TopComb.PolynomialPlanks.prod_rpow_norm_le_of_forall_mem_frontier`: a bound on the frontier of a
  bounded set holds on its closure.

Near a point `c` where the function is positive it is, up to a constant, the absolute value of the
holomorphic function `z ↦ ∏ j, (f j z / f j c) ^ u j`. For the global statement take, among the
points of the closure where the maximum is attained, one of largest norm; if it were an interior
point, then the function would be constant near it, and there would be a point of larger norm.
-/

open Metric Set Filter Topology Bornology

namespace TopComb.PolynomialPlanks

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `z ↦ ∏ j, ‖f j z‖ ^ u j`, with `f j` holomorphic near `c` and real exponents `u j`, has a
local maximum at `c` and is positive there, then it is constant near `c`. -/
theorem eventually_prod_rpow_norm_eq_of_isLocalMax {f : κ → E → ℂ} {u : κ → ℝ} {c : E}
    (hd : ∀ j, ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ (f j) z)
    (hc : IsLocalMax (fun z => ∏ j, ‖f j z‖ ^ u j) c) (hpos : 0 < ∏ j, ‖f j c‖ ^ u j) :
    ∀ᶠ z in 𝓝 c, ∏ j, ‖f j z‖ ^ u j = ∏ j, ‖f j c‖ ^ u j := by
  classical
  have h0 : ∀ j, u j = 0 ∨ f j c ≠ 0 := by
    intro j
    by_contra! h
    refine hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    rw [h.2, norm_zero, Real.zero_rpow h.1]
  set h : E → ℂ := fun z => ∏ j, (f j z / f j c) ^ ((u j : ℝ) : ℂ) with hh
  have hnorm : ∀ z, ∏ j, ‖f j z‖ ^ u j = ‖h z‖ * ∏ j, ‖f j c‖ ^ u j := by
    intro z
    rw [hh, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases h0 j with hj | hj
    · simp [hj]
    · rw [Complex.norm_cpow_real, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
        div_mul_cancel₀]
      exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hj) _).ne'
  have hdiff : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ h z := by
    have hj : ∀ j, ∀ᶠ z in 𝓝 c,
        DifferentiableAt ℂ (fun z => (f j z / f j c) ^ ((u j : ℝ) : ℂ)) z := by
      intro j
      rcases h0 j with hj | hj
      · simp [hj]
      · have hcont : ContinuousAt (fun z => f j z / f j c) c :=
          ((hd j).self_of_nhds.continuousAt).div_const _
        have hs : ∀ᶠ z in 𝓝 c, f j z / f j c ∈ Complex.slitPlane := by
          refine hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
          rw [div_self hj]
          exact Complex.one_mem_slitPlane
        filter_upwards [hs, hd j] with z hz hz'
        have hq : DifferentiableAt ℂ (fun z => f j z / f j c) z := by
          simp only [div_eq_mul_inv]
          exact hz'.mul_const _
        exact hq.cpow_const hz
    filter_upwards [eventually_all.2 hj] with z hz
    exact (HasFDerivAt.finsetProd fun j _ => (hz j).hasFDerivAt).differentiableAt
  have hmax : IsLocalMax (norm ∘ h) c := by
    filter_upwards [hc] with z hz
    have hz' : ‖h z‖ * ∏ j, ‖f j c‖ ^ u j ≤ ‖h c‖ * ∏ j, ‖f j c‖ ^ u j := by
      rw [← hnorm z, ← hnorm c]
      exact hz
    exact le_of_mul_le_mul_right hz' hpos
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax hdiff hmax] with z hz
  have hz' : ‖h z‖ = ‖h c‖ := hz
  rw [hnorm z, hz', ← hnorm c]

/-- **Maximum principle for products of real powers.** Let `U` be a bounded set in a nontrivial
finite dimensional complex normed space and let the functions `f j` be holomorphic on `U` and
continuous on the closure of `U`. If `∏ j, ‖f j z‖ ^ u j ≤ C`, where `u j ≥ 0`, holds on the
frontier of `U`, then it holds on the closure of `U`. -/
theorem prod_rpow_norm_le_of_forall_mem_frontier [Nontrivial E] [FiniteDimensional ℂ E]
    {f : κ → E → ℂ} {u : κ → ℝ} {U : Set E} {C : ℝ} (hU : IsBounded U) (hu : ∀ j, 0 ≤ u j)
    (hd : ∀ j, DiffContOnCl ℂ (f j) U) (hC : ∀ z ∈ frontier U, ∏ j, ‖f j z‖ ^ u j ≤ C)
    {z : E} (hz : z ∈ closure U) : ∏ j, ‖f j z‖ ^ u j ≤ C := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  set G : E → ℝ := fun z => ∏ j, ‖f j z‖ ^ u j with hG
  have hK : IsCompact (closure U) := hU.isCompact_closure
  have hcont : ContinuousOn G (closure U) :=
    continuousOn_finsetProd _ fun j _ =>
      (hd j).continuousOn.norm.rpow_const fun _ _ => Or.inr (hu j)
  obtain ⟨a, ha, hamax⟩ := hK.exists_isMaxOn ⟨z, hz⟩ hcont
  have hM : IsCompact (closure U ∩ G ⁻¹' {G a}) :=
    hK.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton)
      inter_subset_left
  obtain ⟨b, ⟨hb, hbG⟩, hbmax⟩ := hM.exists_isMaxOn ⟨a, ha, rfl⟩ continuous_norm.continuousOn
  rw [mem_preimage, mem_singleton_iff] at hbG
  have hle : ∀ y ∈ closure U, G y ≤ G b := fun y hy => hbG ▸ hamax hy
  obtain ⟨y₀, hy₀⟩ : (frontier U).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, frontier_eq_empty_iff, not_or]
    refine ⟨fun h => ?_, fun h => NormedSpace.unbounded_univ ℂ E (h ▸ hU)⟩
    simp [h] at hz
  have hC0 : 0 ≤ C :=
    (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _).trans (hC y₀ hy₀)
  refine (hle z hz).trans ?_
  by_cases hbf : b ∈ frontier U
  · exact hC b hbf
  rcases le_or_gt (G b) 0 with h0 | hpos
  · exact h0.trans hC0
  exfalso
  have hbU : interior U ∈ 𝓝 b := by
    refine isOpen_interior.mem_nhds ?_
    by_contra h
    exact hbf ⟨hb, h⟩
  have hconst : ∀ᶠ y in 𝓝 b, G y = G b := by
    refine eventually_prod_rpow_norm_eq_of_isLocalMax (fun j => ?_) ?_ hpos
    · filter_upwards [hbU] with y hy
      exact (hd j).differentiableOn.differentiableAt (mem_interior_iff_mem_nhds.1 hy)
    · filter_upwards [hbU] with y hy
      exact hle y (subset_closure (interior_subset hy))
  have hlocal : IsLocalMax (norm : E → ℝ) b := by
    filter_upwards [hconst, hbU] with y hy hyU
    exact hbmax ⟨subset_closure (interior_subset hyU), hy.trans hbG⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hlocal
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  by_cases hb0 : b = 0
  · obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt ℂ (div_pos hε (norm_pos_iff.2 hv))
    have h1 : dist (c • v) b < ε := by
      rw [hb0, dist_zero_right, norm_smul]
      exact (lt_div_iff₀ (norm_pos_iff.2 hv)).1 hc1
    have h2 := hball h1
    rw [hb0, norm_zero, norm_smul] at h2
    exact absurd h2 (not_le.2 (mul_pos hc0 (norm_pos_iff.2 hv)))
  · have hbn := norm_pos_iff.2 hb0
    set s : ℝ := ε / (2 * ‖b‖) with hs
    have hs0 : 0 < s := by positivity
    have h1 : dist (((1 + s : ℝ) : ℂ) • b) b < ε := by
      have : ((1 + s : ℝ) : ℂ) • b - b = (s : ℂ) • b := by
        push_cast; module
      rw [dist_eq_norm, this, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hs]
      field_simp
      linarith
    have h2 := hball h1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    nlinarith [mul_pos hs0 hbn]

end TopComb.PolynomialPlanks
