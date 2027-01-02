import SphericalRips.RipsS2TypesPair
import SphericalRips.RipsMWStep

/-!
# Diameter minimizers among pair-covering tuples are stationary

Manuscript, proof of Lemma `lem:firstoccur`: "The labeled `k`-tuples with this property and
diameter at most `t` form a compact set [...]. Choose one of minimal diameter `D`. The property is
open, so the minimizer is a local minimum of the diameter and therefore stationary, and all its
points are compatible with its stressed support."

The diameter of a unit tuple is `arccos` of its minimal pair inner product `minIn`, so minimizing
the diameter is maximizing `minIn`.

* `exists_stress_of_localMax_minIn`: a unit tuple whose `minIn < 1` is a local maximum of `minIn`
  among unit tuples carries a nonzero stress at its own diameter. Otherwise the Gordan alternative
  (`exists_ascent_of_not_stressed`) gives a tangent variation raising every tight pair inner
  product to first order, and the normalized step `nrm (xᵢ + s vᵢ)` raises `minIn` for small
  `s > 0` (`step_pair_estimate`).
* `exists_max_minIn`: on a nonempty closed set of unit tuples `minIn` attains its maximum.
* `exists_stress_of_isMax_nhds`: a maximizer of `minIn` over `{cos t ≤ minIn} ∩ Q`, where `Q` is a
  neighbourhood of it, carries a nonzero stress.
* `isClosed_sublevel_of_locallyConstant`: if `Q` is locally constant at every unit tuple with
  `cos t ≤ minIn`, then `{cos t ≤ minIn} ∩ Q` is closed.
* `pairCovLab_mem_nhds`: in the band, the pair-covered tuples form a neighbourhood of each of
  their elements.
-/

noncomputable section

open Finset Real Topology Filter
open scoped RealInnerProductSpace

namespace SphericalRips.Law

section LocalMax

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- The normalized step `s ↦ nrm (xᵢ + s vᵢ)`. -/
def stepCurve (x v : ι → Eu m) (s : ℝ) : ι → Eu m := fun i => nrm (x i + s • v i)

omit [Fintype ι] in
theorem stepCurve_zero {x : ι → Eu m} (hx : IsUnit x) (v : ι → Eu m) : stepCurve x v 0 = x := by
  funext i; simp [stepCurve, nrm_of_norm_eq_one (hx i)]

omit [Fintype ι] in
theorem stepCurve_isUnit {x v : ι → Eu m} (hx : IsUnit x) (hv : ∀ i, ⟪v i, x i⟫ = 0) (s : ℝ) :
    IsUnit (stepCurve x v s) := fun i => norm_nrm (add_tangent_ne_zero (hx i) (hv i) s)

omit [Fintype ι] in
theorem continuous_stepCurve {x v : ι → Eu m} (hx : IsUnit x) (hv : ∀ i, ⟪v i, x i⟫ = 0) :
    Continuous (stepCurve x v) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun s : ℝ => x i + s • v i := by fun_prop
  have h2 : ∀ s : ℝ, ‖x i + s • v i‖ ≠ 0 := fun s =>
    norm_ne_zero_iff.mpr (add_tangent_ne_zero (hx i) (hv i) s)
  exact (h1.norm.inv₀ h2).smul h1

/-- **A local maximum of `minIn` is stationary** (manuscript, proof of Lemma `lem:firstoccur`):
a unit tuple with `minIn x < 1` that is a local maximum of `minIn` among unit tuples carries a
nonzero equilibrium stress at its own minimal inner product. -/
theorem exists_stress_of_localMax_minIn {x : ι → Eu m} (hx : IsUnit x) (hc : minIn x < 1)
    (hloc : ∀ᶠ y in 𝓝 x, IsUnit y → minIn y ≤ minIn x) :
    ∃ w, IsStress x (-minIn x) w ∧ w ≠ 0 := by
  by_contra hno
  push Not at hno
  set c := minIn x with hcdef
  obtain ⟨v, hv, hasc⟩ := exists_ascent_of_not_stressed hx (c := c) hno
  -- every pair inner product of the step exceeds `c` for small `s > 0`
  have hpair : ∀ i j, ∀ᶠ s in 𝓝[>] (0 : ℝ), c < ⟪stepCurve x v s i, stepCurve x v s j⟫ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine Eventually.of_forall fun s => ?_
      rw [real_inner_self_eq_norm_sq, stepCurve_isUnit hx hv s i, one_pow]; exact hc
    rcases (minIn_le_inner x i j).lt_or_eq with hlt | heq
    · -- a pair that is not tight stays above `c` by continuity
      have hcont : Continuous fun s => ⟪stepCurve x v s i, stepCurve x v s j⟫ :=
        ((continuous_apply i).comp (continuous_stepCurve hx hv)).inner
          ((continuous_apply j).comp (continuous_stepCurve hx hv))
      have h0 : c < ⟪stepCurve x v 0 i, stepCurve x v 0 j⟫ := by
        rw [stepCurve_zero hx]; exact hlt
      exact nhdsWithin_le_nhds ((hcont.tendsto 0).eventually (lt_mem_nhds h0))
    · -- a tight pair rises to first order
      have hσ : 0 < pairVar x v i j := hasc i j hij heq.symm
      set M := ‖v i‖ + ‖v j‖ + 1 with hM
      have hM1 : 1 ≤ M := by simp only [hM]; linarith [norm_nonneg (v i), norm_nonneg (v j)]
      set t₀ := min (1 / M) (pairVar x v i j / (8 * M ^ 2)) with ht₀
      have ht₀ : 0 < t₀ := lt_min (by positivity) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT ht₀] with s hs
      obtain ⟨hs0, hs1⟩ := hs
      have hsM : s * M ≤ 1 := by
        have := hs1.le.trans (min_le_left _ _)
        rw [le_div_iff₀ (by linarith)] at this; linarith
      have hsσ : 8 * s * M ^ 2 ≤ pairVar x v i j := by
        have := hs1.le.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at this; linarith
      have hub : ‖v i‖ ≤ M := by simp only [hM]; linarith [norm_nonneg (v j)]
      have hwb : ‖v j‖ ≤ M := by simp only [hM]; linarith [norm_nonneg (v i)]
      have := (step_pair_estimate (hx i) (hx j) (hv i) (hv j) hs0.le hsM hub hwb).2
        (pairVar x v i j) le_rfl hsσ
      have hpos : 0 < s * pairVar x v i j / 8 := by positivity
      change c < ⟪nrm (x i + s • v i), nrm (x j + s • v j)⟫
      rw [← heq] at this
      linarith
  have hall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j, c < ⟪stepCurve x v s i, stepCurve x v s j⟫ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hpair i j
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), minIn (stepCurve x v s) ≤ c := by
    have ht : Tendsto (stepCurve x v) (𝓝 0) (𝓝 x) := by
      have := (continuous_stepCurve hx hv).tendsto 0
      rwa [stepCurve_zero hx] at this
    exact nhdsWithin_le_nhds ((ht.eventually hloc).mono fun s hs => hs (stepCurve_isUnit hx hv s))
  obtain ⟨s, hs1, hs2⟩ := (hall.and hnear).exists
  rcases (minIn_le_one (stepCurve x v s)).lt_or_eq with hlt | heq
  · obtain ⟨i, j, hij⟩ := exists_inner_eq_minIn hlt
    have := hs1 i j; rw [hij] at this; linarith
  · rw [heq] at hs2; linarith

end LocalMax

/-! ## Maximizers over closed sublevels -/

section Max

variable {ι : Type*} [Fintype ι] {m : ℕ}

omit [Fintype ι] in
theorem isClosed_minIn_ge [Fintype ι] (c : ℝ) :
    IsClosed {y : ι → Eu m | IsUnit y ∧ c ≤ minIn y} :=
  isClosed_isUnit.inter (isClosed_le continuous_const continuous_minIn)

/-- `minIn` attains its maximum on a nonempty closed set of unit tuples. -/
theorem exists_max_minIn {K : Set (ι → Eu m)} (hK : IsClosed K) (hunit : ∀ y ∈ K, IsUnit y)
    (hne : K.Nonempty) : ∃ x ∈ K, ∀ y ∈ K, minIn y ≤ minIn x := by
  have hb : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → Eu m)) (r := 1)).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_one_of_isUnit (hunit y hy)
  have hcpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK hb
  obtain ⟨x, hx, hmax⟩ := hcpt.exists_isMaxOn hne continuous_minIn.continuousOn
  exact ⟨x, hx, fun y hy => hmax hy⟩

/-- If a property `Q` of tuples is locally constant at every unit tuple with `cos t ≤ minIn`, the
set of such tuples with property `Q` is closed. -/
theorem isClosed_sublevel_of_locallyConstant {c : ℝ} {Q : Set (ι → Eu m)}
    (hQ : ∀ z, IsUnit z → c ≤ minIn z → ∀ᶠ y in 𝓝 z, (y ∈ Q ↔ z ∈ Q)) :
    IsClosed ({y : ι → Eu m | IsUnit y ∧ c ≤ minIn y} ∩ Q) := by
  refine closure_subset_iff_isClosed.mp fun z hz => ?_
  have hz1 : z ∈ {y : ι → Eu m | IsUnit y ∧ c ≤ minIn y} :=
    (isClosed_minIn_ge c).closure_subset (closure_mono Set.inter_subset_left hz)
  refine ⟨hz1, ?_⟩
  obtain ⟨y, hyK, hy⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
    (hQ z hz1.1 hz1.2)).exists
  exact hy.mp hyK.2

/-- **A maximizer of `minIn` on a sublevel intersected with a neighbourhood is stationary.** -/
theorem exists_stress_of_isMax_nhds {c : ℝ} {Q : Set (ι → Eu m)} {x : ι → Eu m}
    (hx : IsUnit x) (hxc : c ≤ minIn x) (hQ : Q ∈ 𝓝 x) (hlt : minIn x < 1)
    (hmax : ∀ y, IsUnit y → c ≤ minIn y → y ∈ Q → minIn y ≤ minIn x) :
    ∃ w, IsStress x (-minIn x) w ∧ w ≠ 0 := by
  refine exists_stress_of_localMax_minIn hx hlt ?_
  filter_upwards [hQ] with y hy hyu
  by_cases hyc : c ≤ minIn y
  · exact hmax y hyu hyc hy
  · push Not at hyc; linarith

end Max

/-! ## Pair-covered tuples -/

section PairCov

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- In the band, pair-covering of all labels is locally constant. -/
theorem eventually_pairCovLab_iff {x : ι → Eu m} (hN : NoSmall x univ) :
    ∀ᶠ y in 𝓝 x, (PairCovLab y univ ↔ PairCovLab x univ) := by
  filter_upwards [eventually_posBases_eq hN] with y hy
  exact pairCovLab_congr hy univ

/-- In the band, the pair-covered tuples form a neighbourhood of each of their elements. -/
theorem pairCovLab_mem_nhds {x : ι → Eu m} (hN : NoSmall x univ) (hx : PairCovLab x univ) :
    {y | PairCovLab y univ} ∈ 𝓝 x := by
  filter_upwards [eventually_pairCovLab_iff hN] with y hy
  exact hy.mpr hx

/-- Pair-covered tuples are injective. -/
theorem PairCovLab.injective {x : ι → Eu m} (h : PairCovLab x univ) : Function.Injective x :=
  fun i j hij => h.injOn (mem_coe.mpr (mem_univ i)) (mem_coe.mpr (mem_univ j)) hij

end PairCov

end SphericalRips.Law
