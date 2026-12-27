module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Convex sets: convergence in measure and convergence in the Hausdorff distance

Let `K` be a compact set in a finite-dimensional Euclidean space, and `μ` a measure with a density,
finite on compact sets. For convex bodies in `K` with interior points the distance `μ (A ∆ B)` and
the Hausdorff distance give the same convergence, provided that `K` is contained in the support of
`μ`. For example, `μ` is the Lebesgue measure, or `K` is the support of `μ`.

* `ConvexConvergence.tendsto_measure_symmDiff`: **convergence of convex bodies in the Hausdorff
  distance implies convergence in measure**;
* `ConvexConvergence.tendsto_hausdorffDist`: **let `A k` and `B` be closed convex subsets of a
  compact set `K` in the support of `μ`, and let `B` have interior points; if `μ (A k ∆ B) → 0`,
  then `A k` converges to `B` in the Hausdorff distance**. No density of `μ` is needed;
* `ConvexConvergence.tendsto_hausdorffDist_of_convex`: the same for convex sets that need not be
  closed, where `μ` has a density and `μ B ≠ 0`;
* `ConvexConvergence.tendsto_convexBody_iff`: both directions for convex bodies;
* `ConvexConvergence.convexBody_eq_of_measure_symmDiff_eq_zero`: two such convex bodies are equal if
  they agree up to a null set.

The proof of the second statement: if `A` contains the ball of radius `2 r` around `z`, and `z`
does not belong to the closed convex set `A'`, then a ball of radius `r` lies in `A \ A'`. The
measures of the balls of radius `r` with centre in `K` are bounded below. So `A k` contains a fixed
ball for large `k`, and by convexity a ball of a fixed radius close to every one of its points,
which has to meet `B`.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77 (arXiv:1202.5504).
* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*
  (arXiv:1804.03057).
-/

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology symmDiff ENNReal RealInnerProductSpace

namespace TopComb.ConvexConvergence

/-! ### Balls of a fixed radius -/

/-- The measures of the balls of a fixed radius around the points of a compact subset of the support
are bounded below by a positive number. -/
theorem exists_le_measure_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {K : Set X} (hK : IsCompact K) (hKμ : K ⊆ μ.support) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ z ∈ K, c ≤ μ (ball z r) := by
  obtain ⟨t, htK, ht, hcov⟩ := hK.finite_cover_balls (half_pos hr)
  refine ⟨ht.toFinset.inf fun x => μ (ball x (r / 2)), ?_, fun z hz => ?_⟩
  · refine (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun x hx => ?_
    exact (Measure.mem_support_iff_forall x).1 (hKμ (htK (ht.mem_toFinset.1 hx))) _
      (ball_mem_nhds x (half_pos hr))
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    refine (Finset.inf_le (ht.mem_toFinset.2 hx)).trans (measure_mono fun y hy => ?_)
    rw [mem_ball] at hy hzx ⊢
    linarith [dist_triangle_right y z x]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point outside a complete convex set touches balls of every radius that do not meet the set,
all in the same direction. -/
theorem exists_forall_disjoint_ball {A : Set E} (hA : Convex ℝ A) (hA' : IsComplete A) {z : E}
    (hz : z ∉ A) : ∃ u : E, ‖u‖ ≤ 1 ∧ ∀ r : ℝ, Disjoint (ball (z + r • u) r) A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, fun r => disjoint_empty _⟩
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hA' hA z
  have hin := (norm_eq_iInf_iff_real_inner_le_zero hA hp).1 hmin
  have hpos : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hp))
  have hu : ‖‖z - p‖⁻¹ • (z - p)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  refine ⟨‖z - p‖⁻¹ • (z - p), hu.le, fun r => disjoint_left.2 fun y hy hyA => ?_⟩
  set u := ‖z - p‖⁻¹ • (z - p) with hu'
  have h₁ : ⟪u, y - p⟫ ≤ 0 := by
    rw [hu', real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hpos.le) (hin y hyA)
  have h₂ : ⟪u, z - p⟫ = ‖z - p‖ := by
    rw [hu', real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h₃ : ⟪u, z + r • u - y⟫ < r := by
    refine (real_inner_le_norm _ _).trans_lt ?_
    rw [hu, one_mul, ← dist_eq_norm, dist_comm]
    exact hy
  have h₄ : z + r • u - y = (z - p) + r • u - (y - p) := by abel
  rw [h₄, inner_sub_right, inner_add_right, h₂, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu] at h₃
  linarith

variable [MeasurableSpace E] {μ : Measure E}

/-- If a ball of radius `2 r` lies in `A`, and `A \ A'` has a smaller measure than every ball of
radius `r`, then the centre belongs to the closed convex set `A'`. -/
theorem mem_of_measure_sdiff_lt {K A A' : Set E} {r : ℝ} {c : ℝ≥0∞} (hr : 0 < r)
    (hc : ∀ z ∈ K, c ≤ μ (ball z r)) (hAK : A ⊆ K) (hA' : Convex ℝ A') (hA'c : IsComplete A')
    (h : μ (A \ A') < c) {z : E} (hz : ball z (2 * r) ⊆ A) : z ∈ A' := by
  by_contra hzA
  obtain ⟨u, hu, hdis⟩ := exists_forall_disjoint_ball hA' hA'c hzA
  have hd : dist (z + r • u) z ≤ r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hu
  have hsub : ball (z + r • u) r ⊆ A := fun y hy => hz (by
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y (z + r • u) z])
  refine h.not_ge ((hc _ (hAK (hsub (mem_ball_self hr)))).trans (measure_mono fun y hy => ?_))
  exact ⟨hsub hy, disjoint_left.1 (hdis r) hy⟩

/-- Let the convex set `A` contain a ball with centre `z`. Every point `y` of `A` is close to a
point of `A'`, if `A \ A'` has a small measure. -/
theorem exists_mem_dist_le {K A A' : Set E} {ρ t R : ℝ} {c : ℝ≥0∞} (hρ : 0 < ρ) (ht : 0 < t)
    (ht' : t ≤ 1) (hc : ∀ z ∈ K, c ≤ μ (ball z (t * ρ))) (hAK : A ⊆ K)
    (hR : ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ R) (hA : Convex ℝ A) (hA' : Convex ℝ A')
    (hA'c : IsComplete A') (h : μ (A \ A') < c) {z : E} (hz : ball z (2 * ρ) ⊆ A) {y : E}
    (hy : y ∈ A) : ∃ q ∈ A', dist y q ≤ t * R := by
  have hzA : z ∈ A := hz (mem_ball_self (by positivity))
  refine ⟨(1 - t) • y + t • z, mem_of_measure_sdiff_lt (by positivity) hc hAK hA' hA'c h
    fun p hp => ?_, ?_⟩
  · have hp' : p = (1 - t) • y + t • (z + t⁻¹ • (p - ((1 - t) • y + t • z))) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      abel
    rw [hp']
    refine hA hy (hz ?_) (by linarith) ht.le (by ring)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
      ← dist_eq_norm, inv_mul_lt_iff₀ ht]
    rw [mem_ball] at hp
    linarith
  · have : y - ((1 - t) • y + t • z) = t • (y - z) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hR _ (hAK hy) _ (hAK hzA)) ht.le

variable [FiniteDimensional ℝ E]

/-! ### Convergence in measure implies convergence in the Hausdorff distance -/

/-- **Convergence in measure implies convergence in the Hausdorff distance for closed convex
sets.** Let `K` be a compact set in the support of `μ`, let `A k` and `B` be closed convex subsets
of `K`, and let `B` have an interior point. If `μ (A k ∆ B) → 0`, then the Hausdorff distance of
`A k` and `B` converges to `0`. -/
theorem tendsto_hausdorffDist {κ : Type*} {l : Filter κ} {K : Set E} (hK : IsCompact K)
    (hKμ : K ⊆ μ.support) {A : κ → Set E} {B : Set E} (hA : ∀ᶠ k in l, Convex ℝ (A k))
    (hAc : ∀ᶠ k in l, IsClosed (A k)) (hAK : ∀ᶠ k in l, A k ⊆ K) (hB : Convex ℝ B)
    (hBc : IsClosed B) (hBK : B ⊆ K) (hBi : (interior B).Nonempty)
    (h : Tendsto (fun k => μ (A k ∆ B)) l (𝓝 0)) :
    Tendsto (fun k => hausdorffDist (A k) B) l (𝓝 0) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨z, hz⟩ := hBi
  obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 4 * ρ = s := ⟨s / 4, by positivity, by ring⟩
  replace hsB := hsB.trans interior_subset
  obtain ⟨R, hR₀, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ K, ∀ b ∈ K, dist a b ≤ R :=
    ⟨diam K, diam_nonneg, fun a ha b hb => dist_le_diam_of_mem hK.isBounded ha hb⟩
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_le_measure_ball hK hKμ hρ
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun k => ha.trans_le hausdorffDist_nonneg,
    fun ε hε => ?_⟩
  -- the ratio of the homotheties
  obtain ⟨t, ht, ht', htR⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * R < ε := by
    refine ⟨min 1 (ε / (R + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc min 1 (ε / (R + 1)) * R ≤ ε / (R + 1) * R := by gcongr; exact min_le_right _ _
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_le_measure_ball hK hKμ (r := t * ρ) (by positivity)
  filter_upwards [hA, hAc, hAK, h.eventually_lt_const (lt_min hc₁ hc₂)] with k hA hAc hAK hk
  have h₁ : μ (A k \ B) < min c₁ c₂ := (measure_mono subset_union_left).trans_lt hk
  have h₂ : μ (B \ A k) < min c₁ c₂ := (measure_mono subset_union_right).trans_lt hk
  have hball : ball z (2 * ρ) ⊆ A k := fun y hy =>
    mem_of_measure_sdiff_lt hρ hc₁' hBK hA hAc.isComplete (h₂.trans_le (min_le_left _ _))
      fun p hp => hsB (by
        rw [mem_ball] at hy hp ⊢
        linarith [dist_triangle p y z])
  have hball' : ball z (2 * ρ) ⊆ B := (ball_subset_ball (by linarith)).trans hsB
  refine (hausdorffDist_le_of_mem_dist (by positivity) (fun y hy => ?_) fun y hy => ?_).trans_lt htR
  · exact exists_mem_dist_le hρ ht ht' hc₂' hAK hR hA hB hBc.isComplete
      (h₁.trans_le (min_le_right _ _)) hball hy
  · exact exists_mem_dist_le hρ ht ht' hc₂' hBK hR hB hA hAc.isComplete
      (h₂.trans_le (min_le_right _ _)) hball' hy

variable [BorelSpace E]

/-- The closure of a convex set differs from it by a null set. -/
theorem closure_ae_eq {A : Set E} (hμ : μ ≪ volume) (hA : Convex ℝ A) : closure A =ᵐ[μ] A :=
  hμ.ae_le (closure_ae_eq_of_null_frontier (hA.addHaar_frontier volume))

/-- A convex set with positive measure has interior points, for a measure with a density. -/
theorem interior_nonempty_of_measure_ne_zero {A : Set E} (hμ : μ ≪ volume) (hA : Convex ℝ A)
    (h : μ A ≠ 0) : (interior A).Nonempty := by
  by_contra hi
  rw [not_nonempty_iff_eq_empty] at hi
  refine h (measure_mono_null (t := frontier A) ?_ (hμ (hA.addHaar_frontier volume)))
  rw [frontier, hi, sdiff_empty]
  exact subset_closure

/-- **Convergence in measure implies convergence in the Hausdorff distance for convex sets.** Let
`μ` have a density, let `K` be a compact set in the support of `μ`, and let `A k` and `B` be convex
subsets of `K` with `μ B ≠ 0`. If `μ (A k ∆ B) → 0`, then the Hausdorff distance of `A k` and `B`,
or of their closures, converges to `0`. -/
theorem tendsto_hausdorffDist_of_convex {κ : Type*} {l : Filter κ} {K : Set E} (hμ : μ ≪ volume)
    (hK : IsCompact K) (hKμ : K ⊆ μ.support) {A : κ → Set E} {B : Set E}
    (hA : ∀ᶠ k in l, Convex ℝ (A k)) (hAK : ∀ᶠ k in l, A k ⊆ K) (hB : Convex ℝ B)
    (hBK : B ⊆ K) (hB₀ : μ B ≠ 0) (h : Tendsto (fun k => μ (A k ∆ B)) l (𝓝 0)) :
    Tendsto (fun k => hausdorffDist (A k) B) l (𝓝 0) := by
  have h' := tendsto_hausdorffDist (μ := μ) hK hKμ (A := fun k => closure (A k)) (B := closure B)
    (hA.mono fun _ h => h.closure) (.of_forall fun _ => isClosed_closure)
    (hAK.mono fun _ h => closure_minimal h hK.isClosed) hB.closure isClosed_closure
    (closure_minimal hBK hK.isClosed)
    ((interior_nonempty_of_measure_ne_zero hμ hB hB₀).mono (interior_mono subset_closure))
    (h.congr' (hA.mono fun k hk =>
      (measure_congr ((closure_ae_eq hμ hk).symmDiff (closure_ae_eq hμ hB))).symm))
  simpa only [hausdorffDist_closure] using h'

/-! ### Convergence in the Hausdorff distance implies convergence in measure -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An interior point of a convex body belongs to all convex bodies close to it. -/
theorem eventually_mem_convexBody {C : ConvexBody E} {z : E} (hz : z ∈ interior (C : Set E)) :
    ∀ᶠ C' : ConvexBody E in 𝓝 C, z ∈ C' := by
  obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  filter_upwards [ball_mem_nhds C (half_pos hr)] with C' hC'
  by_contra hzC
  obtain ⟨u, hu, hdis⟩ := exists_forall_disjoint_ball C'.convex C'.isCompact.isComplete hzC
  have hmem : z + (r / 2) • u ∈ (C : Set E) := interior_subset (hrC (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith))
  obtain ⟨y, hy, hy'⟩ := exists_dist_lt_of_hausdorffDist_lt hmem
    (show hausdorffDist (C : Set E) C' < r / 2 by
      rw [ConvexBody.hausdorffDist_coe, dist_comm]; exact hC')
    ConvexBody.hausdorffEDist_ne_top
  exact disjoint_left.1 (hdis (r / 2)) (by rw [mem_ball, dist_comm]; exact hy') hy

/-- **Convergence of convex bodies in the Hausdorff distance implies convergence in measure**, for
every measure with a density that is finite on compact sets: `μ (C' ∆ C) → 0` for `C' → C`. -/
theorem tendsto_measure_symmDiff [IsFiniteMeasureOnCompacts μ] (hμ : μ ≪ volume)
    (C : ConvexBody E) :
    Tendsto (fun C' : ConvexBody E => μ ((C' : Set E) ∆ C)) (𝓝 C) (𝓝 0) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact (cthickening 1 (C : Set E)) := C.isCompact.cthickening
  have hsub {C' : ConvexBody E} {r : ℝ} (h : dist C' C < r) {y : E} (hy : y ∈ C') :
      infDist y C < r :=
    (infDist_le_hausdorffDist_of_mem hy ConvexBody.hausdorffEDist_ne_top).trans_lt
      (by rwa [ConvexBody.hausdorffDist_coe])
  have h := tendsto_measure_of_ae_tendsto_indicator (μ := μ) (𝓝 C) MeasurableSet.empty
    (As := fun C' : ConvexBody E => (C' : Set E) ∆ C)
    (fun C' => C'.isClosed.measurableSet.symmDiff C.isClosed.measurableSet)
    hK.isClosed.measurableSet hK.measure_lt_top.ne ?_ ?_
  · simpa using h
  · filter_upwards [ball_mem_nhds C one_pos] with C' hC' y hy
    rcases hy with ⟨hy, -⟩ | ⟨hy, -⟩
    · obtain ⟨z, hz, hyz⟩ := (infDist_lt_iff C.nonempty).1 (hsub hC' hy)
      exact mem_cthickening_of_dist_le y z 1 _ hz hyz.le
    · exact self_subset_cthickening _ hy
  · have : ∀ᵐ y ∂μ, y ∉ frontier (C : Set E) :=
      measure_eq_zero_iff_ae_notMem.1 (hμ (C.convex.addHaar_frontier volume))
    filter_upwards [this] with y hy
    by_cases hyC : y ∈ (C : Set E)
    · have hyi : y ∈ interior (C : Set E) := by
        by_contra hyi
        exact hy ⟨subset_closure hyC, hyi⟩
      filter_upwards [eventually_mem_convexBody hyi] with C' hC'
      have hC'' : y ∈ (C' : Set E) := hC'
      simp [mem_symmDiff, hyC, hC'']
    · have hpos : 0 < infDist y C := (C.isClosed.notMem_iff_infDist_pos C.nonempty).1 hyC
      filter_upwards [ball_mem_nhds C hpos] with C' hC'
      have : y ∉ (C' : Set E) := fun h => (hsub hC' h).false
      simp [mem_symmDiff, hyC, this]

/-- The measure of a convex body depends continuously on the body. -/
theorem tendsto_measure_convexBody [IsFiniteMeasureOnCompacts μ] (hμ : μ ≪ volume)
    (C : ConvexBody E) : Tendsto (fun C' : ConvexBody E => μ (C' : Set E)) (𝓝 C) (𝓝 (μ C)) := by
  have h := tendsto_measure_symmDiff hμ C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun C' : ConvexBody E => μ (C : Set E) - μ ((C' : Set E) ∆ C))
    (h := fun C' : ConvexBody E => μ (C : Set E) + μ ((C' : Set E) ∆ C)) ?_ ?_ (fun C' => ?_)
    fun C' => ?_
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (.inr ENNReal.zero_ne_top)
  · simpa using tendsto_const_nhds.add h
  · refine tsub_le_iff_right.2 ((measure_mono fun y hy => ?_).trans (measure_union_le _ _))
    by_cases h : y ∈ (C' : Set E)
    · exact .inl h
    · exact .inr (.inr ⟨hy, h⟩)
  · refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
    by_cases h : y ∈ (C : Set E)
    · exact .inl h
    · exact .inr (.inl ⟨hy, h⟩)

/-- **For convex bodies in a compact set `K`, convergence in the Hausdorff distance is the same as
convergence in measure**, if `μ` has a density and is finite on compact sets, `K` lies in the
support of `μ`, and the limit has interior points. -/
theorem tendsto_convexBody_iff [IsFiniteMeasureOnCompacts μ] {κ : Type*} {l : Filter κ} {K : Set E}
    (hμ : μ ≪ volume) (hK : IsCompact K) (hKμ : K ⊆ μ.support) {A : κ → ConvexBody E}
    {B : ConvexBody E} (hAK : ∀ᶠ k in l, (A k : Set E) ⊆ K) (hBK : (B : Set E) ⊆ K)
    (hB : (interior (B : Set E)).Nonempty) :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun k => μ ((A k : Set E) ∆ B)) l (𝓝 0) := by
  refine ⟨fun h => (tendsto_measure_symmDiff hμ B).comp h, fun h => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_hausdorffDist hK hKμ (.of_forall fun k => (A k).convex)
    (.of_forall fun k => (A k).isClosed) hAK B.convex B.isClosed hBK hB h

/-- Two convex bodies in the support of `μ`, one of them with interior points, are equal if they
agree up to a null set. -/
theorem convexBody_eq_of_measure_symmDiff_eq_zero [IsFiniteMeasureOnCompacts μ] (hμ : μ ≪ volume)
    {A B : ConvexBody E} (hA : (A : Set E) ⊆ μ.support) (hB : (B : Set E) ⊆ μ.support)
    (hBi : (interior (B : Set E)).Nonempty) (h : μ ((A : Set E) ∆ B) = 0) : A = B := by
  have h' : Tendsto (fun _ : ℕ => A) atTop (𝓝 B) :=
    (tendsto_convexBody_iff hμ (A.isCompact.union B.isCompact) (union_subset hA hB)
      (.of_forall fun _ => subset_union_left) subset_union_right hBi).2 (by simp [h])
  exact tendsto_nhds_unique tendsto_const_nhds h'

/-- **Convex bodies in the support of `μ` converge if they converge in measure**, given that they
stay in a bounded set and that the limit has interior points. -/
theorem tendsto_convexBody_of_subset_support [IsFiniteMeasureOnCompacts μ] {κ : Type*}
    {l : Filter κ} (hμ : μ ≪ volume) {A : κ → ConvexBody E} {B : ConvexBody E} {K : Set E}
    (hK : IsCompact K) (hAK : ∀ᶠ k in l, (A k : Set E) ⊆ K) (hBK : (B : Set E) ⊆ K)
    (hA : ∀ᶠ k in l, (A k : Set E) ⊆ μ.support) (hB : (B : Set E) ⊆ μ.support)
    (hBi : (interior (B : Set E)).Nonempty)
    (h : Tendsto (fun k => μ ((A k : Set E) ∆ B)) l (𝓝 0)) : Tendsto A l (𝓝 B) :=
  (tendsto_convexBody_iff hμ (hK.inter_right Measure.isClosed_support) inter_subset_right
    (hAK.and hA |>.mono fun _ h => subset_inter h.1 h.2) (subset_inter hBK hB) hBi).2 h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A measure that is positive on the nonempty open subsets of the interior of a convex set with
interior points contains the set in its support. In particular, this is the case for a measure with
positive density on the set. -/
theorem subset_support_of_forall_isOpen {K : Set E} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty)
    (h : ∀ U ⊆ interior K, IsOpen U → U.Nonempty → μ U ≠ 0) : K ⊆ μ.support := by
  refine subset_closure.trans ?_
  rw [← hK.closure_interior_eq_closure_of_nonempty_interior hKi]
  refine closure_minimal (fun x hx => ?_) Measure.isClosed_support
  refine (Measure.mem_support_iff_forall x).2 fun U hU => pos_iff_ne_zero.2 fun h₀ => ?_
  refine h (interior U ∩ interior K) inter_subset_right (isOpen_interior.inter isOpen_interior)
    ⟨x, mem_interior_iff_mem_nhds.2 hU, hx⟩ ?_
  exact measure_mono_null (inter_subset_left.trans interior_subset) h₀

/-- If the Lebesgue measure on a convex set with interior points has a density with respect to `μ`,
then the set lies in the support of `μ`. -/
theorem subset_support_of_absolutelyContinuous {K : Set E} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) (h : volume.restrict K ≪ μ) : K ⊆ μ.support :=
  subset_support_of_forall_isOpen hK hKi fun U hU hUo hUn h₀ => by
    have := h h₀
    rw [Measure.restrict_apply hUo.measurableSet,
      inter_eq_left.2 (hU.trans interior_subset)] at this
    exact hUo.measure_ne_zero volume hUn this

end TopComb.ConvexConvergence
