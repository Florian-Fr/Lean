module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Bootstrap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Regularity

/-!
# Parallel transport along a curve on a compact interval

Let `∇` be a connection of class `C⁰` on the tangent bundle of a manifold and `γ` a curve that is
`C¹` on `[a, b]`. For every tangent vector `v` at `γ a` there is a parallel field along `γ` on
`[a, b]` with the value `v` at `a` (`exists_isParallelOn`). In a chart the equation is linear, and
the solutions over the intervals of a partition are glued. If `∇` is compatible with a Riemannian
metric, the parallel fields define linear isometries from the tangent space at `γ a` to the tangent
spaces at `γ t` (`exists_parallelTransport`).

Derivatives are taken within the interval, as in
`CovariantDerivative.alongCurveWithin`, so that no extension of the curve is needed.

## Main results

* `IsParallelOn`: parallel fields along a curve within a parameter set.
* `exists_isParallelOn`: existence for given initial value on a compact interval.
* `IsParallelOn.contMDiffOn_one`, `IsParallelOn.contMDiffOn_two`: regularity.
* `exists_parallelTransport`: parallel transport for a metric connection.
-/

public section

open Bundle Filter Set CovariantDerivative TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.CurvatureComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {a b c t : ℝ}

variable (cov γ V s) in
/-- A tangent field `V` along `γ` is **parallel** on the parameter set `s`: it is differentiable
within `s`, and its covariant derivative within `s` vanishes. -/
structure IsParallelOn : Prop where
  /-- The field is differentiable as a curve in the tangent bundle. -/
  mdifferentiableOn : ∀ t ∈ s, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
    (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s t
  /-- The covariant derivative vanishes. -/
  alongCurveWithin_eq_zero : ∀ t ∈ s, alongCurveWithin cov γ V s t = 0

/-- The Christoffel map in the chart at `x`. -/
private abbrev chartMap (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    E →L[ℝ] E →L[ℝ] E :=
  christoffelMap (Module.finBasis ℝ E)
    (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet)) y

/-- A field that solves the linear equation of parallel transport in a chart is parallel. -/
private theorem parallel_of_hasDerivWithinAt {x : M}
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hs : UniqueDiffWithinAt ℝ s t) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (h : HasDerivWithinAt (sectionCoord ℝ (F := E) γ V x)
      (-(chartMap cov x (γ t) (sectionCoord ℝ (F := E) γ V x t)
        (derivWithin (extChartAt I x ∘ γ) s t))) s t) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s t ∧
      alongCurveWithin cov γ V s t = 0 := by
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s t :=
    (mdifferentiableWithinAt_sectionCoord_iff (𝕜 := ℝ) (F := E) γ V hγ hx).1
      h.differentiableWithinAt.mdifferentiableWithinAt
  refine ⟨h1, ?_⟩
  rw [← symmL_alongCurveInChartWithin cov γ V hx hγ (differentiableWithinAt_sectionCoord γ V h1
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))),
    alongCurveInChartWithin_apply, h.derivWithin hs, neg_add_cancel, map_zero]

/-- A parallel field solves the linear equation of parallel transport in every chart. -/
private theorem IsParallelOn.hasDerivWithinAt (h : IsParallelOn cov γ V s) (ht : t ∈ s) {x : M}
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t) :
    HasDerivWithinAt (sectionCoord ℝ (F := E) γ V x)
      (-(chartMap cov x (γ t) (sectionCoord ℝ (F := E) γ V x t)
        (derivWithin (extChartAt I x ∘ γ) s t))) s t := by
  have h1 := h.mdifferentiableOn t ht
  have h2 := symmL_alongCurveInChartWithin cov γ V hx hγ (differentiableWithinAt_sectionCoord γ V h1
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  rw [h.alongCurveWithin_eq_zero t ht] at h2
  have h3 : alongCurveInChartWithin cov γ V s x t = 0 := by
    have := congrArg ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (γ t)) h2
    rwa [Trivialization.continuousLinearMapAt_symmL _ hx, map_zero] at this
  rw [alongCurveInChartWithin_apply] at h3
  have h4 := (differentiableWithinAt_sectionCoord γ V h1 hx).hasDerivWithinAt
  rwa [eq_neg_of_add_eq_zero_left h3] at h4

theorem IsParallelOn.differentiableWithinAt_sectionCoord (h : IsParallelOn cov γ V s)
    (ht : t ∈ s) : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t :=
  TauCeti.Manifold.differentiableWithinAt_sectionCoord γ V (h.mdifferentiableOn t ht)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

omit [FiniteDimensional ℝ E] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem differentiableWithinAt_chart {x : M}
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t) :
    DifferentiableWithinAt ℝ (extChartAt I x ∘ γ) s t := by
  rw [TangentBundle.trivializationAt_baseSet] at hx
  exact ((mdifferentiableAt_extChartAt (I := I) hx).comp_mdifferentiableWithinAt t
    hγ).differentiableWithinAt

/-! ### Gluing -/

/-- Parallel fields on `[a, c]` and `[c, b]` with the same value at `c` define a parallel field on
`[a, b]`. -/
private theorem IsParallelOn.glue (hac : a < c) (hcb : c < b)
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc a b)) (hV : IsParallelOn cov γ V (Icc a c))
    (hW : IsParallelOn cov γ W (Icc c b)) (hVW : V c = W c) :
    IsParallelOn cov γ (fun t ↦ if t ≤ c then V t else W t) (Icc a b) := by
  have hsub₁ : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb.le
  have hsub₂ : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  have hu := uniqueDiffOn_Icc (hac.trans hcb)
  set U : ∀ t, TangentSpace I (γ t) := fun t ↦ if t ≤ c then V t else W t
  have hUV : ∀ t ≤ c, U t = V t := fun t ht ↦ ite_eq_left ht
  have hUW : ∀ t, c ≤ t → U t = W t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | h
    · rw [hUV c le_rfl, hVW]
    · exact ite_eq_right h.not_ge
  have key : ∀ t ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (γ r) (U r)) (Icc a b) t ∧
      alongCurveWithin cov γ U (Icc a b) t = 0 := by
    intro t ht
    have hx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
    have hd := differentiableWithinAt_chart hx (hγ t ht)
    refine parallel_of_hasDerivWithinAt hx (hu t ht) (hγ t ht) ?_
    set D := -(chartMap cov (γ t) (γ t) (sectionCoord ℝ (F := E) γ U (γ t) t)
      (derivWithin (extChartAt I (γ t) ∘ γ) (Icc a b) t))
    have h1 : HasDerivWithinAt (sectionCoord ℝ (F := E) γ U (γ t)) D (Icc a c) t := by
      by_cases htc : t ≤ c
      · have h2 := hV.hasDerivWithinAt ⟨ht.1, htc⟩ hx ((hγ t ht).mono hsub₁)
        have h3 : sectionCoord ℝ (F := E) γ U (γ t) t = sectionCoord ℝ (F := E) γ V (γ t) t := by
          simp only [sectionCoord_apply, hUV t htc]
        rw [derivWithin_subset hsub₁ (uniqueDiffOn_Icc hac t ⟨ht.1, htc⟩) hd, ← h3] at h2
        exact h2.congr (fun r hr ↦ by simp only [sectionCoord_apply, hUV r hr.2]) h3
      · refine HasFDerivWithinAt.of_notMem_closure ?_
        rw [closure_Icc]
        exact fun h ↦ htc h.2
    have h2 : HasDerivWithinAt (sectionCoord ℝ (F := E) γ U (γ t)) D (Icc c b) t := by
      by_cases htc : c ≤ t
      · have h2 := hW.hasDerivWithinAt ⟨htc, ht.2⟩ hx ((hγ t ht).mono hsub₂)
        have h3 : sectionCoord ℝ (F := E) γ U (γ t) t = sectionCoord ℝ (F := E) γ W (γ t) t := by
          simp only [sectionCoord_apply, hUW t htc]
        rw [derivWithin_subset hsub₂ (uniqueDiffOn_Icc hcb t ⟨htc, ht.2⟩) hd, ← h3] at h2
        exact h2.congr (fun r hr ↦ by simp only [sectionCoord_apply, hUW r hr.1]) h3
      · refine HasFDerivWithinAt.of_notMem_closure ?_
        rw [closure_Icc]
        exact fun h ↦ htc h.1
    have h3 := h1.union h2
    rwa [Icc_union_Icc_eq_Icc hac.le hcb.le] at h3
  exact ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ (key t ht).2⟩

/-! ### Existence -/

private theorem continuousOn_chartMap
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E 0 cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet) (x : M) :
    ContinuousOn (chartMap cov x) (trivializationAt E (TangentSpace I) x).baseSet := by
  have := hcov x
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    simpa using (inferInstance : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I)
  exact (contMDiffOn_christoffelMap (n := 0) (Module.finBasis ℝ E)
    (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x).baseSet))).continuousOn

omit [FiniteDimensional ℝ E] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem continuousOn_derivWithin_chart (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s) {x : M} (ht : t ∈ s)
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    ContinuousWithinAt (derivWithin (extChartAt I x ∘ γ) s) s t := by
  have h1 : ContDiffWithinAt ℝ 1 (extChartAt I x ∘ γ) s t :=
    ((contMDiffAt_extChartAt' (by
      simpa only [TangentBundle.trivializationAt_baseSet] using hx)).comp_contMDiffWithinAt
        t (hγ t ht)).contDiffWithinAt
  exact (h1.derivWithin hs (m := 0) (by simp) ht).continuousWithinAt

/-- Existence of parallel fields along a curve that stays in one chart. -/
private theorem exists_isParallelOn_chart
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E 0 cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet) (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) {x : M}
    (hx : ∀ t ∈ Icc a b, γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (v : TangentSpace I (γ a)) : ∃ V : ∀ t, TangentSpace I (γ t),
      IsParallelOn cov γ V (Icc a b) ∧ V a = v := by
  have hu := uniqueDiffOn_Icc hab
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  -- The coefficient of the linear equation, extended to a continuous function on the line.
  let B : ℝ → E →L[ℝ] E := fun t ↦
    -((chartMap cov x (γ t)).flip (derivWithin (extChartAt I x ∘ γ) (Icc a b) t))
  have hB : ContinuousOn B (Icc a b) := by
    have h1 : ContinuousOn (fun t ↦ chartMap cov x (γ t)) (Icc a b) :=
      (continuousOn_chartMap hcov x).comp hγ.continuousOn hx
    have h2 : ContinuousOn (derivWithin (extChartAt I x ∘ γ) (Icc a b)) (Icc a b) :=
      fun t ht ↦ continuousOn_derivWithin_chart hu hγ ht (hx t ht)
    exact (((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp_continuousOn h1).clm_apply h2).neg
  let p : ℝ → E →L[ℝ] E := fun r ↦ B (projIcc a b hab.le (a + r))
  have hp : Continuous p :=
    (continuousOn_iff_continuous_domRestrict.1 hB).comp
      (continuous_projIcc.comp (continuous_const.add continuous_id))
  let e := trivializationAt E (TangentSpace I) x
  let y : ℝ → E := fun t ↦ dysonSeriesLeft p (t - a) (e.continuousLinearMapAt ℝ (γ a) v)
  have hy : ∀ t ∈ Icc a b, HasDerivAt y (B t (y t)) t := by
    intro t ht
    have h1 := (hasDerivAt_dysonSeriesLeft hp (t - a)).comp_sub_const t a
    have h2 := h1.clm_apply (hasDerivAt_const t (e.continuousLinearMapAt ℝ (γ a) v))
    refine h2.congr_deriv ?_
    have h3 : p (t - a) = B t := by
      simp only [p, add_sub_cancel, projIcc_of_mem hab.le ht]
    simp only [map_zero, add_zero, h3]
    rfl
  let V : ∀ t, TangentSpace I (γ t) := fun t ↦ e.symmL ℝ (γ t) (y t)
  have hVy : ∀ t ∈ Icc a b, sectionCoord ℝ (F := E) γ V x t = y t := fun t ht ↦ by
    rw [sectionCoord_apply]
    exact e.continuousLinearMapAt_symmL (hx t ht) _
  have key : ∀ t ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) (Icc a b) t ∧
      alongCurveWithin cov γ V (Icc a b) t = 0 := by
    intro t ht
    refine parallel_of_hasDerivWithinAt (hx t ht) (hu t ht)
      ((hγ t ht).mdifferentiableWithinAt (by norm_num)) ?_
    rw [hVy t ht]
    exact (hy t ht).hasDerivWithinAt.congr hVy (hVy t ht)
  refine ⟨V, ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ (key t ht).2⟩, ?_⟩
  simp only [V, y, sub_self, dysonSeriesLeft_zero]
  exact e.symmL_continuousLinearMapAt (hx a ha) v

/-- **Existence of parallel fields.** Let `γ` be a curve that is `C¹` on `[a, b]`, and let `v` be a
tangent vector at `γ a`. For a connection with continuous Christoffel symbols there is a parallel
field along `γ` on `[a, b]` with the value `v` at `a`. -/
theorem exists_isParallelOn
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E 0 cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet) (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) (v : TangentSpace I (γ a)) :
    ∃ V : ∀ t, TangentSpace I (γ t), IsParallelOn cov γ V (Icc a b) ∧ V a = v := by
  -- A partition of `[a, b]` into intervals that are mapped into charts.
  obtain ⟨τ, hτ0, hτm, ⟨m, hm⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_Icc hab.le
    (c := fun x : M ↦ (fun t : Icc a b ↦ γ t) ⁻¹' (trivializationAt E (TangentSpace I) x).baseSet)
    (fun x ↦ (trivializationAt E (TangentSpace I) x).open_baseSet.preimage
      (continuousOn_iff_continuous_domRestrict.1 hγ.continuousOn))
    (fun t _ ↦ mem_iUnion.2 ⟨γ t, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _⟩)
  have hloc : ∀ n, (τ n : ℝ) < τ (n + 1) → ∀ w : TangentSpace I (γ (τ n)),
      ∃ V : ∀ t, TangentSpace I (γ t),
        IsParallelOn cov γ V (Icc (τ n : ℝ) (τ (n + 1))) ∧ V (τ n) = w := by
    intro n hn w
    obtain ⟨x, hx⟩ := hτ n
    have hsub : Icc (τ n : ℝ) (τ (n + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (τ n).2.1 (τ (n + 1)).2.2
    exact exists_isParallelOn_chart hcov hn (hγ.mono hsub) (x := x)
      (fun t ht ↦ hx (a := ⟨t, hsub ht⟩) ⟨ht.1, ht.2⟩) w
  have key : ∀ n, a < (τ n : ℝ) → ∃ V : ∀ t, TangentSpace I (γ t),
      IsParallelOn cov γ V (Icc a (τ n : ℝ)) ∧ V a = v := by
    intro n
    induction n with
    | zero => exact fun h ↦ absurd hτ0 h.ne'
    | succ n ih =>
      intro hn
      rcases (show (τ n : ℝ) ≤ τ (n + 1) from hτm n.le_succ).eq_or_lt with h1 | h1
      · rw [← h1] at hn ⊢
        exact ih hn
      · rcases (τ n).2.1.eq_or_lt with h2 | h2
        · have h3 := hloc n h1
          rw [← h2] at h3
          exact h3 v
        · obtain ⟨V, hV, hVa⟩ := ih h2
          obtain ⟨W, hW, hWn⟩ := hloc n h1 (V (τ n))
          have hsub : Icc a (τ (n + 1) : ℝ) ⊆ Icc a b := Icc_subset_Icc_right (τ (n + 1)).2.2
          exact ⟨_, hV.glue h2 h1 ((hγ.mono hsub).mdifferentiableOn (by norm_num)) hW hWn.symm,
            by rw [ite_eq_left h2.le, hVa]⟩
  have h := key m
  rw [hm m le_rfl] at h
  exact h hab

/-! ### Regularity -/

/-- A parallel field along a `C¹` curve is `C¹`. -/
theorem IsParallelOn.contMDiffOn_one (h : IsParallelOn cov γ V s)
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E 0 cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s := by
  intro t ht
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hx : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply (contDiffWithinAt_sectionCoord_iff γ V (hγ t ht) hx).1
  set y := sectionCoord ℝ (F := E) γ V (γ t)
  have hbase : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    (hγ t ht).continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx)
  have hcy : ContinuousWithinAt y s t :=
    (h.differentiableWithinAt_sectionCoord ht).continuousWithinAt
  have hc : ContinuousWithinAt (fun r ↦ -(chartMap cov (γ t) (γ r) (y r)
      (derivWithin (extChartAt I (γ t) ∘ γ) s r))) s t := by
    have h1 : ContinuousWithinAt (fun r ↦ chartMap cov (γ t) (γ r)) s t :=
      ((continuousOn_chartMap hcov (γ t)).continuousAt
        (e.open_baseSet.mem_nhds hx)).comp_continuousWithinAt (hγ t ht).continuousWithinAt
    exact ((h1.clm_apply hcy).clm_apply (continuousOn_derivWithin_chart hs hγ ht hx)).neg
  rw [← zero_add (1 : ℕ∞ω), contDiffWithinAt_succ_iff_hasFDerivWithinAt' (by simp)]
  refine ⟨{r | r ∈ s ∧ γ r ∈ e.baseSet}, ?_, ?_, by simp, fun r ↦
    ContinuousLinearMap.toSpanSingleton ℝ (-(chartMap cov (γ t) (γ r) (y r)
      (derivWithin (extChartAt I (γ t) ∘ γ) s r))), ?_, ?_⟩
  · rw [insert_eq_of_mem ht]
    exact inter_mem self_mem_nhdsWithin hbase
  · exact fun r hr ↦ subset_insert t s hr.1
  · exact fun r hr ↦ (h.hasDerivWithinAt hr.1 hr.2
      ((hγ r hr.1).mdifferentiableWithinAt (by norm_num))).hasFDerivWithinAt
  · rw [contDiffWithinAt_zero ht]
    refine ⟨{r | r ∈ s ∧ γ r ∈ e.baseSet}, inter_mem self_mem_nhdsWithin hbase, ?_⟩
    intro r hr
    have hr1 : r ∈ s := hr.1
    have h1 : ContinuousWithinAt (fun r ↦ chartMap cov (γ t) (γ r)) s r :=
      ((continuousOn_chartMap hcov (γ t)).continuousAt
        (e.open_baseSet.mem_nhds hr.2.2)).comp_continuousWithinAt (hγ r hr1).continuousWithinAt
    have h2 : ContinuousWithinAt y s r :=
      (h.hasDerivWithinAt hr1 hr.2.2
        ((hγ r hr1).mdifferentiableWithinAt (by norm_num))).continuousWithinAt
    exact (ContinuousLinearMap.toSpanSingletonCLE.continuous.continuousAt.comp_continuousWithinAt
      ((h1.clm_apply h2).clm_apply
        (continuousOn_derivWithin_chart hs hγ hr1 hr.2.2)).neg).mono inter_subset_left

/-- A parallel field along a `C²` curve is `C²`, for a connection of class `C¹`. -/
theorem IsParallelOn.contMDiffOn_two [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
    (h : IsParallelOn cov γ V s)
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E 0 cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    (hcov' : ∀ x : M, ContMDiffCovariantDerivativeOn E 1 cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s := by
  have hγ1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s := hγ.of_le (by norm_num)
  have h1 := h.contMDiffOn_one hcov hs hγ1
  have : IsManifold I (1 + 1 : ℕ) M := by simpa using (inferInstance : IsManifold I 2 M)
  have : ContMDiffVectorBundle (1 + 1 : ℕ) E (TangentSpace I : M → Type _) I := by
    simpa using (inferInstance : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I)
  have h2 := contMDiffOn_succ_of_alongCurveWithin (n := 1) cov γ V le_rfl
    (fun t _ ↦ by simpa using hcov' (γ t)) hs (by simpa using hγ) (by simpa using h1) (by
      have h3 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
          (fun r ↦ TotalSpace.mk' E (γ r) (0 : TangentSpace I (γ r))) s :=
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp_contMDiffOn hγ1
      simp only [Nat.cast_one]
      exact h3.congr fun r hr ↦ by rw [h.alongCurveWithin_eq_zero r hr])
  simpa using h2

/-! ### Metric connections -/

section Metric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Parallel transport.** Let `γ` be a curve that is `C¹` on `[a, b]`. For a metric connection
with continuous Christoffel symbols there are linear isometries `P t` from the tangent space at
`γ a` to the tangent spaces at `γ t`, where `P a` is the identity, such that `t ↦ P t v` is parallel
on `[a, b]` for every `v`. -/
theorem exists_parallelTransport
    (hm : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E 0 cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet) (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    ∃ P : ∀ t, TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ t),
      (∀ v, IsParallelOn cov γ (fun t ↦ P t v) (Icc a b)) ∧ ∀ v, P a v = v := by
  choose V hV hVa using fun v ↦ exists_isParallelOn hcov hab hγ v
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc a b) := hγ.mdifferentiableOn (by norm_num)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have huniq : ∀ {W₁ W₂ : ∀ t, TangentSpace I (γ t)}, IsParallelOn cov γ W₁ (Icc a b) →
      IsParallelOn cov γ W₂ (Icc a b) → W₁ a = W₂ a → ∀ t ∈ Icc a b, W₁ t = W₂ t :=
    fun h₁ h₂ h0 t ht ↦ hm.eq_of_alongCurveWithin_eq_zero isPreconnected_Icc hγd
      (fun r hr ↦ h₁.differentiableWithinAt_sectionCoord hr)
      (fun r hr ↦ h₂.differentiableWithinAt_sectionCoord hr) h₁.alongCurveWithin_eq_zero
      h₂.alongCurveWithin_eq_zero ha ht h0
  have hadd : ∀ v w, IsParallelOn cov γ (fun t ↦ V v t + V w t) (Icc a b) := fun v w ↦
    ⟨fun t ht ↦ (mdifferentiableWithinAt_sectionCoord_iff (𝕜 := ℝ) (F := E) γ _ (hγd t ht)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))).1 (by
          rw [sectionCoord_fun_add]
          exact (((hV v).differentiableWithinAt_sectionCoord ht).add
            ((hV w).differentiableWithinAt_sectionCoord ht)).mdifferentiableWithinAt),
      fun t ht ↦ by
        rw [alongCurveWithin_add cov γ _ _ _ ((hV v).differentiableWithinAt_sectionCoord ht)
          ((hV w).differentiableWithinAt_sectionCoord ht), (hV v).alongCurveWithin_eq_zero t ht,
          (hV w).alongCurveWithin_eq_zero t ht, add_zero]⟩
  have hsmul : ∀ (r : ℝ) v, IsParallelOn cov γ (fun t ↦ r • V v t) (Icc a b) := fun r v ↦
    ⟨fun t ht ↦ (mdifferentiableWithinAt_sectionCoord_iff (𝕜 := ℝ) (F := E) γ _ (hγd t ht)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))).1 (by
          have h1 := sectionCoord_fun_smul (𝕜 := ℝ) (F := E) γ (V v) (fun _ ↦ r) (γ t)
          rw [h1]
          exact (((hV v).differentiableWithinAt_sectionCoord ht).const_smul
            r).mdifferentiableWithinAt),
      fun t ht ↦ by
        rw [alongCurveWithin_const_smul, (hV v).alongCurveWithin_eq_zero t ht, smul_zero]⟩
  have hrank : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := fun _ ↦ rfl
  have hfin : ∀ x : M, FiniteDimensional ℝ (TangentSpace I x) := fun _ ↦
    inferInstanceAs (FiniteDimensional ℝ E)
  have hP : ∀ t, ∃ P : TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ t),
      t ∈ Icc a b → ∀ v, P v = V v t := fun t ↦ by
    have hr : Module.finrank ℝ (TangentSpace I (γ a)) = Module.finrank ℝ (TangentSpace I (γ t)) :=
      (hrank _).trans (hrank _).symm
    by_cases ht : t ∈ Icc a b
    · let L : TangentSpace I (γ a) →ₗ[ℝ] TangentSpace I (γ t) :=
        { toFun := fun v ↦ V v t
          map_add' := fun v w ↦ huniq (hV _) (hadd v w) (by simp only [hVa]) t ht
          map_smul' := fun r v ↦ huniq (hV _) (hsmul r v) (by simp only [hVa]) t ht }
      have hL : ∀ v w, inner ℝ (L v) (L w) = inner ℝ v w := fun v w ↦ by
        have h1 := hm.inner_eq_of_alongCurveWithin_eq_zero isPreconnected_Icc hγd
          (fun r hr ↦ (hV v).differentiableWithinAt_sectionCoord hr)
          (fun r hr ↦ (hV w).differentiableWithinAt_sectionCoord hr)
          (hV v).alongCurveWithin_eq_zero (hV w).alongCurveWithin_eq_zero ht ha
        rwa [hVa, hVa] at h1
      exact ⟨(L.isometryOfInner hL).toLinearIsometryEquiv hr, fun _ _ ↦ rfl⟩
    · exact ⟨(stdOrthonormalBasis ℝ (TangentSpace I (γ a))).equiv
        (stdOrthonormalBasis ℝ (TangentSpace I (γ t))) (finCongr hr), fun h ↦ absurd h ht⟩
  choose P hP using hP
  refine ⟨P, fun v ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun v ↦ ?_⟩
  · exact ((hV v).mdifferentiableOn t ht).congr (fun r hr ↦ by rw [hP r hr]) (by rw [hP t ht])
  · rw [alongCurveWithin_congr cov γ _ (mem_of_superset self_mem_nhdsWithin fun r hr ↦ hP r hr v)
      (hP t ht v)]
    exact (hV v).alongCurveWithin_eq_zero t ht
  · rw [hP a ha, hVa]

end Metric

end TopComb.CurvatureComparison
