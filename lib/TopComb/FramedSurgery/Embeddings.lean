module

public import TopComb.FramedSurgery.GeneralPosition
public import TopComb.FramedSurgery.SphereFramings
public import TopComb.FramedSurgery.SphereTubes
public import TopComb.Manifold.StrongWhitney.Charts

@[expose] public section

/-!
# Embeddings in general position

A map of a closed `i`-manifold `N` to an `m`-manifold `X`, `2 i + 1 ≤ m`, is homotopic to a smooth
injective map with injective derivatives whose image avoids a given countable set
(`TopComb.FramedSurgery.exists_embedding`, and `TopComb.FramedSurgery.exists_sphere_embedding` for
`N = Sⁱ`).

The map is approximated by a smooth map `f`, and `f` is replaced by
`x ↦ r(e(f(x)) + A(a(x)) + c)`, where `r ∘ e = 1` is a Euclidean neighbourhood retraction
of the image of `f`, `a` is an embedding of `N` in a vector space and `(A, c)` is a small affine
map. The parameters with double points, critical points or points of the countable set have
dimension less than the space of parameters.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric Module TopologicalSpace TopComb.StrongWhitney

open scoped ContDiff Manifold EuclideanSpace

namespace TopComb.FramedSurgery

variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

section Charts

variable {r : R → X} {O : Set R}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem isOpen_chart_domain (hO : IsOpen O) (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O) (y : X) :
    IsOpen (O ∩ r ⁻¹' (chartAt E y).source) :=
  hr.continuousOn.isOpen_inter_preimage hO (chartAt E y).open_source

theorem contDiffOn_chart_comp (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O) (y : X) :
    ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, E) y ∘ r) (O ∩ r ⁻¹' (chartAt E y).source) :=
  ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := y)).comp (hr.mono inter_subset_left)
    fun _ hz ↦ hz.2).contDiffOn

theorem bijective_mfderiv_chart {y z : X} (hz : z ∈ (chartAt E y).source) :
    Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y) z) := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := y) (y := z)
    (by rwa [extChartAt_source])
  rw [← hL]
  exact L.bijective

theorem fderiv_chart_comp (hO : IsOpen O) (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O) {y : X} {z : R}
    (hz : z ∈ O ∩ r ⁻¹' (chartAt E y).source) (v : R) :
    fderiv ℝ (extChartAt 𝓘(ℝ, E) y ∘ r) z v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y) (r z) (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r z v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, R) 𝓘(ℝ, E) r z :=
    ((hr z hz.1).contMDiffAt (hO.mem_nhds hz.1)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y) (r z) :=
    mdifferentiableAt_extChartAt hz.2
  have h := mfderiv_comp z h2 h1
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

theorem surjective_fderiv_chart_comp (hO : IsOpen O) (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O)
    {y : X} {z : R} (hz : z ∈ O ∩ r ⁻¹' (chartAt E y).source)
    (hs : Surjective (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r z)) :
    Surjective (fderiv ℝ (extChartAt 𝓘(ℝ, E) y ∘ r) z) := by
  rw [show ⇑(fderiv ℝ (extChartAt 𝓘(ℝ, E) y ∘ r) z) = _ from funext (fderiv_chart_comp hO hr hz)]
  exact (bijective_mfderiv_chart hz.2).surjective.comp hs

/-- The surjective linear maps form an open set. -/
theorem isOpen_setOf_surjective {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    IsOpen {L : V →L[ℝ] W | Surjective L} := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  refine isOpen_iff_mem_nhds.2 fun L hL ↦ ?_
  obtain ⟨g, hg⟩ := (L : V →ₗ[ℝ] W).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  let G : W →L[ℝ] V := LinearMap.toContinuousLinearMap g
  have hG : L.comp G = ContinuousLinearMap.id ℝ W :=
    ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun hg w
  have h1 : IsOpen {T : W →L[ℝ] W | IsUnit T} := Units.isOpen
  have h2 : Continuous fun T : V →L[ℝ] W ↦ T.comp G := by fun_prop
  refine Filter.mem_of_superset ((h1.preimage h2).mem_nhds ?_) ?_
  · change IsUnit (L.comp G)
    rw [hG]
    exact isUnit_one
  · intro T hT w
    obtain ⟨u, hu⟩ : IsUnit (T.comp G) := hT
    refine ⟨G ((↑u⁻¹ : W →L[ℝ] W) w), ?_⟩
    have h3 : ((u : W →L[ℝ] W) * ↑u⁻¹) w = w := by rw [Units.mul_inv]; rfl
    rwa [hu] at h3

theorem eventually_surjective_mfderiv [FiniteDimensional ℝ E]
    (hO : IsOpen O) (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O) {z : R} (hz : z ∈ O)
    (hs : Surjective (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r z)) :
    {z ∈ O | Surjective (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r z)} ∈ 𝓝 z := by
  have hO₁ := isOpen_chart_domain hO hr (r z)
  have hz₁ : z ∈ O ∩ r ⁻¹' (chartAt E (r z)).source := ⟨hz, mem_chart_source E (r z)⟩
  have h1 : ContinuousAt (fderiv ℝ (extChartAt 𝓘(ℝ, E) (r z) ∘ r)) z :=
    ((contDiffOn_chart_comp hr (r z)).continuousOn_fderiv_of_isOpen hO₁ (by simp)).continuousAt
      (hO₁.mem_nhds hz₁)
  filter_upwards [hO₁.mem_nhds hz₁, h1.preimage_mem_nhds (isOpen_setOf_surjective.mem_nhds
    (surjective_fderiv_chart_comp hO hr hz₁ hs))] with w hw hw'
  refine ⟨hw.1, fun v ↦ ?_⟩
  obtain ⟨u, hu⟩ := hw' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (r z)) (r w) v)
  rw [fderiv_chart_comp hO hr hw] at hu
  exact ⟨u, (bijective_mfderiv_chart hw.2).injective hu⟩

end Charts

/-- **Submersive Euclidean neighbourhood retractions.** A compact subset `K` of a manifold has an
open neighbourhood `N` with smooth maps `e : N → ℝᵐ` and `r : O → X`, `O ⊆ ℝᵐ` open, with
`r ∘ e = 1`, where all derivatives of `r` are surjective. -/
theorem exists_submersive_retraction [FiniteDimensional ℝ E] [T2Space X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ (m : ℕ) (e : X → EuclideanSpace ℝ (Fin m)) (r : EuclideanSpace ℝ (Fin m) → X) (N : Set X)
      (O : Set (EuclideanSpace ℝ (Fin m))), IsOpen N ∧ K ⊆ N ∧ IsOpen O ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ e N ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ r O ∧
        (∀ x ∈ N, e x ∈ O ∧ r (e x) = x) ∧
        ∀ z ∈ O, Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) r z) := by
  obtain ⟨m, e, r, N, O, hN, hKN, hO, he, hr, h1, -⟩ :=
    exists_euclidean_retraction (E := E) hK isOpen_univ (subset_univ K) hne
  let O' := {z ∈ O | Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) r z)}
  refine ⟨m, e, r, N, O', hN, hKN, isOpen_iff_mem_nhds.2 fun z hz ↦
    eventually_surjective_mfderiv hO hr hz.1 hz.2, he, hr.mono fun _ hz ↦ hz.1,
    fun x hx ↦ ⟨⟨(h1 x hx).1, ?_⟩, (h1 x hx).2⟩, fun z hz ↦ hz.2⟩
  have d₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e x :=
    ((he x hx).contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp)
  have d₂ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) r (e x) :=
    ((hr _ (h1 x hx).1).contMDiffAt (hO.mem_nhds (h1 x hx).1)).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (r ∘ e) x (ContinuousLinearMap.id ℝ E) :=
    (hasMFDerivAt_id x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hN.mem_nhds hx) fun y hy ↦ (h1 y hy).2)
  have h3 := hasMFDerivAt_unique (d₂.hasMFDerivAt.comp x d₁.hasMFDerivAt) h2
  exact fun v ↦ ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e x v,
    DFunLike.congr_fun h3 v⟩

section BadParameters

variable {i : ℕ} {N V : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin i)) N]
  [IsManifold (𝓡 i) ∞ N] [CompactSpace N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ R] [FiniteDimensional ℝ E] {h : N → R} {a : N → V}
  {r : R → X} {O : Set R}

/-- The inverse of a chart of `N`. -/
abbrev chartInv (α : N) : EuclideanSpace ℝ (Fin i) → N := (extChartAt (𝓡 i) α).symm

omit [CompactSpace N] in
theorem contDiffOn_comp_chartInv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : N → F}
    (hh : ContMDiff (𝓡 i) 𝓘(ℝ, F) ∞ h) (α : N) :
    ContDiffOn ℝ ∞ (h ∘ chartInv α) (extChartAt (𝓡 i) α).target :=
  (hh.comp_contMDiffOn (contMDiffOn_extChartAt_symm α)).contDiffOn

variable (N) in
omit [IsManifold (𝓡 i) ∞ N] in
theorem exists_finite_charts : ∃ t : Set N, t.Finite ∧
    ∀ x : N, ∃ α ∈ t, ∃ u ∈ (extChartAt (𝓡 i) α).target, chartInv α u = x := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : N ↦ (extChartAt (𝓡 i) x).source)
    fun x _ ↦ extChartAt_source_mem_nhds x
  refine ⟨t, t.finite_toSet, fun x ↦ ?_⟩
  obtain ⟨α, hα, hx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  exact ⟨α, hα, _, (extChartAt (𝓡 i) α).map_source hx, (extChartAt (𝓡 i) α).left_inv hx⟩

/-- **The parameters with double points** have dimension at most `2 i + dim p - m`. -/
theorem smoothDimLE_double_params (hh : ContMDiff (𝓡 i) 𝓘(ℝ, R) ∞ h)
    (ha : ContMDiff (𝓡 i) 𝓘(ℝ, V) ∞ a) (hinj : Injective a) (hO : IsOpen O)
    (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O)
    (hs : ∀ z ∈ O, Surjective (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r z)) :
    SmoothDimLE {p : (V →L[ℝ] R) × R | ∃ x y, x ≠ y ∧ perturb h a p x ∈ O ∧ perturb h a p y ∈ O ∧
      r (perturb h a p x) = r (perturb h a p y)}
      (i + i + finrank ℝ ((V →L[ℝ] R) × R) - finrank ℝ E) := by
  have : ProperSpace ((V →L[ℝ] R) × R) := FiniteDimensional.proper ℝ _
  obtain ⟨t, ht, hcov⟩ := exists_finite_charts (i := i) N
  have := ht.countable.to_subtype
  let T : N → Set (EuclideanSpace ℝ (Fin i)) := fun α ↦ (extChartAt (𝓡 i) α).target
  have hT : ∀ α, IsOpen (T α) := fun α ↦ isOpen_extChartAt_target α
  let Z : t × t → Set ((EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin i)) ×
      ((V →L[ℝ] R) × R)) := fun α ↦ {z | (z.1.1 ∈ T α.1 ∧ z.1.2 ∈ T α.2) ∧
    chartInv (α.1 : N) z.1.1 ≠ chartInv (α.2 : N) z.1.2 ∧
    perturb h a z.2 (chartInv (α.1 : N) z.1.1) ∈ O ∧
    perturb h a z.2 (chartInv (α.2 : N) z.1.2) ∈ O ∧
    r (perturb h a z.2 (chartInv (α.1 : N) z.1.1)) =
      r (perturb h a z.2 (chartInv (α.2 : N) z.1.2))}
  have hZ : ∀ α, SmoothDimLE (Z α) (i + i + finrank ℝ ((V →L[ℝ] R) × R) - finrank ℝ E) := by
    intro α
    refine smoothDimLE_of_forall_nhds fun z hz ↦ ?_
    let y := r (perturb h a z.2 (chartInv (α.1 : N) z.1.1))
    let O₁ := O ∩ r ⁻¹' (chartAt E y).source
    have hO₁ : IsOpen O₁ := isOpen_chart_domain hO hr y
    have c₁ := (contDiffOn_perturb (contDiffOn_comp_chartInv hh (α.1 : N))
      (contDiffOn_comp_chartInv ha (α.1 : N)) (contDiff_fst (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin i)) (F := EuclideanSpace ℝ (Fin i)))).continuousOn
    have c₂ := (contDiffOn_perturb (contDiffOn_comp_chartInv hh (α.2 : N))
      (contDiffOn_comp_chartInv ha (α.2 : N)) (contDiff_snd (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin i)) (F := EuclideanSpace ℝ (Fin i)))).continuousOn
    have n₁ := (c₁.continuousAt (((hT α.1).preimage (by fun_prop)).mem_nhds
      hz.1.1)).preimage_mem_nhds (hO₁.mem_nhds ⟨hz.2.2.1, mem_chart_source E y⟩)
    have n₂ := (c₂.continuousAt (((hT α.2).preimage (by fun_prop)).mem_nhds
      hz.1.2)).preimage_mem_nhds (hO₁.mem_nhds ⟨hz.2.2.2.1,
        (hz.2.2.2.2 ▸ mem_chart_source E y : r _ ∈ (chartAt E y).source)⟩)
    refine ⟨_, Filter.inter_mem n₁ n₂, ?_⟩
    have key := smoothDimLE_double (hT α.1) (hT α.2)
      ((contDiffOn_comp_chartInv hh (α.1 : N)).of_le (by simp))
      ((contDiffOn_comp_chartInv hh (α.2 : N)).of_le (by simp))
      ((contDiffOn_comp_chartInv ha (α.1 : N)).of_le (by simp))
      ((contDiffOn_comp_chartInv ha (α.2 : N)).of_le (by simp)) hO₁
      ((contDiffOn_chart_comp hr y).of_le (by simp))
      fun w hw ↦ surjective_fderiv_chart_comp hO hr hw (hs w hw.1)
    rw [finrank_euclideanSpace_fin] at key
    exact key.mono fun w hw ↦ ⟨⟨hw.1.1, hw.2.1, hw.2.2, fun h0 ↦ hw.1.2.1 (hinj h0)⟩,
      congrArg (extChartAt 𝓘(ℝ, E) y) hw.1.2.2.2.2⟩
  refine ((SmoothDimLE.iUnion hZ).image isOpen_univ (subset_univ _)
    contDiff_snd.contDiffOn).mono ?_
  rintro p ⟨x, y, hxy, hx, hy, he⟩
  obtain ⟨α, hα, u, hu, rfl⟩ := hcov x
  obtain ⟨β, hβ, v, hv, rfl⟩ := hcov y
  exact ⟨((u, v), p), mem_iUnion.2 ⟨(⟨α, hα⟩, ⟨β, hβ⟩), ⟨hu, hv⟩, hxy, hx, hy, he⟩, rfl⟩

/-- **The parameters that hit a given point** have dimension at most `i + dim p - m`. -/
theorem smoothDimLE_point_params (hh : ContMDiff (𝓡 i) 𝓘(ℝ, R) ∞ h)
    (ha : ContMDiff (𝓡 i) 𝓘(ℝ, V) ∞ a) (hO : IsOpen O)
    (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O)
    (hs : ∀ z ∈ O, Surjective (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r z)) (c : X) :
    SmoothDimLE {p : (V →L[ℝ] R) × R | ∃ x, perturb h a p x ∈ O ∧ r (perturb h a p x) = c}
      (i + finrank ℝ ((V →L[ℝ] R) × R) - finrank ℝ E) := by
  obtain ⟨t, ht, hcov⟩ := exists_finite_charts (i := i) N
  have := ht.countable.to_subtype
  have key := fun α : t ↦ smoothDimLE_point (isOpen_extChartAt_target (I := 𝓡 i) (α : N))
    ((contDiffOn_comp_chartInv hh (α : N)).of_le (by simp))
    ((contDiffOn_comp_chartInv ha (α : N)).of_le (by simp)) (isOpen_chart_domain hO hr c)
    ((contDiffOn_chart_comp hr c).of_le (by simp))
    (fun w hw ↦ surjective_fderiv_chart_comp hO hr hw (hs w hw.1)) (extChartAt 𝓘(ℝ, E) c c)
  simp_rw [finrank_euclideanSpace_fin] at key
  refine ((SmoothDimLE.iUnion key).image isOpen_univ (subset_univ _)
    contDiff_snd.contDiffOn).mono ?_
  rintro p ⟨x, hx, he⟩
  obtain ⟨α, hα, u, hu, rfl⟩ := hcov x
  exact ⟨(u, p), mem_iUnion.2 ⟨⟨α, hα⟩, ⟨hu, hx,
    (he ▸ mem_chart_source E c : r _ ∈ (chartAt E c).source)⟩,
      congrArg (extChartAt 𝓘(ℝ, E) c) he⟩, rfl⟩

omit [CompactSpace N] [IsManifold (𝓡 i) ∞ N] [FiniteDimensional ℝ V] [FiniteDimensional ℝ R] in
theorem contMDiff_perturb (hh : ContMDiff (𝓡 i) 𝓘(ℝ, R) ∞ h) (ha : ContMDiff (𝓡 i) 𝓘(ℝ, V) ∞ a)
    (p : (V →L[ℝ] R) × R) : ContMDiff (𝓡 i) 𝓘(ℝ, R) ∞ (perturb h a p) :=
  (hh.add (p.1.contMDiff.comp ha)).add contMDiff_const

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ R] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace N] in
/-- A critical point of `r ∘ h_p` in a chart of `N`. -/
theorem exists_critical_vector (hh : ContMDiff (𝓡 i) 𝓘(ℝ, R) ∞ h)
    (ha : ContMDiff (𝓡 i) 𝓘(ℝ, V) ∞ a) (hO : IsOpen O) (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O)
    {p : (V →L[ℝ] R) × R} {α : N} {u : EuclideanSpace ℝ (Fin i)}
    (hu : u ∈ (extChartAt (𝓡 i) α).target) (hp : perturb h a p (chartInv α u) ∈ O)
    (hc : ¬ Injective (mfderiv (𝓡 i) 𝓘(ℝ, E) (r ∘ perturb h a p) (chartInv α u))) :
    ∃ ξ : EuclideanSpace ℝ (Fin i), ξ ≠ 0 ∧
      mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r (perturb h a p (chartInv α u))
        (perturb (R := R) (fun ξ ↦ fderiv ℝ (h ∘ chartInv α) u ξ)
          (fun ξ ↦ fderiv ℝ (a ∘ chartInv α) u ξ) (p.1, 0) ξ) = 0 := by
  have hT : IsOpen (extChartAt (𝓡 i) α).target := isOpen_extChartAt_target α
  obtain ⟨ξ₀, h0, hξ₀⟩ : ∃ ξ₀, mfderiv (𝓡 i) 𝓘(ℝ, E) (r ∘ perturb h a p) (chartInv α u) ξ₀ = 0 ∧
      ξ₀ ≠ 0 := by
    by_contra h1
    push Not at h1
    exact hc ((injective_iff_map_eq_zero _).2 h1)
  obtain ⟨ξ, rfl⟩ := (bijective_mfderiv_extChartAt_symm hu).surjective ξ₀
  have d₁ : MDifferentiableAt (𝓡 i) (𝓡 i) (chartInv α) u :=
    (((contMDiffOn_extChartAt_symm (n := ∞) α) u hu).contMDiffAt
      (hT.mem_nhds hu)).mdifferentiableAt (by simp)
  have d₂ : MDifferentiableAt (𝓡 i) 𝓘(ℝ, R) (perturb h a p) (chartInv α u) :=
    (contMDiff_perturb hh ha p _).mdifferentiableAt (by simp)
  have d₃ : MDifferentiableAt 𝓘(ℝ, R) 𝓘(ℝ, E) r (perturb h a p (chartInv α u)) :=
    ((hr _ hp).contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  refine ⟨ξ, fun h1 ↦ hξ₀ (by rw [h1]; exact map_zero _), ?_⟩
  have e₁ := mfderiv_comp u d₃ (d₂.comp u d₁)
  have e₂ := mfderiv_comp u (d₃.comp _ d₂) d₁
  have e₃ : HasFDerivAt (perturb h a p ∘ chartInv α) (fderiv ℝ (h ∘ chartInv α) u +
      p.1.comp (fderiv ℝ (a ∘ chartInv α) u)) u := by
    have k₁ := ((contDiffOn_comp_chartInv hh α).contDiffAt
      (hT.mem_nhds hu)).differentiableAt (by simp)
    have k₂ := ((contDiffOn_comp_chartInv ha α).contDiffAt
      (hT.mem_nhds hu)).differentiableAt (by simp)
    exact (k₁.hasFDerivAt.add (p.1.hasFDerivAt.comp u k₂.hasFDerivAt)).add_const p.2
  have e₄ := e₃.hasMFDerivAt.mfderiv
  have e₅ := DFunLike.congr_fun e₁ ξ
  rw [show r ∘ perturb h a p ∘ chartInv α = (r ∘ perturb h a p) ∘ chartInv α from rfl, e₂] at e₅
  have e₆ := e₅.symm.trans h0
  rw [e₄] at e₆
  refine Eq.trans ?_ e₆
  change mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r _ (_ + _ + 0) = mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r _ (_ + _)
  rw [add_zero]
  rfl

/-- **The parameters with critical points** have dimension at most `2 i + dim p - m`. -/
theorem smoothDimLE_critical_params (hh : ContMDiff (𝓡 i) 𝓘(ℝ, R) ∞ h)
    (ha : ContMDiff (𝓡 i) 𝓘(ℝ, V) ∞ a) (ha' : ∀ x, Injective (mfderiv (𝓡 i) 𝓘(ℝ, V) a x))
    (hO : IsOpen O) (hr : ContMDiffOn 𝓘(ℝ, R) 𝓘(ℝ, E) ∞ r O)
    (hs : ∀ z ∈ O, Surjective (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r z)) :
    SmoothDimLE {p : (V →L[ℝ] R) × R | ∃ x, perturb h a p x ∈ O ∧
      ¬ Injective (mfderiv (𝓡 i) 𝓘(ℝ, E) (r ∘ perturb h a p) x)}
      (i + i + finrank ℝ ((V →L[ℝ] R) × R) - finrank ℝ E) := by
  have : ProperSpace ((V →L[ℝ] R) × R) := FiniteDimensional.proper ℝ _
  obtain ⟨t, ht, hcov⟩ := exists_finite_charts (i := i) N
  have := ht.countable.to_subtype
  let T : N → Set (EuclideanSpace ℝ (Fin i)) := fun α ↦ (extChartAt (𝓡 i) α).target
  have hT : ∀ α, IsOpen (T α) := fun α ↦ isOpen_extChartAt_target α
  let Z : t → Set ((EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin i)) ×
      ((V →L[ℝ] R) × R)) := fun α ↦ {z | z.1.1 ∈ T α ∧ z.1.2 ≠ 0 ∧
    perturb h a z.2 (chartInv (α : N) z.1.1) ∈ O ∧
      mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r (perturb h a z.2 (chartInv (α : N) z.1.1))
        (perturb (R := R) (fun ξ ↦ fderiv ℝ (h ∘ chartInv (α : N)) z.1.1 ξ)
          (fun ξ ↦ fderiv ℝ (a ∘ chartInv (α : N)) z.1.1 ξ) (z.2.1, 0) z.1.2) = 0}
  have hZ : ∀ α, SmoothDimLE (Z α) (i + i + finrank ℝ ((V →L[ℝ] R) × R) - finrank ℝ E) := by
    intro α
    refine smoothDimLE_of_forall_nhds fun z hz ↦ ?_
    let y := r (perturb h a z.2 (chartInv (α : N) z.1.1))
    let O₁ := O ∩ r ⁻¹' (chartAt E y).source
    have hO₁ : IsOpen O₁ := isOpen_chart_domain hO hr y
    have c₁ := (contDiffOn_perturb (contDiffOn_comp_chartInv hh (α : N))
      (contDiffOn_comp_chartInv ha (α : N)) (contDiff_fst (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin i)) (F := EuclideanSpace ℝ (Fin i)))).continuousOn
    have n₁ := (c₁.continuousAt (((hT α).preimage (by fun_prop)).mem_nhds
      hz.1)).preimage_mem_nhds (hO₁.mem_nhds ⟨hz.2.2.1, mem_chart_source E y⟩)
    refine ⟨_, n₁, ?_⟩
    have key := smoothDimLE_critical (hT α)
      ((contDiffOn_comp_chartInv hh (α : N)).of_le (WithTop.coe_le_coe.2 le_top))
      ((contDiffOn_comp_chartInv ha (α : N)).of_le (WithTop.coe_le_coe.2 le_top))
      (fun u hu ↦ (injective_fderiv_comp_extChartAt_symm_iff hu
        ((ha _).mdifferentiableAt (by simp))).2 (ha' _)) hO₁
      ((contDiffOn_chart_comp hr y).of_le (WithTop.coe_le_coe.2 le_top))
      fun w hw ↦ surjective_fderiv_chart_comp hO hr hw (hs w hw.1)
    rw [finrank_euclideanSpace_fin] at key
    refine key.mono fun w hw ↦ ⟨⟨hw.1.1, hw.2, hw.1.2.1⟩, ?_⟩
    refine (fderiv_chart_comp hO hr hw.2 _).trans ?_
    refine (congrArg _ hw.1.2.2.2).trans (map_zero _)
  refine ((SmoothDimLE.iUnion hZ).image isOpen_univ (subset_univ _)
    contDiff_snd.contDiffOn).mono ?_
  rintro p ⟨x, hx, hc⟩
  obtain ⟨α, hα, u, hu, rfl⟩ := hcov x
  obtain ⟨ξ, h0, hξ⟩ := exists_critical_vector hh ha hO hr hu hx hc
  exact ⟨((u, ξ), p), mem_iUnion.2 ⟨⟨α, hα⟩, hu, h0, hx, hξ⟩, rfl⟩

end BadParameters

/-- **Embeddings in general position.** Let `N` be a closed manifold of dimension `i` with a smooth
injective map `a` with injective derivatives to a vector space, and let `X` be a manifold of
dimension `m ≥ 2 i + 1`. Every map `N → X` is homotopic to a smooth injective map with injective
derivatives whose image avoids a given countable set `P`. -/
theorem exists_embedding [FiniteDimensional ℝ E] [T2Space X] {i : ℕ} {N V : Type}
    [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin i)) N]
    [IsManifold (𝓡 i) ∞ N]
    [CompactSpace N] [Nonempty N] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : N → V} (ha : ContMDiff (𝓡 i) 𝓘(ℝ, V) ∞ a) (hinj : Injective a)
    (ha' : ∀ x, Injective (mfderiv (𝓡 i) 𝓘(ℝ, V) a x)) (him : 2 * i + 1 ≤ finrank ℝ E) (f : C(N, X))
    {P : Set X} (hP : P.Countable) :
    ∃ g : C(N, X), f.Homotopic g ∧ ContMDiff (𝓡 i) 𝓘(ℝ, E) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡 i) 𝓘(ℝ, E) g x)) ∧ ∀ x, g x ∉ P := by
  obtain ⟨f₁, hf₁, hff₁⟩ := f.exists_contMDiff_homotopic_of_isCompact_closure_range (I := 𝓡 i)
    (J := 𝓘(ℝ, E)) ⊤ (isCompact_range f.continuous).closure
  obtain ⟨m, e, r, W, O, hW, hKW, hO, he, hr, h1, hs⟩ := exists_submersive_retraction (E := E)
    (isCompact_range f₁.continuous) (range_nonempty f₁)
  have hWf : ∀ x, f₁ x ∈ W := fun x ↦ hKW (mem_range_self x)
  let R := EuclideanSpace ℝ (Fin m)
  let h : N → R := e ∘ f₁
  have hh : ContMDiff (𝓡 i) 𝓘(ℝ, R) ∞ h := he.comp_contMDiff hf₁ hWf
  let Pr := (V →L[ℝ] R) × R
  -- the bad parameters
  let B : Set Pr := {p | ∃ x y, x ≠ y ∧ perturb h a p x ∈ O ∧ perturb h a p y ∈ O ∧
      r (perturb h a p x) = r (perturb h a p y)} ∪ {p | ∃ x, perturb h a p x ∈ O ∧
      ¬ Injective (mfderiv (𝓡 i) 𝓘(ℝ, E) (r ∘ perturb h a p) x)} ∪
      ⋃ c : P, {p | ∃ x, perturb h a p x ∈ O ∧ r (perturb h a p x) = c}
  have := hP.to_subtype
  obtain ⟨x₀⟩ := ‹Nonempty N›
  have hdim : finrank ℝ E ≤ finrank ℝ Pr := by
    have h2 := LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, E) r (h x₀)).toLinearMap) (hs _ (h1 _ (hWf x₀)).1)
    have h3 : finrank ℝ Pr = finrank ℝ (V →L[ℝ] R) + finrank ℝ R := finrank_prod
    have h4 : finrank ℝ E ≤ finrank ℝ R := h2
    omega
  have hB : SmoothDimLE B (i + i + finrank ℝ Pr - finrank ℝ E) :=
    ((smoothDimLE_double_params hh ha hinj hO hr hs).union
      (smoothDimLE_critical_params hh ha ha' hO hr hs)).union
      (.iUnion fun c : P ↦ (smoothDimLE_point_params hh ha hO hr hs c).mono_dim (by omega))
  have hBd := hB.dense_compl (by omega)
  -- small parameters
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_range hh.continuous).exists_thickening_subset_open hO
    (range_subset_iff.2 fun x ↦ (h1 _ (hWf x)).1)
  obtain ⟨C, hC⟩ := (isCompact_range ha.continuous).isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (mem_range_self x₀))
  obtain ⟨p, hpB, hp⟩ := hBd.exists_dist_lt 0 (div_pos hδ (by linarith : 0 < C + 1))
  rw [dist_zero_left, lt_div_iff₀ (by linarith)] at hp
  have hsmall : ∀ x, ‖p.1 (a x) + p.2‖ < δ := fun x ↦ by
    refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hp)
    have k₁ := (p.1.le_opNorm (a x)).trans (mul_le_mul ((norm_fst_le p).trans le_rfl)
      (hC _ (mem_range_self x)) (norm_nonneg _) (norm_nonneg _))
    have k₂ := norm_snd_le p
    linarith
  have hO' : ∀ (t : unitInterval) x, h x + (t : ℝ) • (p.1 (a x) + p.2) ∈ O := fun t x ↦ by
    refine hδO (mem_thickening_iff.2 ⟨h x, mem_range_self x, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt (hsmall x)
  have hp1 : ∀ x, h x + (1 : ℝ) • (p.1 (a x) + p.2) = perturb h a p x := fun x ↦ by
    rw [one_smul, ← add_assoc]
    rfl
  have hpO : ∀ x, perturb h a p x ∈ O := fun x ↦ hp1 x ▸ hO' 1 x
  have hg : ContMDiff (𝓡 i) 𝓘(ℝ, E) ∞ (r ∘ perturb h a p) :=
    hr.comp_contMDiff (contMDiff_perturb hh ha p) hpO
  refine ⟨⟨_, hg.continuous⟩, hff₁.trans ⟨?_⟩, hg, ?_, ?_, ?_⟩
  · exact
      { toFun := fun q ↦ r (h q.2 + (q.1 : ℝ) • (p.1 (a q.2) + p.2))
        continuous_toFun := hr.continuousOn.comp_continuous ((hh.continuous.comp
          continuous_snd).add ((by fun_prop : Continuous fun q : unitInterval × N ↦
            (q.1 : ℝ)).smul ((p.1.continuous.comp (ha.continuous.comp continuous_snd)).add
              continuous_const))) fun q ↦ hO' q.1 q.2
        map_zero_left := fun x ↦ by
          change r (h x + (0 : ℝ) • _) = f₁ x
          rw [zero_smul, add_zero]
          exact (h1 _ (hWf x)).2
        map_one_left := fun x ↦ congrArg r (hp1 x) }
  · intro x y hxy
    by_contra hne
    exact hpB (.inl (.inl ⟨x, y, hne, hpO x, hpO y, hxy⟩))
  · intro x
    by_contra hne
    exact hpB (.inl (.inr ⟨x, hpO x, hne⟩))
  · intro x hx
    exact hpB (.inr (mem_iUnion.2 ⟨⟨_, hx⟩, x, hpO x, rfl⟩))

/-- **Embedded spheres in general position.** Let `X` be a manifold of dimension `m ≥ 2 i + 1`.
Every map `Sⁱ → X` is homotopic to a smooth injective map with injective derivatives whose image
avoids a given countable set `P`. -/
theorem exists_sphere_embedding [FiniteDimensional ℝ E] [T2Space X] {i : ℕ}
    (him : 2 * i + 1 ≤ finrank ℝ E) (f : C(UnitSphere i, X)) {P : Set X} (hP : P.Countable) :
    ∃ g : C(UnitSphere i, X), f.Homotopic g ∧ ContMDiff (𝓡 i) 𝓘(ℝ, E) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡 i) 𝓘(ℝ, E) g x)) ∧ ∀ x, g x ∉ P :=
  exists_embedding (a := fun x : UnitSphere i ↦ (x : EuclideanSpace ℝ (Fin (i + 1))))
    contMDiff_coe_sphere Subtype.val_injective
    (fun x ↦ StrongWhitney.injective_mvfderiv_iff.1 (injective_sphereTangent x)) him f hP

end TopComb.FramedSurgery
