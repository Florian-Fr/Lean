module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Smooth structures on subspaces of manifolds with boundary

Let `j : Y → N` be an embedding of a topological space into a smooth manifold `N`, possibly with
boundary. If `Y` is covered by charts `c` whose inverse is smooth as a map into `N` and which are
restrictions of smooth maps defined on open subsets of `N`, then `Y` has a smooth structure for
which `j` is smooth and has local smooth retractions. The dimension of `N` near `j(y)` may drop in
any direction, and `Y` may touch the boundary of `N`.

* `TopComb.IsEmbeddedChart`: the charts;
* `TopComb.IsSmoothlyEmbedded`: a smooth inducing map with local smooth retractions;
* `TopComb.IsSmoothlyEmbedded.contMDiffAt_iff`: a map into `Y` is smooth if and only if its
  composite with `j` is smooth;
* `TopComb.exists_isSmoothlyEmbedded`: the smooth structure on `Y`;
* `TopComb.exists_openPartialHomeomorph_of_isInvertible`: the inverse function theorem at a point;
* `TopComb.exists_regularParam`: the solutions of a regular equation in a vector space.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology

open scoped ContDiff Manifold

namespace TopComb

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {Y : Type*} [TopologicalSpace Y] {j : Y → N}

variable (IN) in
/-- **Embedded charts.** A chart `c` of `Y` with values in a vector space `K` such that `j ∘ c⁻¹` is
smooth and `c` is the restriction of a smooth map from an open subset of `N` to `K`. -/
structure IsEmbeddedChart (j : Y → N) (c : OpenPartialHomeomorph Y K) : Prop where
  smooth_symm : ContMDiffOn 𝓘(ℝ, K) IN ∞ (j ∘ c.symm) c.target
  exists_extension : ∃ (W : Set N) (e : N → K), IsOpen W ∧ ContMDiffOn IN 𝓘(ℝ, K) ∞ e W ∧
    ∀ y ∈ c.source, j y ∈ W ∧ c y = e (j y)

variable (K IN) in
/-- **Smoothly embedded manifolds.** The map `j : Y → N` is smooth, it induces the topology of `Y`,
and near every point of `Y` it has a smooth left inverse defined on an open neighbourhood of the
image point. -/
structure IsSmoothlyEmbedded [ChartedSpace K Y] (j : Y → N) : Prop where
  isInducing : IsInducing j
  contMDiff : ContMDiff 𝓘(ℝ, K) IN ∞ j
  exists_retractionOn : ∀ y : Y, ∃ (ρ : N → Y) (W : Set N), IsOpen W ∧ j y ∈ W ∧
    ContMDiffOn IN 𝓘(ℝ, K) ∞ ρ W ∧ ∀ y', j y' ∈ W → ρ (j y') = y'

section Universal

variable [ChartedSpace K Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth left inverses near a point. -/
theorem IsSmoothlyEmbedded.exists_retraction (h : IsSmoothlyEmbedded K IN j) (y : Y) :
    ∃ ρ : N → Y, ContMDiffAt IN 𝓘(ℝ, K) ∞ ρ (j y) ∧ ∀ᶠ y' in 𝓝 y, ρ (j y') = y' := by
  obtain ⟨ρ, W, hW, hy, hρ, hρj⟩ := h.exists_retractionOn y
  exact ⟨ρ, hρ.contMDiffAt (hW.mem_nhds hy),
    (h.isInducing.continuous.continuousAt.eventually (hW.mem_nhds hy)).mono hρj⟩

/-- **Smooth maps into an embedded manifold**, at a point. -/
theorem IsSmoothlyEmbedded.contMDiffAt_iff (h : IsSmoothlyEmbedded K IN j) {f : M → Y} {x : M} :
    ContMDiffAt I 𝓘(ℝ, K) ∞ f x ↔ ContMDiffAt I IN ∞ (j ∘ f) x := by
  refine ⟨fun hf ↦ h.contMDiff.contMDiffAt.comp x hf, fun hf ↦ ?_⟩
  have hc : ContinuousAt f x := h.isInducing.continuousAt_iff.2 hf.continuousAt
  obtain ⟨ρ, hρ, hρj⟩ := h.exists_retraction (f x)
  exact (hρ.comp x hf).congr_of_eventuallyEq
    ((hc.eventually hρj).mono fun y hy ↦ hy.symm)

/-- **Smooth maps into an embedded manifold** are the maps whose composite with the embedding is
smooth. -/
theorem IsSmoothlyEmbedded.contMDiff_iff (h : IsSmoothlyEmbedded K IN j) {f : M → Y} :
    ContMDiff I 𝓘(ℝ, K) ∞ f ↔ ContMDiff I IN ∞ (j ∘ f) :=
  forall_congr' fun _ ↦ h.contMDiffAt_iff

/-- Smooth maps from a subset into an embedded manifold. -/
theorem IsSmoothlyEmbedded.contMDiffOn_iff (h : IsSmoothlyEmbedded K IN j) {f : M → Y} {S : Set M}
    (hS : IsOpen S) :
    ContMDiffOn I 𝓘(ℝ, K) ∞ f S ↔ ContMDiffOn I IN ∞ (j ∘ f) S := by
  exact ⟨fun hf x hx ↦ (h.contMDiffAt_iff.1 (hf.contMDiffAt (hS.mem_nhds hx))).contMDiffWithinAt,
    fun hf x hx ↦ (h.contMDiffAt_iff.2 (hf.contMDiffAt (hS.mem_nhds hx))).contMDiffWithinAt⟩

/-- Smooth maps out of an embedded manifold have smooth extensions near the image points: `f` is
smooth at `y` if it agrees near `y` with `g ∘ j` for a map `g` smooth at `j(y)`. -/
theorem IsSmoothlyEmbedded.contMDiffAt_of_comp (h : IsSmoothlyEmbedded K IN j) {f : Y → M}
    {g : N → M} {y : Y} (hg : ContMDiffAt IN I ∞ g (j y)) (hfg : f =ᶠ[𝓝 y] g ∘ j) :
    ContMDiffAt 𝓘(ℝ, K) I ∞ f y :=
  (hg.comp y h.contMDiff.contMDiffAt).congr_of_eventuallyEq hfg

end Universal

/-- **The smooth structure of a subspace covered by embedded charts.** -/
theorem exists_isSmoothlyEmbedded (hj : IsInducing j)
    (h : ∀ y : Y, ∃ c : OpenPartialHomeomorph Y K, y ∈ c.source ∧ IsEmbeddedChart IN j c) :
    ∃ _ : ChartedSpace K Y, IsManifold 𝓘(ℝ, K) ∞ Y ∧ IsSmoothlyEmbedded K IN j := by
  choose c hc hcj using h
  let cs : ChartedSpace K Y :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := mem_range_self }
  have hman : IsManifold 𝓘(ℝ, K) ∞ Y := by
    refine isManifold_of_contDiffOn 𝓘(ℝ, K) ∞ Y ?_
    rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    obtain ⟨W, e, hW, he, hce⟩ := (hcj x').exists_extension
    have h1 : ContMDiffOn 𝓘(ℝ, K) 𝓘(ℝ, K) ∞ (e ∘ (j ∘ (c x).symm))
        ((c x).target ∩ (c x).symm ⁻¹' (c x').source) :=
      he.comp ((hcj x).smooth_symm.mono inter_subset_left) fun z hz ↦ (hce _ hz.2).1
    refine ((contMDiffOn_iff_contDiffOn.1 h1).mono ?_).congr ?_
    · rintro z ⟨hz, -⟩
      exact hz
    · rintro z ⟨hz, -⟩
      exact (hce _ hz.2).2
  refine ⟨cs, hman, hj, fun y ↦ ?_, fun y ↦ ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℝ, K) IN ∞ ((j ∘ (c y).symm) ∘ c y) (c y).source :=
      (hcj y).smooth_symm.comp (contMDiffOn_chart (I := 𝓘(ℝ, K)) (x := y))
        fun z hz ↦ (c y).map_source hz
    exact (h1.congr fun z hz ↦ congrArg j ((c y).left_inv hz).symm).contMDiffAt
      ((c y).open_source.mem_nhds (hc y))
  · obtain ⟨W, e, hW, he, hce⟩ := (hcj y).exists_extension
    have hy := hce y (hc y)
    obtain ⟨O, hO, hOc⟩ := hj.isOpen_iff.1 (c y).open_source
    have hOc' : ∀ z, j z ∈ O ↔ z ∈ (c y).source := fun z ↦ by rw [← hOc, mem_preimage]
    refine ⟨(c y).symm ∘ e, O ∩ (W ∩ e ⁻¹' (c y).target),
      hO.inter (he.continuousOn.isOpen_inter_preimage hW (c y).open_target),
      ⟨(hOc' y).2 (hc y), hy.1, ?_⟩, ?_, fun z hz ↦ ?_⟩
    · rw [mem_preimage, ← hy.2]
      exact (c y).map_source (hc y)
    · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, K)) (x := y)).comp
        (he.mono fun z hz ↦ hz.2.1) fun z hz ↦ hz.2.2
    · have h1 := (hOc' z).1 hz.1
      rw [comp_apply, ← (hce z h1).2]
      exact (c y).left_inv h1

/-- **The inverse function theorem at a point.** A smooth map on an open set `U` whose derivative at
`a ∈ U` is invertible restricts to a homeomorphism `T` of an open neighbourhood of `a` in `U` onto
an open set, and `T⁻¹` is smooth. -/
theorem exists_openPartialHomeomorph_of_isInvertible {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Φ : E → E'}
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hd : (fderiv ℝ Φ a).IsInvertible) :
    ∃ T : OpenPartialHomeomorph E E', a ∈ T.source ∧ T.source ⊆ U ∧ (∀ x, T x = Φ x) ∧
      ContDiffOn ℝ ∞ T.symm T.target := by
  obtain ⟨L, hL⟩ := id hd
  have ha' : ContDiffAt ℝ ∞ Φ a := hΦ.contDiffAt (hU.mem_nhds ha)
  have hΦ' : HasFDerivAt Φ (L : E →L[ℝ] E') a := by
    rw [hL]
    exact (ha'.differentiableAt (by simp)).hasFDerivAt
  have hV : IsOpen (U ∩ {x | (fderiv ℝ Φ x).IsInvertible}) :=
    (hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  let T := (ha'.toOpenPartialHomeomorph Φ hΦ' (by simp)).restrOpen _ hV
  have hTU : T.source ⊆ U := fun x hx ↦ hx.2.1
  exact ⟨T, ⟨ha'.mem_toOpenPartialHomeomorph_source hΦ' (by simp), ha, hd⟩, hTU, fun x ↦ rfl,
    T.contDiffOn_symm_of_isInvertible_fderiv (hΦ.mono hTU) fun x hx ↦ hx.2.2⟩

/-- **Regular equations.** Let `F : E → E'` be smooth near `a`, with surjective differential at `a`.
Near `a` the set `F = 0` is parametrized by an open subset `O` of a vector space `K` of dimension
`dim E - dim E'`: there are a linear map `e : E → K`, a map `σ`, smooth on `O`, and an open
neighbourhood `W` of `a` such that `e` and `σ` are inverse bijections between `W ∩ {F = 0}` and `O`.
For `F(a) = 0` the point `a` is one of these solutions. -/
theorem exists_regularParam {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [FiniteDimensional ℝ K] {F : E → E'} {a : E} {U : Set E} (hU : IsOpen U)
    (haU : a ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hs : Surjective (fderiv ℝ F a))
    (hdim : Module.finrank ℝ K + Module.finrank ℝ E' = Module.finrank ℝ E) :
    ∃ (W : Set E) (e : E →L[ℝ] K) (O : Set K) (σ : K → E), IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧ IsOpen O ∧
      ContDiffOn ℝ ∞ σ O ∧ (∀ x ∈ W, F x = 0 → e x ∈ O ∧ σ (e x) = x) ∧
      ∀ u ∈ O, σ u ∈ W ∧ F (σ u) = 0 ∧ e (σ u) = u := by
  let D := fderiv ℝ F a
  have hker : Module.finrank ℝ (LinearMap.ker (D : E →ₗ[ℝ] E')) = Module.finrank ℝ K := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] E')
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
    omega
  obtain ⟨Q, hQ⟩ := (LinearMap.ker (D : E →ₗ[ℝ] E')).exists_isCompl
  let π : E →ₗ[ℝ] K := (LinearEquiv.ofFinrankEq _ _ hker : _ →ₗ[ℝ] K) ∘ₗ
    Submodule.projectionOnto _ Q hQ
  have hπ : ∀ v, D v = 0 → π v = 0 → v = 0 := by
    intro v hv h0
    have h1 : Submodule.projectionOnto _ Q hQ v = 0 := by simpa [π] using h0
    exact congrArg Subtype.val
      ((Submodule.projectionOnto_apply_left hQ
        (⟨v, hv⟩ : LinearMap.ker (D : E →ₗ[ℝ] E'))).symm.trans
        h1)
  let e : E →L[ℝ] K := LinearMap.toContinuousLinearMap π
  let A : E →ₗ[ℝ] E' × K := (D : E →ₗ[ℝ] E').prod π
  have hA : Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hπ v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have hdimA : Module.finrank ℝ E = Module.finrank ℝ (E' × K) := by
    rw [Module.finrank_prod, ← hdim, add_comm]
  let L : E ≃L[ℝ] E' × K := (LinearEquiv.ofInjectiveOfFinrankEq A hA hdimA).toContinuousLinearEquiv
  let Φ : E → E' × K := fun x ↦ (F x, e x)
  have hΦ : ContDiffOn ℝ ∞ Φ U := hF.prodMk e.contDiff.contDiffOn
  have hΦ' : HasFDerivAt Φ (L : E →L[ℝ] E' × K) a := by
    have h1 : HasFDerivAt Φ (D.prod e) a := by
      refine HasFDerivAt.prodMk (𝕜 := ℝ) (DifferentiableAt.hasFDerivAt ?_) e.hasFDerivAt
      exact (hF.contDiffAt (hU.mem_nhds haU)).differentiableAt (by simp)
    have h2 : (L : E →L[ℝ] E' × K) = D.prod e := ContinuousLinearMap.ext fun v ↦ rfl
    rw [h2]
    exact h1
  obtain ⟨T, haT, hTU, hT, hTs⟩ :=
    exists_openPartialHomeomorph_of_isInvertible hU haU hΦ ⟨L, hΦ'.fderiv.symm⟩
  have hι : Continuous fun u : K ↦ ((0 : E'), u) := by fun_prop
  refine ⟨T.source, e, (fun u ↦ ((0 : E'), u)) ⁻¹' T.target, fun u ↦ T.symm (0, u), T.open_source,
    haT, hTU, T.open_target.preimage hι, ?_, fun x hx h0 ↦ ?_, fun u hu ↦ ?_⟩
  · exact hTs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun u hu ↦ hu
  · have h1 : T x = (0, e x) := by rw [hT, ← h0]
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, ← h1]
      exact T.map_source hx
    · beta_reduce
      rw [← h1, T.left_inv hx]
  · have h1 : Φ (T.symm (0, u)) = (0, u) := by rw [← hT, T.right_inv hu]
    exact ⟨T.map_target hu, congrArg Prod.fst h1, congrArg Prod.snd h1⟩

end TopComb
