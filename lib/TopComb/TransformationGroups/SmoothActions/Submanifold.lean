module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Submanifolds with components of different dimension

A subset `A` of a smooth manifold `M` is a submanifold if around each of its points there is a
smooth chart of `M` in which `A` is a linear subspace. The dimension of the subspace may depend on
the point. This is the notion of submanifold used by T. tom Dieck, *Transformation Groups*,
Proposition I.5.13 (p. 42), for the sets of points of one orbit type.

* `IsSubmanifoldAt IM A x d`: near `x` the set `A` is a submanifold of dimension `d`;
* `IsSmoothSubmanifold IM A`: `A` is a submanifold, with components of possibly different dimension;
* `isSubmanifoldAt_submodule`: linear subspaces;
* `isSubmanifoldAt_prod`: the subsets `N × L` of `N × V`, for a subspace `L` of `V`;
* `IsSubmanifoldAt.of_isLocalDiffeomorphAt`: submanifolds are carried along local diffeomorphisms;
* `IsSubmanifoldAt.eventually`: the dimension is locally constant;
* `IsSubmanifoldAt.dim_unique`: the dimension at a point of `A` is well defined.
-/

@[expose] public section

noncomputable section

open Set Topology Function Manifold Module Filter

open scoped ContDiff Manifold

namespace TopComb

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The subset `A` of the smooth manifold `M` is a submanifold of dimension `d` near the point `x`:
there is a smooth chart `f` of `M` around `x`, with values in the model space `ℝⁿ` of `M`, and a
linear subspace `L` of `ℝⁿ` of dimension `d`, such that near `x` the points of `A` are the points
`z` with `f(z) ∈ L`. -/
def IsSubmanifoldAt (A : Set M) (x : M) (d : ℕ) : Prop :=
  ∃ (f : M → EM) (L : Submodule ℝ EM), IsLocalDiffeomorphAt IM 𝓘(ℝ, EM) ∞ f x ∧
    finrank ℝ L = d ∧ ∀ᶠ z in 𝓝 x, z ∈ A ↔ f z ∈ L

/-- **Submanifolds.** The subset `A` of the smooth manifold `M` is a submanifold, whose components
may have different dimensions: near each of its points, `A` is given in a suitable smooth chart of
`M` by a linear subspace. -/
def IsSmoothSubmanifold (A : Set M) : Prop :=
  ∀ x ∈ A, ∃ d : ℕ, IsSubmanifoldAt IM A x d

variable {IM}

/-- A linear subspace `L` of a normed space is a submanifold of dimension `dim L`. -/
theorem isSubmanifoldAt_submodule (L : Submodule ℝ EM) (v : EM) :
    IsSubmanifoldAt 𝓘(ℝ, EM) (L : Set EM) v (finrank ℝ L) :=
  ⟨id, L, (Diffeomorph.refl 𝓘(ℝ, EM) EM ∞).isLocalDiffeomorph v, rfl, .of_forall fun _ ↦ Iff.rfl⟩

/-- For a manifold `N` of dimension `n` and a subspace `L` of a vector space `V`, the subset
`N × L` of `N × V` is a submanifold of dimension `n + dim L`. -/
theorem isSubmanifoldAt_prod {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [FiniteDimensional ℝ EN] {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    [IN.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : Submodule ℝ V) (p : N × V) :
    IsSubmanifoldAt (IN.prod 𝓘(ℝ, V)) {q : N × V | q.2 ∈ L} p (finrank ℝ EN + finrank ℝ L) := by
  refine ⟨extChartAt (IN.prod 𝓘(ℝ, V)) p, Submodule.prod ⊤ L, ?_, ?_, ?_⟩
  · refine TauCeti.isLocalDiffeomorphAt_extChartAt (mem_extChartAt_source p) ?_
    rw [(isOpen_extChartAt_target (I := IN.prod 𝓘(ℝ, V)) p).interior_eq]
    exact mem_extChartAt_target p
  · rw [(Submodule.prodEquiv ⊤ L).finrank_eq, finrank_prod, finrank_top]
  · refine .of_forall fun z ↦ ?_
    simp

namespace IsSubmanifoldAt

variable {A : Set M} {x : M} {d : ℕ}

/-- The property of being a submanifold near `x` depends only on the points of `A` near `x`. -/
theorem congr (h : IsSubmanifoldAt IM A x d) {B : Set M} (hB : ∀ᶠ z in 𝓝 x, z ∈ A ↔ z ∈ B) :
    IsSubmanifoldAt IM B x d := by
  obtain ⟨f, L, hf, hL, hA⟩ := h
  exact ⟨f, L, hf, hL, by filter_upwards [hA, hB] with z h1 h2 using h2.symm.trans h1⟩

/-- **The dimension of a submanifold is locally constant.** -/
theorem eventually (h : IsSubmanifoldAt IM A x d) : ∀ᶠ y in 𝓝 x, IsSubmanifoldAt IM A y d := by
  obtain ⟨f, L, hf, hL, hA⟩ := h
  filter_upwards [hf.eventually, hA.eventually_nhds] with y h1 h2 using ⟨f, L, h1, hL, h2⟩

section Transfer

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- **Submanifolds and local diffeomorphisms.** Let `g : N → M` be a local diffeomorphism at `p`.
If `B ⊆ N` is a submanifold of dimension `d` near `p` and, near `p`, the points of `B` are the
points `q` with `g(q) ∈ A`, then `A` is a submanifold of dimension `d` near `g(p)`. -/
theorem of_isLocalDiffeomorphAt {B : Set N} {p : N}
    (h : IsSubmanifoldAt IN B p d) {g : N → M}
    (hg : IsLocalDiffeomorphAt IN IM ∞ g p) (hB : ∀ᶠ q in 𝓝 p, q ∈ B ↔ g q ∈ A) :
    IsSubmanifoldAt IM A (g p) d := by
  obtain ⟨f, L, hf, hL, hfB⟩ := h
  -- The differential of `g` identifies the model spaces.
  let e : EN ≃L[ℝ] EM := hg.mfderivToContinuousLinearEquiv (by simp)
  have hinv := hg.localInverse_isLocalDiffeomorphAt
  have hgp : hg.localInverse (g p) = p := hg.localInverse_left_inv hg.localInverse_mem_target
  have hfe : IsLocalDiffeomorphAt IM 𝓘(ℝ, EM) ∞ (e ∘ f ∘ hg.localInverse) (g p) := by
    have h1 : IsLocalDiffeomorphAt IN 𝓘(ℝ, EM) ∞ (e ∘ f) (hg.localInverse (g p)) := by
      rw [hgp]
      exact hf.comp (hg := e.toDiffeomorph.isLocalDiffeomorph _)
    exact hinv.comp (hg := h1)
  refine ⟨e ∘ f ∘ hg.localInverse, L.map e.toLinearEquiv.toLinearMap, hfe, ?_, ?_⟩
  · rw [← hL]
    exact (e.toLinearEquiv.submoduleMap L).finrank_eq.symm
  · have ht : Tendsto hg.localInverse (𝓝 (g p)) (𝓝 p) := by
      have h := hg.continuousAt_localInverse
      rwa [ContinuousAt, hgp] at h
    filter_upwards [ht.eventually hB, ht.eventually hfB,
      hg.localInverse_eventuallyEq_right] with z h1 h2 h3
    have h3' : g (hg.localInverse z) = z := h3
    rw [h3'] at h1
    rw [← h1, h2]
    exact (Submodule.mem_map_equiv (e := e.toLinearEquiv) (p := L)
      (x := e (f (hg.localInverse z)))).trans (by simp) |>.symm

end Transfer

/-- A subspace that is mapped into a subspace near a point is mapped into it by the differential. -/
private theorem fderiv_mem_of_eventually {T : EM → EM} {a : EM} (hT : DifferentiableAt ℝ T a)
    {L L' : Submodule ℝ EM} [FiniteDimensional ℝ EM] (ha : a ∈ L)
    (h : ∀ᶠ z in 𝓝 a, z ∈ L → T z ∈ L') {v : EM} (hv : v ∈ L) : fderiv ℝ T a v ∈ L' := by
  have hline : HasDerivAt (fun t : ℝ ↦ a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hc : Tendsto (fun t : ℝ ↦ a + t • v) (𝓝 0) (𝓝 a) := by
    simpa using hline.continuousAt.tendsto
  have hd : HasDerivAt (fun t : ℝ ↦ T (a + t • v)) (fderiv ℝ T a v) 0 := by
    have h1 : HasFDerivAt T (fderiv ℝ T a) (a + (0 : ℝ) • v) := by simpa using hT.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hline
  have hTa : T a ∈ L' := (h.self_of_nhds) ha
  have hcl : IsClosed (L' : Set EM) := L'.isClosed_of_finiteDimensional
  refine hcl.mem_of_tendsto hd.tendsto_slope ?_
  filter_upwards [nhdsWithin_le_nhds (hc.eventually h)] with t ht
  have h1 : T (a + t • v) ∈ L' := ht (L.add_mem ha (L.smul_mem t hv))
  rw [slope_def_module]
  exact L'.smul_mem _ (L'.sub_mem h1 (by simpa using hTa))

private theorem dim_le [FiniteDimensional ℝ EM] {d' : ℕ} (hx : x ∈ A)
    (h : IsSubmanifoldAt IM A x d) (h' : IsSubmanifoldAt IM A x d') : d ≤ d' := by
  obtain ⟨f, L, hf, rfl, hA⟩ := h
  obtain ⟨f', L', hf', rfl, hA'⟩ := h'
  have hfx : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  have hT : IsLocalDiffeomorphAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ (f' ∘ hf.localInverse) (f x) :=
    hf.localInverse_isLocalDiffeomorphAt.comp (hg := by rw [hfx]; exact hf')
  have hd : DifferentiableAt ℝ (f' ∘ hf.localInverse) (f x) :=
    (hT.mdifferentiableAt (by simp)).differentiableAt
  have ht : Tendsto hf.localInverse (𝓝 (f x)) (𝓝 x) := by
    have h := hf.continuousAt_localInverse
    rwa [ContinuousAt, hfx] at h
  have hmap : ∀ v ∈ L, fderiv ℝ (f' ∘ hf.localInverse) (f x) v ∈ L' := fun v hv ↦ by
    refine fderiv_mem_of_eventually hd (hA.self_of_nhds.1 hx) ?_ hv
    filter_upwards [ht.eventually hA, ht.eventually hA', hf.localInverse_eventuallyEq_right]
      with z h1 h2 h3 hz
    have h3' : f (hf.localInverse z) = z := h3
    rw [h3'] at h1
    exact h2.1 (h1.2 hz)
  have hinj : Injective (fderiv ℝ (f' ∘ hf.localInverse) (f x)) := by
    have h1 := (hT.isInvertible_mfderiv (by simp)).injective
    rwa [mfderiv_eq_fderiv] at h1
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℝ (f' ∘ hf.localInverse) (f x)).toLinearMap.restrict hmap)
    fun v w hvw ↦ Subtype.ext (hinj (congrArg Subtype.val hvw))

/-- **The dimension of a submanifold at one of its points is well defined.** -/
theorem dim_unique [FiniteDimensional ℝ EM] {d' : ℕ} (hx : x ∈ A)
    (h : IsSubmanifoldAt IM A x d) (h' : IsSubmanifoldAt IM A x d') : d = d' :=
  le_antisymm (dim_le hx h h') (dim_le hx h' h)

/-- The dimension of a submanifold is at most the dimension of the manifold. -/
theorem dim_le_finrank [FiniteDimensional ℝ EM] (h : IsSubmanifoldAt IM A x d) :
    d ≤ finrank ℝ EM := by
  obtain ⟨-, L, -, rfl, -⟩ := h
  exact L.finrank_le

end IsSubmanifoldAt

end TopComb
