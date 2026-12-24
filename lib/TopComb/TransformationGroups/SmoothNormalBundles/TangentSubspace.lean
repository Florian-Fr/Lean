module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TopComb.TransformationGroups.SmoothActions.Submanifold

/-!
# The tangent spaces of a submanifold

Let `A` be a subset of the smooth manifold `M` and `x ∈ A`. The tangent space `T_x A ⊆ T_x M` is
defined here as the span of the velocities at `0` of the curves in `M` that pass through `x` at the
time `0` and lie in `A` near this time. If `A` is a submanifold in the sense of
`IsSubmanifoldAt` (its components may have different dimensions), given near `x` by the points `z`
with `f(z) ∈ L`, for a chart `f` and a linear subspace `L`, then `T_x A` is the preimage of `L`
under the differential of `f` at `x`; in particular its dimension is the dimension of `A` at `x`.

* `subsetTangentSpace IM A x`: the tangent space `T_x A`;
* `mem_subsetTangentSpace_iff`: its description in a chart;
* `IsSubmanifoldAt.finrank_subsetTangentSpace`: its dimension;
* `mfderiv_mem_subsetTangentSpace`: a differentiable map that maps `A` into `B` near `x` maps
  `T_x A` into the tangent space of `B`; `mfderiv_mem_subsetTangentSpace_iff`: local
  diffeomorphisms.
-/

@[expose] public section

noncomputable section

open Set Topology Function Manifold Module Filter

open scoped ContDiff Manifold

namespace TopComb

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The tangent space `T_x A` at `x` of a subset `A` of the manifold `M`: the subspace of `T_x M`
spanned by the velocities at the time `0` of the curves in `M` that pass through `x` at the time `0`
and lie in `A` near this time. -/
def subsetTangentSpace (A : Set M) (x : M) : Submodule ℝ (TangentSpace IM x) :=
  Submodule.span ℝ {v | ∃ γ : ℝ → M, γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ A) ∧
    MDifferentiableAt 𝓘(ℝ, ℝ) IM γ 0 ∧ (mfderiv 𝓘(ℝ, ℝ) IM γ 0 (1 : ℝ) : EM) = v}

variable {IM}

/-- The tangent space `T_x A` depends only on the points of `A` near `x`. -/
theorem subsetTangentSpace_congr {A B : Set M} {x : M} (h : ∀ᶠ z in 𝓝 x, z ∈ A ↔ z ∈ B) :
    subsetTangentSpace IM A x = subsetTangentSpace IM B x := by
  have key : ∀ A B : Set M, (∀ᶠ z in 𝓝 x, z ∈ A ↔ z ∈ B) →
      subsetTangentSpace IM A x ≤ subsetTangentSpace IM B x := by
    refine fun A B h ↦ Submodule.span_mono ?_
    rintro v ⟨γ, h0, hγ, hd, hv⟩
    refine ⟨γ, h0, ?_, hd, hv⟩
    have ht : Tendsto γ (𝓝 0) (𝓝 x) := h0 ▸ hd.continuousAt
    filter_upwards [hγ, ht.eventually h] with t h1 h2 using h2.1 h1
  exact le_antisymm (key A B h) (key B A (h.mono fun _ hz ↦ hz.symm))

section Maps

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- If the differentiable map `g` maps the points of `A` near `x` into `B`, then its differential
maps the tangent space `T_x A` into the tangent space of `B` at `g(x)`. -/
theorem mfderiv_mem_subsetTangentSpace {A : Set M} {B : Set N} {x : M} {g : M → N}
    (hg : MDifferentiableAt IM IN g x) (hAB : ∀ᶠ z in 𝓝 x, z ∈ A → g z ∈ B)
    {v : TangentSpace IM x} (hv : v ∈ subsetTangentSpace IM A x) :
    mfderiv IM IN g x v ∈ subsetTangentSpace IN B (g x) := by
  have hle : subsetTangentSpace IM A x ≤
      (subsetTangentSpace IN B (g x)).comap (mfderiv IM IN g x).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨γ, rfl, hγ, hd, hv⟩
    refine Submodule.subset_span ⟨g ∘ γ, rfl, ?_, hg.comp (0 : ℝ) hd, ?_⟩
    · have ht : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hd.continuousAt
      filter_upwards [hγ, ht.eventually hAB] with t h1 h2 using h2 h1
    · refine (mfderiv_comp_apply (0 : ℝ) hg hd (1 : ℝ)).trans ?_
      exact congrArg (fun w : EM ↦ (mfderiv IM IN g (γ 0) w : EN)) hv
  exact hle hv

/-- **Tangent spaces and local diffeomorphisms.** Let `g` be a local diffeomorphism at `x` and
suppose that, near `x`, the points of `A` are the points `z` with `g(z) ∈ B`. Then `v ∈ T_x M` is
tangent to `A` exactly when `dg(v)` is tangent to `B`. -/
theorem mfderiv_mem_subsetTangentSpace_iff {A : Set M} {B : Set N} {x : M} {g : M → N}
    (hg : IsLocalDiffeomorphAt IM IN ∞ g x) (hAB : ∀ᶠ z in 𝓝 x, z ∈ A ↔ g z ∈ B)
    {v : TangentSpace IM x} :
    mfderiv IM IN g x v ∈ subsetTangentSpace IN B (g x) ↔ v ∈ subsetTangentSpace IM A x := by
  refine ⟨fun h ↦ ?_, mfderiv_mem_subsetTangentSpace (hg.mdifferentiableAt (by simp))
    (hAB.mono fun _ hz ↦ hz.1)⟩
  have hinv := hg.localInverse_isLocalDiffeomorphAt
  have hgx : hg.localInverse (g x) = x := hg.localInverse_left_inv hg.localInverse_mem_target
  have ht : Tendsto hg.localInverse (𝓝 (g x)) (𝓝 x) := by
    have h := hg.continuousAt_localInverse
    rwa [ContinuousAt, hgx] at h
  have h1 := mfderiv_mem_subsetTangentSpace (A := B) (B := A)
    (hinv.mdifferentiableAt (by simp)) (by
      filter_upwards [ht.eventually hAB, hg.localInverse_eventuallyEq_right] with z h1 h2 hz
      have h2' : g (hg.localInverse z) = z := h2
      exact h1.2 (by rwa [h2'])) h
  have h2 : (mfderiv IN IM hg.localInverse (g x) (mfderiv IM IN g x v) : EM) = v := by
    refine (mfderiv_comp_apply x (hinv.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) v).symm.trans ?_
    have h3 : (mfderiv IM IM (hg.localInverse ∘ g) x : EM →L[ℝ] EM) = mfderiv IM IM id x :=
      hg.localInverse_eventuallyEq_left.mfderiv_eq
    exact (congrArg (fun T : EM →L[ℝ] EM ↦ T v) h3).trans
      (congrArg (fun T : EM →L[ℝ] EM ↦ T v) (mfderiv_id (I := IM) (x := x)))
  have h4 : ∀ (y : M) (w : EM), y = x → (w : EM) ∈ (subsetTangentSpace IM A y : Submodule ℝ EM) →
      w ∈ (subsetTangentSpace IM A x : Submodule ℝ EM) := by
    rintro y w rfl hw
    exact hw
  have h5 := h4 _ _ hgx h1
  exact h2 ▸ h5

end Maps

private theorem mem_of_velocity [FiniteDimensional ℝ EM] {L : Submodule ℝ EM} {γ : ℝ → EM} {v : EM}
    (h0 : γ 0 ∈ L) (hγ : ∀ᶠ t in 𝓝 0, γ t ∈ L) (hd : HasDerivAt γ v 0) : v ∈ L := by
  have hcl : IsClosed (L : Set EM) := L.isClosed_of_finiteDimensional
  refine hcl.mem_of_tendsto hd.tendsto_slope ?_
  filter_upwards [nhdsWithin_le_nhds hγ] with t ht
  rw [slope_def_module]
  exact L.smul_mem _ (L.sub_mem ht h0)

private theorem velocity_line (a v : EM) :
    ∃ γ : ℝ → EM, γ 0 = a ∧ (∀ t, γ t = a + t • v) ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) γ 0 ∧
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) γ 0 (1 : ℝ) : EM) = v := by
  have hline : HasDerivAt (fun t : ℝ ↦ a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  refine ⟨fun t ↦ a + t • v, by simp, fun _ ↦ rfl, hline.differentiableAt.mdifferentiableAt, ?_⟩
  exact (congrArg (fun T : ℝ →L[ℝ] EM ↦ T 1) hline.hasFDerivAt.hasMFDerivAt.mfderiv).trans
    (one_smul ℝ v)

/-- The tangent space of a linear subspace `L` of a finite-dimensional space at a point of `L`
is `L`. -/
theorem subsetTangentSpace_submodule [FiniteDimensional ℝ EM] (L : Submodule ℝ EM) {a : EM}
    (ha : a ∈ L) : (subsetTangentSpace 𝓘(ℝ, EM) (L : Set EM) a : Submodule ℝ EM) = L := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    fun (v : EM) (hv : v ∈ L) ↦ Submodule.subset_span ?_
  · rintro v ⟨γ, h0, hγ, hd, hv⟩
    refine mem_of_velocity (EM := EM) (L := L) (h0 ▸ ha) hγ ?_
    have h1 := hd.differentiableAt.hasFDerivAt.hasDerivAt
    have h2 : (fderiv ℝ γ 0 1 : EM) = v :=
      (congrArg (fun T : ℝ →L[ℝ] EM ↦ T 1)
        hd.differentiableAt.hasFDerivAt.hasMFDerivAt.mfderiv).symm.trans hv
    exact h2 ▸ h1
  · obtain ⟨γ, h0, h1, hd, hv'⟩ := velocity_line a v
    refine ⟨γ, h0, .of_forall fun t ↦ ?_, hd, hv'⟩
    rw [h1]
    exact L.add_mem ha (L.smul_mem t hv)

/-- **The tangent space of a submanifold in a chart.** Let `f` be a local diffeomorphism at `x ∈ A`
with values in the model space such that, near `x`, the points of `A` are the points `z` with
`f(z) ∈ L`. Then `v ∈ T_x M` is tangent to `A` exactly when `df(v) ∈ L`. -/
theorem mem_subsetTangentSpace_iff [FiniteDimensional ℝ EM] {A : Set M} {x : M} (hx : x ∈ A)
    {f : M → EM} (hf : IsLocalDiffeomorphAt IM 𝓘(ℝ, EM) ∞ f x) {L : Submodule ℝ EM}
    (hA : ∀ᶠ z in 𝓝 x, z ∈ A ↔ f z ∈ L) {v : TangentSpace IM x} :
    v ∈ subsetTangentSpace IM A x ↔ (mfderiv IM 𝓘(ℝ, EM) f x v : EM) ∈ L := by
  rw [← mfderiv_mem_subsetTangentSpace_iff (B := (L : Set EM)) hf hA]
  have h := subsetTangentSpace_submodule L (hA.self_of_nhds.1 hx)
  exact (SetLike.ext_iff.1 h _)

/-- The dimension of the tangent space at a point `x ∈ A` of a submanifold of dimension `d` near
`x` is `d`. -/
theorem IsSubmanifoldAt.finrank_subsetTangentSpace [FiniteDimensional ℝ EM] {A : Set M} {x : M}
    {d : ℕ} (h : IsSubmanifoldAt IM A x d) (hx : x ∈ A) :
    finrank ℝ (subsetTangentSpace IM A x) = d := by
  obtain ⟨f, L, hf, rfl, hA⟩ := h
  let e : EM ≃L[ℝ] EM := hf.mfderivToContinuousLinearEquiv (by simp)
  have hS : (subsetTangentSpace IM A x : Submodule ℝ EM) = L.comap e.toLinearEquiv.toLinearMap := by
    ext v
    exact mem_subsetTangentSpace_iff hx hf hA
  have h1 : finrank ℝ (subsetTangentSpace IM A x) =
      finrank ℝ (L.comap e.toLinearEquiv.toLinearMap) := congrArg (fun S : Submodule ℝ EM ↦
        finrank ℝ S) hS
  rw [h1, Submodule.comap_equiv_eq_map_symm]
  exact (e.toLinearEquiv.symm.submoduleMap L).finrank_eq.symm

end TopComb
