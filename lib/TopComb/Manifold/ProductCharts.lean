module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Mixed second derivatives in product charts

For a map `f : M × N → G` on a product of manifolds modelled on normed spaces `E` and `F`, the
coordinate expression `z ↦ f (e.symm z.1, e'.symm z.2)` in a pair of charts `e` of `M` and `e'` of
`N` changes, under a change of the pair of charts, by precomposition with a product map
`α × β` of transition maps. This file collects what such a change does to the mixed second
derivative `∂²/∂x∂y`, which depends only on the first derivatives of `α` and `β`.

## Main results

* `TopComb.fderiv_fderiv_prodMap_apply`: the mixed second derivative of `g ∘ (α × β)` at `(a, b)`
  on the pair `(u, 0)`, `(0, v)` is that of `g` at `(α a, β b)` on `(Dα u, 0)`, `(0, Dβ v)`.
* `TopComb.contDiffAt_comp_prod_symm_of_mem_maximalAtlas`: a `C^n` map on `M × N` is `C^n` in
  every pair of charts of the maximal atlases.

The transition maps `e₂.symm.trans e₁` themselves are treated in TauCeti
(`TauCeti.contDiffAt_symm_trans_of_mem_maximalAtlas`, `TauCeti.exists_hasFDerivAt_symm_trans`).
-/

@[expose] public section

noncomputable section

open Filter Topology Set Manifold ContDiff

namespace TopComb

section Calculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F F' G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The mixed second derivative of a map that agrees near `(a, b)` with `g ∘ (α × β)`: on the pair
`(u, 0)`, `(0, v)` it is the second derivative of `g` at `(α a, β b)` on `(Dα u, 0)`,
`(0, Dβ v)`. -/
theorem fderiv_fderiv_prodMap_apply {g : E × F → G} {α : E' → E} {β : F' → F}
    {h : E' × F' → G} {a : E'} {b : F'} (hg : ContDiffAt 𝕜 2 g (α a, β b))
    (hα : ContDiffAt 𝕜 2 α a) (hβ : ContDiffAt 𝕜 2 β b)
    (hh : h =ᶠ[𝓝 (a, b)] fun z => g (α z.1, β z.2)) (u : E') (v : F') :
    fderiv 𝕜 (fderiv 𝕜 h) (a, b) (0, v) (u, 0) =
      fderiv 𝕜 (fderiv 𝕜 g) (α a, β b) (0, fderiv 𝕜 β b v) (fderiv 𝕜 α a u, 0) := by
  set k : E' × F' → G := fun z => g (α z.1, β z.2) with hk_def
  set p : E' × F' := (a, b)
  rw [hh.fderiv.fderiv_eq]
  -- `k` is `C²` at `p`, so `fderiv k` is differentiable there.
  have hk : ContDiffAt 𝕜 2 k p :=
    hg.comp p ((hα.comp p contDiffAt_fst).prodMk (hβ.comp p contDiffAt_snd))
  have hDk : DifferentiableAt 𝕜 (fderiv 𝕜 k) p :=
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set D := fderiv 𝕜 (fderiv 𝕜 k) p
  let ev := ContinuousLinearMap.apply 𝕜 G ((u, 0) : E' × F')
  have hF : HasFDerivAt (fun z => fderiv 𝕜 k z (u, 0)) (ev ∘L D) p :=
    ev.hasFDerivAt.comp p hDk.hasFDerivAt
  -- Near `p`, the first derivative of `k` in the direction `(u, 0)` is computed by the chain rule.
  have hgev : ∀ᶠ q in 𝓝 (α a, β b), ContDiffAt 𝕜 2 g q := hg.eventually (by simp)
  have hαev : ∀ᶠ ξ in 𝓝 a, ContDiffAt 𝕜 2 α ξ := hα.eventually (by simp)
  have hβev : ∀ᶠ η in 𝓝 b, ContDiffAt 𝕜 2 β η := hβ.eventually (by simp)
  have hcont : ContinuousAt (fun z : E' × F' => (α z.1, β z.2)) p :=
    ((hα.continuousAt.comp continuousAt_fst).prodMk (hβ.continuousAt.comp continuousAt_snd))
  have hfirst : (fun z => fderiv 𝕜 k z (u, 0)) =ᶠ[𝓝 p]
      fun z => fderiv 𝕜 g (α z.1, β z.2) (fderiv 𝕜 α z.1 u, 0) := by
    filter_upwards [hcont.eventually hgev, continuousAt_fst.eventually hαev,
      continuousAt_snd.eventually hβev] with z hz₁ hz₂ hz₃
    have hd : HasFDerivAt k (fderiv 𝕜 g (α z.1, β z.2) ∘L
        ((fderiv 𝕜 α z.1 ∘L ContinuousLinearMap.fst 𝕜 E' F').prod
          (fderiv 𝕜 β z.2 ∘L ContinuousLinearMap.snd 𝕜 E' F'))) z :=
      (hz₁.differentiableAt (by norm_num)).hasFDerivAt.comp z
        (((hz₂.differentiableAt (by norm_num)).hasFDerivAt.comp z (hasFDerivAt_fst)).prodMk
          ((hz₃.differentiableAt (by norm_num)).hasFDerivAt.comp z (hasFDerivAt_snd)))
    rw [hd.fderiv]
    simp
  have hF' := hF.congr_of_eventuallyEq hfirst.symm
  -- Restricting to the slice `{a} × F'` computes the derivative in the direction `(0, v)`.
  have hslice := hF'.comp b (hasFDerivAt_prodMk_right a b)
  have hDg : DifferentiableAt 𝕜 (fderiv 𝕜 g) (α a, β b) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let ev' := ContinuousLinearMap.apply 𝕜 G ((fderiv 𝕜 α a u, 0) : E × F)
  have hslice' : HasFDerivAt (fun η => fderiv 𝕜 g (α a, β η) (fderiv 𝕜 α a u, 0))
      (ev' ∘L (fderiv 𝕜 (fderiv 𝕜 g) (α a, β b) ∘L
        ((0 : F' →L[𝕜] E).prod (fderiv 𝕜 β b)))) b :=
    ev'.hasFDerivAt.comp b (hDg.hasFDerivAt.comp b
      ((hasFDerivAt_const (α a) b).prodMk
        ((hβ.differentiableAt (by norm_num)).hasFDerivAt)))
  have := congrArg (fun L : F' →L[𝕜] G => L v) (hslice.unique hslice')
  simpa [ev, ev'] using this

end Calculus

section Charts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {n : ℕ∞ω}

/-- A map on `M × N` that is `C^n` at `(x, y)` is `C^n` at `(e x, e' y)` in every pair of charts
`e`, `e'` of the maximal atlases of `M` and `N` at `x` and `y`. -/
theorem contDiffAt_comp_prod_symm_of_mem_maximalAtlas [IsManifold 𝓘(𝕜, E) n M]
    [IsManifold 𝓘(𝕜, F) n N] {f : M × N → G} {x : M} {y : N}
    (hf : ContMDiffAt (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) n f (x, y))
    {e : OpenPartialHomeomorph M E} {e' : OpenPartialHomeomorph N F}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(𝕜, F) n N) (hx : x ∈ e.source)
    (hy : y ∈ e'.source) :
    ContDiffAt 𝕜 n (fun z : E × F => f (e.symm z.1, e'.symm z.2)) (e x, e' y) := by
  rw [← contMDiffAt_iff_contDiffAt]
  have h₁ : ContMDiffAt 𝓘(𝕜, E × F) 𝓘(𝕜, E) n (fun z : E × F => e.symm z.1) (e x, e' y) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)).comp (e x, e' y)
      (contDiff_fst.contMDiff.contMDiffAt)
  have h₂ : ContMDiffAt 𝓘(𝕜, E × F) 𝓘(𝕜, F) n (fun z : E × F => e'.symm z.2) (e x, e' y) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he' (e'.map_source hy)).comp (e x, e' y)
      (contDiff_snd.contMDiff.contMDiffAt)
  exact hf.comp_of_eq (h₁.prodMk h₂) (by simp [e.left_inv hx, e'.left_inv hy])

end Charts

end TopComb
