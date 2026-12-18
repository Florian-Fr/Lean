module

public import TauCeti.Analysis.Fredholm.LevelSet.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

/-!
# Regular level sets of smooth maps between finite-dimensional spaces

A level set `{Φ = c}` of a `C^∞` map `Φ : V → F` between finite-dimensional real normed
spaces is *regular* if the derivative of `Φ` is onto at each of its points (`IsRegularLevel`).
TauCeti's implicit-function atlas (`TauCeti.levelSetChartedSpace`) then makes it a `C^∞`
manifold modelled on `Fin n → ℝ`, `n = dim V - dim F`.

* `IsRegularLevel.chartedSpace`, `IsRegularLevel.isManifold`: the atlas and its smoothness;
* `IsRegularLevel.contMDiff_coe`: the inclusion into `V` is `C^∞`;
* `IsRegularLevel.injective_tangentMap_and_range`: its differential at `z` is injective with range
  `ker DΦ(z)`, so the inclusion is an immersion;
* `IsRegularLevel.contMDiff_codRestrict`: a `C^m` map into `V` with values in the level set is
  `C^m` into the level set (the argument of TauCeti's `ContMDiff.codRestrict_levelSet`).
-/

noncomputable section

open Set Function Module
open scoped ContDiff Manifold

namespace TopComb.Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Regular level.** `Φ` is `C^∞` and its derivative is onto at every point of `{Φ = c}`. -/
structure IsRegularLevel (Φ : V → F) (c : F) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  surjective : ∀ x, Φ x = c → Surjective (fderiv ℝ Φ x)

namespace IsRegularLevel

variable {Φ : V → F} {c : F}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] in
theorem hasStrictFDerivAt (h : IsRegularLevel Φ c) (x : V) :
    HasStrictFDerivAt Φ (fderiv ℝ Φ x) x :=
  h.contDiff.contDiffAt.hasStrictFDerivAt
    (h.contDiff.differentiable (by simp) x).hasFDerivAt (by simp)

omit [FiniteDimensional ℝ F] in
/-- The derivative at a point of the level set has index `dim V - dim F`. -/
theorem index_eq (h : IsRegularLevel Φ c) {n : ℕ} (hn : finrank ℝ V - finrank ℝ F = n) {x : V}
    (hx : Φ x = c) : (fderiv ℝ Φ x).index = n := by
  rw [← ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ (h.surjective x hx)]
  have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ Φ x : V →ₗ[ℝ] F)
  rw [LinearMap.range_eq_top.2 (h.surjective x hx), finrank_top] at hrn
  omega

/-- The atlas of implicit-function charts on a regular level set, modelled on `Fin n → ℝ` with
`n = dim V - dim F` (TauCeti's `levelSetChartedSpace`). -/
@[instance_reducible]
def chartedSpace (h : IsRegularLevel Φ c) (n : ℕ) (hn : finrank ℝ V - finrank ℝ F = n) :
    ChartedSpace (Fin n → ℝ) {x | Φ x = c} :=
  TauCeti.levelSetChartedSpace (fun x _ => h.hasStrictFDerivAt x)
    (fun _ _ => ContinuousLinearMap.isFredholm_of_finiteDimensional _) h.surjective
    (fun _ hx => h.index_eq hn hx)

/-- **A regular level set is a `C^∞` manifold** of dimension `dim V - dim F`. -/
theorem isManifold (h : IsRegularLevel Φ c) (n : ℕ) (hn : finrank ℝ V - finrank ℝ F = n) :
    letI := h.chartedSpace n hn
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {x | Φ x = c} :=
  TauCeti.isManifold_levelSet (fun x _ => h.hasStrictFDerivAt x)
    (fun _ _ => ContinuousLinearMap.isFredholm_of_finiteDimensional _) h.surjective
    (fun _ hx => h.index_eq hn hx) fun _ _ => h.contDiff.contDiffAt

/-- The inclusion of a regular level set is `C^∞`. -/
theorem contMDiff_coe (h : IsRegularLevel Φ c) (n : ℕ) (hn : finrank ℝ V - finrank ℝ F = n) :
    letI := h.chartedSpace n hn
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : {x | Φ x = c} → V) :=
  TauCeti.contMDiff_coe_levelSet (fun x _ => h.hasStrictFDerivAt x)
    (fun _ _ => ContinuousLinearMap.isFredholm_of_finiteDimensional _) h.surjective
    (fun _ hx => h.index_eq hn hx) fun _ _ => h.contDiff.contDiffAt

/-- **Maps into a regular level set.** A `C^m` map into `V` with values in the level set is a
`C^m` map into the level set. In the chart at a point `z` the map is an affine map of `V` composed
with the given map. (This is the argument of TauCeti's `ContMDiff.codRestrict_levelSet`.) -/
theorem contMDiff_codRestrict (h : IsRegularLevel Φ c) (n : ℕ)
    (hn : finrank ℝ V - finrank ℝ F = n) {E' H M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M]
    [ChartedSpace H M] {m : ℕ∞ω} {g : M → V} (hg : ContMDiff I 𝓘(ℝ, V) m g)
    (hgc : ∀ y, Φ (g y) = c) :
    letI := h.chartedSpace n hn
    ContMDiff I 𝓘(ℝ, Fin n → ℝ) m (fun y ↦ (⟨g y, hgc y⟩ : {x | Φ x = c})) := by
  let _ := h.chartedSpace n hn
  intro y
  rw [contMDiffAt_iff_target]
  refine ⟨(hg.continuous.subtype_mk _).continuousAt, ?_⟩
  set z : {x | Φ x = c} := ⟨g y, hgc y⟩
  have hFred := fun x (_ : x ∈ {x | Φ x = c}) =>
    ContinuousLinearMap.isFredholm_of_finiteDimensional (fderiv ℝ Φ x)
  set K := (fderiv ℝ Φ z.1).kerModelEquiv (hFred z.1 z.2).finite_ker
    ((ContinuousLinearMap.finrank_ker_eq_iff_index_eq (fderiv ℝ Φ z.1)
      (h.surjective z.1 z.2)).2 (h.index_eq hn z.2))
  set P := Classical.choose (hFred z.1 z.2).closedComplemented_ker
  have hchart : (extChartAt 𝓘(ℝ, Fin n → ℝ) z ∘ fun y ↦ (⟨g y, hgc y⟩ : {x | Φ x = c})) =
      fun y' ↦ ((K : (fderiv ℝ Φ z.1).ker →L[ℝ] Fin n → ℝ).comp P) (g y' - g y) := by
    funext y'
    rw [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply,
      id_eq]
    have hc := TauCeti.levelSetChartedSpace_chartAt (fun x _ => h.hasStrictFDerivAt x) hFred
      h.surjective (fun _ hx => h.index_eq hn hx) z
    erw [hc, TauCeti.levelSetChartAt_apply, TauCeti.levelSetChart_apply]
    rfl
  rw [hchart]
  have hA : ContDiff ℝ m fun v : V ↦ ((K : (fderiv ℝ Φ z.1).ker →L[ℝ] Fin n → ℝ).comp P)
      (v - g y) :=
    ((K : (fderiv ℝ Φ z.1).ker →L[ℝ] Fin n → ℝ).comp P).contDiff.comp
      (contDiff_id.sub contDiff_const)
  exact ((contMDiff_iff_contDiff.2 hA).comp hg).contMDiffAt

/-- An inclusion of a submodule composed with a linear equivalence is injective, with range the
submodule. -/
private theorem subtypeL_comp_symm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Submodule ℝ W} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : G →L[ℝ] W}
    (hL : ∃ e : K ≃L[ℝ] G, L = K.subtypeL.comp (e.symm : G →L[ℝ] K)) :
    Injective L ∧ L.range = K := by
  obtain ⟨e, rfl⟩ := hL
  refine ⟨fun v v' h => e.symm.injective (Subtype.ext h), ?_⟩
  ext u
  refine ⟨?_, fun hu => ⟨e ⟨u, hu⟩, by simp⟩⟩
  rintro ⟨v, rfl⟩
  exact Subtype.prop _

/-- The differential at `z` of the inclusion of a regular level set, as a linear map into `V`. -/
def tangentMap (h : IsRegularLevel Φ c) (n : ℕ) (hn : finrank ℝ V - finrank ℝ F = n)
    (z : {x | Φ x = c}) : (Fin n → ℝ) →L[ℝ] V :=
  letI := h.chartedSpace n hn
  mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V) (Subtype.val : {x | Φ x = c} → V) z

/-- **Tangent spaces.** The differential of the inclusion of a regular level set at `z` is
injective with range `ker DΦ(z)`. -/
theorem injective_tangentMap_and_range (h : IsRegularLevel Φ c) (n : ℕ)
    (hn : finrank ℝ V - finrank ℝ F = n) (z : {x | Φ x = c}) :
    Injective (h.tangentMap n hn z) ∧ (h.tangentMap n hn z).range = (fderiv ℝ Φ z).ker := by
  let _i := h.chartedSpace n hn
  have hd := (TauCeti.hasMFDerivAt_coe_levelSet (fun x _ => h.hasStrictFDerivAt x)
    (fun _ _ => ContinuousLinearMap.isFredholm_of_finiteDimensional _) h.surjective
    (fun _ hx => h.index_eq hn hx) z).mfderiv
  exact subtypeL_comp_symm ⟨_, hd⟩

end IsRegularLevel

end TopComb.Manifold
