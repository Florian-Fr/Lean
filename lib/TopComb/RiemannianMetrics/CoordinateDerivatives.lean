module

public import TopComb.RiemannianMetrics.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic

/-!
# Covariant derivatives of the coordinate vectors

Let `φ : F → M` be a coordinate system of a Riemannian manifold, which may be degenerate, and let
`dφ_z v` be the coordinate vector at `φ z` that belongs to `v`. `coordNabla I φ z u v` is the
covariant derivative of the field `dφ v` in the direction `dφ_z u`. In coordinates `(x, y)` of a
surface these are the vectors `∇_X X`, `∇_X Y = ∇_Y X` and `∇_Y Y`.

## Main results

* `alongCurve_coordVector`: the covariant derivative of `dφ v` along a curve `φ ∘ c`.
* `coordNabla_comm`: **symmetry** `∇_X Y = ∇_Y X`.
* `fderiv_coordMetric`: the derivatives of the metric coefficients.
* `two_mul_inner_coordNabla`: the **Christoffel symbols of the first kind**.
* `alongCurve_smul_coordVector_add`: the covariant derivative of a field `a X + b Y` along a curve.
* `coordNabla_one_zero`, `coordNabla_zero_one`, `coordNabla_zero_one_zero_one`: the covariant
  derivatives for `E = 1`, `F = 0`.
* `alongCurve_smul_coordVector_add_of_coeffG_eq_sq`: the resulting formula along a curve if `G` is
  the square of a function of `x`; this covers polar coordinates in the planes of constant
  curvature.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 6.2.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.RiemannianMetrics

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The covariant derivative of the coordinate vector field `dφ v` in the direction of the
coordinate vector `dφ_z u`. -/
def coordNabla (φ : F → M) (z u v : F) : TangentSpace I (φ z) :=
  (leviCivitaConnection I M).alongMap 𝓘(ℝ, F) φ (fun z ↦ coordVector I φ z v) z u

variable {φ : F → M} {z : F}

theorem coordNabla_add_left (u u' v : F) :
    coordNabla I φ z (u + u') v = coordNabla I φ z u v + coordNabla I φ z u' v :=
  map_add ((leviCivitaConnection I M).alongMap 𝓘(ℝ, F) φ (fun z ↦ coordVector I φ z v) z) u u'

theorem coordNabla_smul_left (a : ℝ) (u v : F) :
    coordNabla I φ z (a • u) v = a • coordNabla I φ z u v :=
  map_smul ((leviCivitaConnection I M).alongMap 𝓘(ℝ, F) φ (fun z ↦ coordVector I φ z v) z) a u

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The coordinate vector fields are smooth. -/
theorem contMDiffAt_coordVector {n : ℕ∞ω} (hφ : ContMDiffAt 𝓘(ℝ, F) I (n + 1) φ z) (v : F) :
    ContMDiffAt 𝓘(ℝ, F) I.tangent n
      (fun z ↦ (⟨φ z, coordVector I φ z v⟩ : TangentBundle I M)) z :=
  hφ.mfderiv_apply_sectionAlong (b := id) (s := fun _ ↦ v)
    (contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const) le_rfl

/-- The covariant derivative of the coordinate vector field `dφ v` along the curve `φ ∘ c`. -/
theorem alongCurve_coordVector {c : ℝ → F} {t : ℝ} (hφ : ContMDiffAt 𝓘(ℝ, F) I 2 φ (c t))
    (hc : DifferentiableAt ℝ c t) (v : F) :
    alongCurve (leviCivitaConnection I M) (φ ∘ c) (fun s ↦ coordVector I φ (c s) v) t =
      coordNabla I φ (c t) (deriv c t) v := by
  have h := alongMap_curveVelocity (J := 𝓘(ℝ, F)) (f := φ) (leviCivitaConnection I M)
    (fun z ↦ coordVector I φ z v) (γ := c) (t := t) hc.mdifferentiableAt
    ((contMDiffAt_coordVector (n := 1) (by simpa [one_add_one_eq_two] using hφ)
      v).mdifferentiableAt (by simp))
  rw [curveVelocity_eq_deriv] at h
  exact h.symm

/-- **Symmetry**: the covariant derivative of `dφ v` in the direction `dφ u` is the covariant
derivative of `dφ u` in the direction `dφ v`. -/
theorem coordNabla_comm (hφ : ContMDiffAt 𝓘(ℝ, F) I 2 φ z) (u v : F) :
    coordNabla I φ z u v = coordNabla I φ z v u := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have h0 : z + (0 : ℝ) • u + (0 : ℝ) • v = z := by simp
  have hφ' : ContMDiffAt 𝓘(ℝ, F) I 2 φ (z + (0 : ℝ) • u + (0 : ℝ) • v) := by rwa [h0]
  have hφ1 : ∀ᶠ w in 𝓝 (z + (0 : ℝ) • u + (0 : ℝ) • v), MDifferentiableAt 𝓘(ℝ, F) I φ w :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ').mono
      fun z hz ↦ hz.mdifferentiableAt two_ne_zero
  have hu (s r : ℝ) : HasDerivAt (fun s : ℝ ↦ z + s • u + r • v) u s := by
    simpa using (((hasDerivAt_id s).smul_const u).const_add z).add_const (r • v)
  have hv (s r : ℝ) : HasDerivAt (fun r : ℝ ↦ z + s • u + r • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add (z + s • u)
  have key := alongCurve_curveVelocity_comm (leviCivitaConnection I M)
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
    (f := fun s r ↦ φ (z + s • u + r • v)) (u := 0) (v := 0) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ContMDiffAt.comp (g := φ) ((0 : ℝ), (0 : ℝ)) hφ' (by fun_prop :
        ContDiffAt ℝ 2 (fun w : ℝ × ℝ ↦ z + w.1 • u + w.2 • v) (0, 0)).contMDiffAt)
  have e1 : ∀ᶠ r in 𝓝 (0 : ℝ), curveVelocity I (fun s : ℝ ↦ φ (z + s • u + r • v)) 0 =
      coordVector I φ (z + (0 : ℝ) • u + r • v) u := by
    filter_upwards [(hv 0 0).continuousAt.eventually hφ1] with r hr
    have := curveVelocity_comp (φ := φ) hr (hu 0 r).differentiableAt
    rwa [(hu 0 r).deriv] at this
  have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), curveVelocity I (fun r : ℝ ↦ φ (z + s • u + r • v)) 0 =
      coordVector I φ (z + s • u + (0 : ℝ) • v) v := by
    filter_upwards [(hu 0 0).continuousAt.eventually hφ1] with s hs
    have := curveVelocity_comp (φ := φ) hs (hv s 0).differentiableAt
    rwa [(hv s 0).deriv] at this
  rw [alongCurve_congr _ _ _ e1, alongCurve_congr _ _ _ e2] at key
  have k1 := alongCurve_coordVector (I := I) (c := fun r : ℝ ↦ z + (0 : ℝ) • u + r • v) (t := 0) hφ'
    (hv 0 0).differentiableAt u
  have k2 := alongCurve_coordVector (I := I) (c := fun s : ℝ ↦ z + s • u + (0 : ℝ) • v) (t := 0) hφ'
    (hu 0 0).differentiableAt v
  rw [(hv 0 0).deriv] at k1
  rw [(hu 0 0).deriv] at k2
  have h1 : coordNabla I φ (z + (0 : ℝ) • u + (0 : ℝ) • v) u v =
      coordNabla I φ (z + (0 : ℝ) • u + (0 : ℝ) • v) v u := k2.symm.trans (key.symm.trans k1)
  rwa [h0] at h1

/-- The derivatives of the metric coefficients. -/
theorem fderiv_coordMetric (hφ : ContMDiffAt 𝓘(ℝ, F) I 2 φ z) (u v w : F) :
    fderiv ℝ (fun z ↦ coordMetric I φ z v w) z u =
      inner ℝ (coordNabla I φ z u v) (coordVector I φ z w) +
        inner ℝ (coordVector I φ z v) (coordNabla I φ z u w) := by
  have h0 : z + (0 : ℝ) • u = z := by simp
  have hφ' : ContMDiffAt 𝓘(ℝ, F) I 2 φ (z + (0 : ℝ) • u) := by rwa [h0]
  have hu : HasDerivAt (fun s : ℝ ↦ z + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hs (v : F) : DifferentiableAt ℝ (sectionCoord ℝ (F := E)
      (φ ∘ fun s : ℝ ↦ z + s • u) (fun s ↦ coordVector I φ (z + s • u) v)
        (φ (z + (0 : ℝ) • u))) 0 := by
    refine differentiableAt_sectionCoord (I := I) _ _ ?_ (FiberBundle.mem_baseSet_trivializationAt' _)
    exact ((contMDiffAt_coordVector (n := 1) (by simpa [one_add_one_eq_two] using hφ')
      v).mdifferentiableAt (by simp)).comp (0 : ℝ) hu.differentiableAt.mdifferentiableAt
  have h1 := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
    (γ := φ ∘ fun s : ℝ ↦ z + s • u) (t := 0) ((hφ'.mdifferentiableAt two_ne_zero).comp (0 : ℝ)
      hu.differentiableAt.mdifferentiableAt) (hs v) (hs w)
  rw [alongCurve_coordVector (c := fun s : ℝ ↦ z + s • u) (t := 0) hφ' hu.differentiableAt v,
    alongCurve_coordVector (c := fun s : ℝ ↦ z + s • u) (t := 0) hφ' hu.differentiableAt w,
    hu.deriv] at h1
  have hg : DifferentiableAt ℝ (fun z ↦ coordMetric I φ z v w) (z + (0 : ℝ) • u) :=
    (contDiffAt_coordMetric (n := 1) (I := I) (by simpa [one_add_one_eq_two] using hφ')
      _ _).differentiableAt one_ne_zero
  have h2 := hg.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu
  have h3 : fderiv ℝ (fun z ↦ coordMetric I φ z v w) (z + (0 : ℝ) • u) u =
      inner ℝ (coordNabla I φ (z + (0 : ℝ) • u) u v) (coordVector I φ (z + (0 : ℝ) • u) w) +
        inner ℝ (coordVector I φ (z + (0 : ℝ) • u) v) (coordNabla I φ (z + (0 : ℝ) • u) u w) :=
    h2.unique h1
  rwa [h0] at h3

/-- **The Christoffel symbols of the first kind**: the scalar products of the covariant derivatives
of the coordinate vector fields with the coordinate vectors in terms of the derivatives of the
metric coefficients. -/
theorem two_mul_inner_coordNabla (hφ : ContMDiffAt 𝓘(ℝ, F) I 2 φ z) (u v w : F) :
    2 * inner ℝ (coordNabla I φ z u v) (coordVector I φ z w) =
      fderiv ℝ (fun z ↦ coordMetric I φ z v w) z u + fderiv ℝ (fun z ↦ coordMetric I φ z u w) z v -
        fderiv ℝ (fun z ↦ coordMetric I φ z u v) z w := by
  rw [fderiv_coordMetric hφ, fderiv_coordMetric hφ, fderiv_coordMetric hφ,
    coordNabla_comm hφ v u, coordNabla_comm hφ w u, coordNabla_comm hφ w v,
    real_inner_comm (coordNabla I φ z u w) (coordVector I φ z v)]
  ring

/-! ### Coordinates of a surface -/

section Surface

variable {φ : ℝ × ℝ → M} {z : ℝ × ℝ}

/-- **The covariant derivative of a field `a X + b Y` along a curve.** -/
theorem alongCurve_smul_coordVector_add {c : ℝ → ℝ × ℝ} {a b : ℝ → ℝ} {t : ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (c t)) (hc : DifferentiableAt ℝ c t)
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t) :
    alongCurve (leviCivitaConnection I M) (φ ∘ c)
      (fun s ↦ a s • coordVector I φ (c s) (1, 0) + b s • coordVector I φ (c s) (0, 1)) t =
      deriv a t • coordVector I φ (c t) (1, 0) + deriv b t • coordVector I φ (c t) (0, 1) +
        a t • coordNabla I φ (c t) (deriv c t) (1, 0) +
          b t • coordNabla I φ (c t) (deriv c t) (0, 1) := by
  have hs (v : ℝ × ℝ) : DifferentiableAt ℝ (sectionCoord ℝ (F := E)
      (φ ∘ c) (fun s ↦ coordVector I φ (c s) v) (φ (c t))) t := by
    refine differentiableAt_sectionCoord (I := I) _ _ ?_ (FiberBundle.mem_baseSet_trivializationAt' _)
    exact ((contMDiffAt_coordVector (n := 1) (by simpa [one_add_one_eq_two] using hφ)
      v).mdifferentiableAt (by simp)).comp t hc.mdifferentiableAt
  have hs' {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f t) (v : ℝ × ℝ) : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (φ ∘ c) (fun s ↦ f s • coordVector I φ (c s) v) (φ (c t))) t := by
    rw [sectionCoord_fun_smul]; exact hf.smul (hs v)
  refine (alongCurve_add _ _ _ _ (hs' ha _) (hs' hb _)).trans ?_
  have h1 := alongCurve_smul (leviCivitaConnection I M) (φ ∘ c)
    (fun s ↦ coordVector I φ (c s) (1, 0)) a ha (hs _)
  have h2 := alongCurve_smul (leviCivitaConnection I M) (φ ∘ c)
    (fun s ↦ coordVector I φ (c s) (0, 1)) b hb (hs _)
  rw [alongCurve_coordVector hφ hc] at h1 h2
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  module

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A tangent vector of a surface is determined by its scalar products with the coordinate vectors
of a nondegenerate coordinate system. -/
theorem eq_smul_coordVector_add (hdim : Module.finrank ℝ E = 2)
    (hinj : Function.Injective (coordVector I φ z)) (hE : coeffE I φ z = 1) (hF : coeffF I φ z = 0)
    {w : TangentSpace I (φ z)} {a b : ℝ} (h1 : inner ℝ w (coordVector I φ z (1, 0)) = a)
    (h2 : inner ℝ w (coordVector I φ z (0, 1)) = b * coeffG I φ z) :
    w = a • coordVector I φ z (1, 0) + b • coordVector I φ z (0, 1) := by
  have hsurj : Function.Surjective (coordVector I φ z) :=
    have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_prod, Module.finrank_self]; exact hdim.symm)).1 hinj
  rw [← sub_eq_zero]
  obtain ⟨v, hv⟩ := hsurj (w - (a • coordVector I φ z (1, 0) + b • coordVector I φ z (0, 1)))
  have h4 : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
  nth_rw 2 [← hv]
  have e1 : inner ℝ (coordVector I φ z (1, 0)) (coordVector I φ z (1, 0)) = 1 := hE
  have e2 : inner ℝ (coordVector I φ z (1, 0)) (coordVector I φ z (0, 1)) = 0 := hF
  have e3 : inner ℝ (coordVector I φ z (0, 1)) (coordVector I φ z (1, 0)) = 0 :=
    (real_inner_comm _ _).trans hF
  have e4 : inner ℝ (coordVector I φ z (0, 1)) (coordVector I φ z (0, 1)) = coeffG I φ z := rfl
  rw [h4, map_add, map_smul, map_smul]
  simp only [inner_add_right, inner_smul_right, inner_sub_left, inner_add_left,
    real_inner_smul_left, h1, h2, e1, e2, e3, e4]
  ring

omit [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem fderiv_eq_zero_of_eq {f : ℝ × ℝ → ℝ} {k : ℝ} (hf : ∀ᶠ w in 𝓝 z, f w = k)
    (v : ℝ × ℝ) : fderiv ℝ f z v = 0 := by
  have : f =ᶠ[𝓝 z] fun _ ↦ k := hf
  rw [this.fderiv_eq, fderiv_fun_const]; rfl

variable (hdim : Module.finrank ℝ E = 2) (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ z)
  (hinj : Function.Injective (coordVector I φ z)) (hE : ∀ᶠ w in 𝓝 z, coeffE I φ w = 1)
  (hF : ∀ᶠ w in 𝓝 z, coeffF I φ w = 0)
include hdim hinj hE hF hφ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] hdim hφ hinj hF in
private theorem fderiv_coeffE_eq (v : ℝ × ℝ) :
    fderiv ℝ (fun z ↦ coordMetric I φ z (1, 0) (1, 0)) z v = 0 :=
  fderiv_eq_zero_of_eq hE v

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] hdim hφ hinj hE in
private theorem fderiv_coeffF_eq (v : ℝ × ℝ) :
    fderiv ℝ (fun z ↦ coordMetric I φ z (1, 0) (0, 1)) z v = 0 :=
  fderiv_eq_zero_of_eq hF v

/-- If `E = 1` and `F = 0`, then `∇_X X = 0`. -/
theorem coordNabla_one_zero : coordNabla I φ z (1, 0) (1, 0) = 0 := by
  have h1 := two_mul_inner_coordNabla hφ (1, 0) (1, 0) (1, 0)
  have h2 := two_mul_inner_coordNabla hφ (1, 0) (1, 0) (0, 1)
  rw [fderiv_coeffE_eq hE] at h1
  rw [fderiv_coeffF_eq hF, fderiv_coeffE_eq hE] at h2
  refine (eq_smul_coordVector_add hdim hinj hE.self_of_nhds hF.self_of_nhds (a := 0) (b := 0)
    (by linarith) (by linarith)).trans ?_
  rw [zero_smul, zero_smul, add_zero]

/-- If `E = 1` and `F = 0`, then `∇_X Y = ∇_Y X = (G_x / 2 G) Y`. -/
theorem coordNabla_zero_one : coordNabla I φ z (1, 0) (0, 1) =
    (fderiv ℝ (coeffG I φ) z (1, 0) / (2 * coeffG I φ z)) • coordVector I φ z (0, 1) := by
  have hG := coeffG_pos hinj
  have hF' : ∀ᶠ w in 𝓝 z, coordMetric I φ w (0, 1) (1, 0) = 0 :=
    hF.mono fun w hw ↦ coordMetric_comm.trans hw
  have h1 := two_mul_inner_coordNabla hφ (1, 0) (0, 1) (1, 0)
  have h2 : 2 * inner ℝ (coordNabla I φ z (1, 0) (0, 1)) (coordVector I φ z (0, 1)) =
    fderiv ℝ (coeffG I φ) z (1, 0) + _ - _ := two_mul_inner_coordNabla hφ (1, 0) (0, 1) (0, 1)
  rw [fderiv_coeffE_eq hE, fderiv_coeffF_eq hF, fderiv_eq_zero_of_eq hF'] at h1
  rw [fderiv_coeffF_eq hF] at h2
  refine (eq_smul_coordVector_add hdim hinj hE.self_of_nhds hF.self_of_nhds (a := 0)
    (b := fderiv ℝ (coeffG I φ) z (1, 0) / (2 * coeffG I φ z))
    (by linarith) (by field_simp; linarith)).trans ?_
  rw [zero_smul, zero_add]

/-- If `E = 1` and `F = 0`, then `∇_Y Y = - (G_x / 2) X + (G_y / 2 G) Y`. -/
theorem coordNabla_zero_one_zero_one : coordNabla I φ z (0, 1) (0, 1) =
    -(fderiv ℝ (coeffG I φ) z (1, 0) / 2) • coordVector I φ z (1, 0) +
      (fderiv ℝ (coeffG I φ) z (0, 1) / (2 * coeffG I φ z)) • coordVector I φ z (0, 1) := by
  have hG := coeffG_pos hinj
  have hF' : ∀ᶠ w in 𝓝 z, coordMetric I φ w (0, 1) (1, 0) = 0 :=
    hF.mono fun w hw ↦ coordMetric_comm.trans hw
  have h1 : 2 * inner ℝ (coordNabla I φ z (0, 1) (0, 1)) (coordVector I φ z (1, 0)) =
    _ + _ - fderiv ℝ (coeffG I φ) z (1, 0) := two_mul_inner_coordNabla hφ (0, 1) (0, 1) (1, 0)
  have h2 : 2 * inner ℝ (coordNabla I φ z (0, 1) (0, 1)) (coordVector I φ z (0, 1)) =
    fderiv ℝ (coeffG I φ) z (0, 1) + fderiv ℝ (coeffG I φ) z (0, 1) -
      fderiv ℝ (coeffG I φ) z (0, 1) := two_mul_inner_coordNabla hφ (0, 1) (0, 1) (0, 1)
  rw [fderiv_eq_zero_of_eq hF'] at h1
  exact eq_smul_coordVector_add hdim hinj hE.self_of_nhds hF.self_of_nhds
    (by linarith) (by field_simp; linarith)

omit hdim hφ hinj hE hF

/-- **Covariant derivatives in coordinates with `E = 1`, `F = 0` and `G = g(x)²`.** The covariant
derivative of the field `a X + b Y` along the curve `(x(t), y(t))` is
`(a' - g g' y' b) X + (b' + (g' / g) (x' b + y' a)) Y`. -/
theorem alongCurve_smul_coordVector_add_of_coeffG_eq_sq (hdim : Module.finrank ℝ E = 2)
    {c : ℝ → ℝ × ℝ} {a b g : ℝ → ℝ} {t g' : ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 φ (c t)) (hinj : Function.Injective (coordVector I φ (c t)))
    (hE : ∀ᶠ w in 𝓝 (c t), coeffE I φ w = 1) (hF : ∀ᶠ w in 𝓝 (c t), coeffF I φ w = 0)
    (hG : ∀ᶠ w in 𝓝 (c t), coeffG I φ w = g w.1 ^ 2) (hg : HasDerivAt g g' (c t).1)
    (hc : DifferentiableAt ℝ c t) (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t) :
    alongCurve (leviCivitaConnection I M) (φ ∘ c)
      (fun s ↦ a s • coordVector I φ (c s) (1, 0) + b s • coordVector I φ (c s) (0, 1)) t =
      (deriv a t - g (c t).1 * g' * ((deriv c t).2 * b t)) • coordVector I φ (c t) (1, 0) +
        (deriv b t + g' / g (c t).1 * ((deriv c t).1 * b t + (deriv c t).2 * a t)) •
          coordVector I φ (c t) (0, 1) := by
  have hG0 := coeffG_pos hinj
  have hG1 : coeffG I φ (c t) = g (c t).1 ^ 2 := hG.self_of_nhds
  have hg0 : g (c t).1 ≠ 0 := fun h ↦ by rw [hG1, h] at hG0; simp at hG0
  have hd : HasFDerivAt (coeffG I φ)
      ((2 * g (c t).1 * g') • ContinuousLinearMap.fst ℝ ℝ ℝ) (c t) := by
    have h1 : HasDerivAt (fun x ↦ g x ^ 2) (2 * g (c t).1 * g') (c t).1 := by
      simpa using hg.fun_pow 2
    exact (h1.comp_hasFDerivAt (c t) hasFDerivAt_fst).congr_of_eventuallyEq hG
  have h1 := coordNabla_one_zero hdim hφ hinj hE hF
  have h2 := coordNabla_zero_one hdim hφ hinj hE hF
  have h3 := coordNabla_zero_one_zero_one hdim hφ hinj hE hF
  have h4 : coordNabla I φ (c t) (0, 1) (1, 0) = _ := (coordNabla_comm hφ _ _).trans h2
  have e1 : ((2 * g (c t).1 * g') • ContinuousLinearMap.fst ℝ ℝ ℝ) ((1, 0) : ℝ × ℝ) =
      2 * g (c t).1 * g' := by simp
  have e2 : ((2 * g (c t).1 * g') • ContinuousLinearMap.fst ℝ ℝ ℝ) ((0, 1) : ℝ × ℝ) = 0 := by simp
  rw [hd.fderiv, hG1, e1] at h2 h3 h4
  rw [e2] at h3
  have hu : deriv c t = (deriv c t).1 • ((1, 0) : ℝ × ℝ) + (deriv c t).2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [alongCurve_smul_coordVector_add hφ hc ha hb]
  have h5 : coordNabla I φ (c t) (deriv c t) (1, 0) =
      ((deriv c t).2 * (g' / g (c t).1)) • coordVector I φ (c t) (0, 1) := by
    rw [hu, coordNabla_add_left, coordNabla_smul_left, coordNabla_smul_left, h1, h4, ← hu, smul_zero,
      zero_add, smul_smul]
    congr 1
    field_simp
  have h6 : coordNabla I φ (c t) (deriv c t) (0, 1) =
      (-((deriv c t).2 * (g (c t).1 * g'))) • coordVector I φ (c t) (1, 0) +
        ((deriv c t).1 * (g' / g (c t).1)) • coordVector I φ (c t) (0, 1) := by
    rw [hu, coordNabla_add_left, coordNabla_smul_left, coordNabla_smul_left, h2, h3, ← hu,
      zero_div, zero_smul, add_zero, smul_smul, smul_smul, add_comm]
    congr 2
    · ring
    · field_simp
  rw [h5, h6]
  module

end Surface

end TopComb.RiemannianMetrics
