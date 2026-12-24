module

public import TopComb.TransformationGroups.CircleDegrees.RadialMaps
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The degree of a map between the unit spheres of complex vector spaces

A complex vector space has a canonical orientation, and complex linear isometries preserve it.
Therefore a map `S(V) → S(W)` between unit spheres of complex inner product spaces of the same
finite dimension has a degree.

* `TopComb.RadialMap.degree_ofIsometry_complex`: complex linear isometries `V → V` have degree `1`.
* `TopComb.RadialMap.complexDegree`: the degree of a radial map `V → W`, by definition the degree
  after an identification of `V` and `W` with `ℂⁿ` by complex linear isometries. It is `1` for
  `V = W = 0` and, by convention, `0` if the dimensions are different.
* `TopComb.RadialMap.complexDegree_eq`: independence of the identification.
* `TopComb.complexSphereDegree`: the degree of a map `S(V) → S(W)`.
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb

/-- A complex linear isometry as a real linear isometry. -/
def realIsometry {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (e : V ≃ₗᵢ[ℂ] W) : V ≃ₗᵢ[ℝ] W where
  toLinearEquiv := e.toLinearEquiv.restrictScalars ℝ
  norm_map' := e.norm_map

/-- The real isometry given by a complex isometry has the same values. -/
@[simp]
theorem realIsometry_apply {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (e : V ≃ₗᵢ[ℂ] W) (v : V) :
    realIsometry e v = e v := rfl

/-- A complex linear isometry between spaces of the same finite dimension. -/
def isometryOfFinrankEq {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (h : finrank ℂ V = finrank ℂ W) : V ≃ₗᵢ[ℂ] W :=
  ((stdOrthonormalBasis ℂ V).reindex (finCongr h)).repr.trans (stdOrthonormalBasis ℂ W).repr.symm

namespace RadialMap

variable {V W X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

/-- A complex linear isometry `V → V` preserves the orientation: its degree is `1`. -/
theorem degree_ofIsometry_complex (e : V ≃ₗᵢ[ℂ] V) : (ofIsometry (realIsometry e)).degree = 1 := by
  rcases subsingleton_or_nontrivial V with h | h
  · exact degree_of_subsingleton _
  have hd : 0 < LinearMap.det ((realIsometry e).toLinearIsometry.toLinearMap) := by
    have h1 : (realIsometry e).toLinearIsometry.toLinearMap =
        (e.toLinearEquiv : V →ₗ[ℂ] V).restrictScalars ℝ := rfl
    rw [h1, LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
    refine Complex.normSq_pos.2 ?_
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det e.toLinearEquiv).ne_zero
  let _ : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  rw [degree_eq_sphereDegree]
  refine Eq.trans ?_ (ContinuousMap.sphereDegree_unitSphereMap (E := V)
    (realIsometry e).toLinearIsometry |>.trans ?_)
  · exact congrArg ContinuousMap.sphereDegree (ContinuousMap.ext fun x ↦ Subtype.ext
      ((realIsometry e).toLinearIsometry.coe_unitSphereMap_apply x).symm)
  · rw [sign_pos hd]
    rfl

/-- **The degree of a radial map `V → W`** of complex inner product spaces of the same finite
dimension `n`: its degree after an identification of `V` and `W` with `ℂⁿ` by complex linear
isometries. For `n = 0` the degree is `1`. If the dimensions are different, it is `0` by
convention. -/
def complexDegree (f : RadialMap V W) : ℤ :=
  if h : finrank ℂ W = finrank ℂ V then
    (((ofIsometry (realIsometry ((stdOrthonormalBasis ℂ W).reindex (finCongr h)).repr)).comp
      f).comp (ofIsometry (realIsometry (stdOrthonormalBasis ℂ V).repr).symm)).degree
  else 0

/-- **Independence of the identification.** Let `i : V → X` and `i' : W → X` be real linear
isometries onto the same space such that `i'⁻¹ ∘ i` is complex linear. Then the degree of `f` is the
degree of `i' ∘ f ∘ i⁻¹`. -/
theorem complexDegree_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (J : V ≃ₗᵢ[ℂ] W) (i : V ≃ₗᵢ[ℝ] X) (i' : W ≃ₗᵢ[ℝ] X)
    (hJ : ∀ v, i' (J v) = i v) (f : RadialMap V W) :
    f.complexDegree = (((ofIsometry i').comp f).comp (ofIsometry i.symm)).degree := by
  have h : finrank ℂ W = finrank ℂ V := J.toLinearEquiv.finrank_eq.symm
  let e := (stdOrthonormalBasis ℂ V).repr
  let e' := ((stdOrthonormalBasis ℂ W).reindex (finCongr h)).repr
  let A := ((ofIsometry (realIsometry e')).comp f).comp (ofIsometry (realIsometry e).symm)
  let u := (e'.symm.trans J.symm).trans e
  have hA : f.complexDegree = A.degree := dite_eq_left h
  have hB : ((ofIsometry (realIsometry u)).comp A).degree =
      (((ofIsometry i').comp f).comp (ofIsometry i.symm)).degree := by
    refine degree_conj (i.symm.trans (realIsometry e)) _ _ fun x ↦ ?_
    change e (J.symm (e'.symm (e' (f (e.symm (e (i.symm x))))))) = e (i.symm (i' (f (i.symm x))))
    rw [e.symm_apply_apply, e'.symm_apply_apply]
    congr 1
    apply i.injective
    rw [i.apply_symm_apply, ← hJ, J.apply_symm_apply]
  rw [hA, ← hB, degree_comp, degree_ofIsometry_complex, one_mul]

/-- The degree is `0` between spaces of different dimensions. -/
theorem complexDegree_of_finrank_ne (h : finrank ℂ W ≠ finrank ℂ V) (f : RadialMap V W) :
    f.complexDegree = 0 := dite_eq_right h

/-- For the space `0` the degree is `1`. -/
theorem complexDegree_of_subsingleton [Subsingleton V] [Subsingleton W] (f : RadialMap V W) :
    f.complexDegree = 1 := by
  have h : finrank ℂ W = finrank ℂ V := by rw [finrank_zero_of_subsingleton,
    finrank_zero_of_subsingleton]
  have : Subsingleton (EuclideanSpace ℂ (Fin (finrank ℂ V))) :=
    (stdOrthonormalBasis ℂ V).repr.symm.toEquiv.subsingleton
  exact (dite_eq_left h).trans (degree_of_subsingleton _)

/-- The degree is multiplicative, for spaces of the same dimension. -/
theorem complexDegree_comp (hVW : finrank ℂ V = finrank ℂ W) (hWX : finrank ℂ W = finrank ℂ X)
    (g : RadialMap W X) (f : RadialMap V W) :
    (g.comp f).complexDegree = g.complexDegree * f.complexDegree := by
  let e := (stdOrthonormalBasis ℂ V).repr
  let J := isometryOfFinrankEq hVW
  let J' := isometryOfFinrankEq hWX
  let i := realIsometry e
  let i' := realIsometry (J.symm.trans e)
  let i'' := realIsometry (J'.symm.trans (J.symm.trans e))
  have h1 : ∀ v, i' (J v) = i v := fun v ↦ congrArg e (J.symm_apply_apply v)
  have h2 : ∀ w, i'' (J' w) = i' w := fun w ↦
    congrArg (fun y ↦ e (J.symm y)) (J'.symm_apply_apply w)
  rw [complexDegree_eq (J.trans J') i i'' (fun v ↦ (h2 (J v)).trans (h1 v)),
    complexDegree_eq J i i' h1, complexDegree_eq J' i' i'' h2, ← degree_comp]
  congr 1
  ext x
  simp

/-- Complex linear isometries have degree `1`. -/
theorem complexDegree_ofIsometry (e : V ≃ₗᵢ[ℂ] W) :
    (ofIsometry (realIsometry e)).complexDegree = 1 := by
  let e₀ := (stdOrthonormalBasis ℂ V).repr
  rw [complexDegree_eq e (realIsometry e₀) (realIsometry (e.symm.trans e₀))
    fun v ↦ congrArg e₀ (e.symm_apply_apply v)]
  refine (congrArg degree (RadialMap.ext fun x ↦ ?_)).trans degree_id
  change e₀ (e.symm (e (e₀.symm x))) = x
  rw [e.symm_apply_apply, e₀.apply_symm_apply]

/-- The identity has degree `1`. -/
@[simp]
theorem complexDegree_id : (id V).complexDegree = 1 :=
  complexDegree_ofIsometry (LinearIsometryEquiv.refl ℂ V)

/-- The degree does not change under complex linear isometries of the source and of the target. -/
theorem complexDegree_congr {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [FiniteDimensional ℂ V'] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    [FiniteDimensional ℂ W'] (a : V ≃ₗᵢ[ℂ] V') (b : W ≃ₗᵢ[ℂ] W') (f : RadialMap V W)
    (g : RadialMap V' W') (h : ∀ v, g (a v) = b (f v)) : g.complexDegree = f.complexDegree := by
  have ha := a.toLinearEquiv.finrank_eq
  have hb := b.toLinearEquiv.finrank_eq
  by_cases hd : finrank ℂ W = finrank ℂ V
  · have key : g.comp (ofIsometry (realIsometry a)) = (ofIsometry (realIsometry b)).comp f :=
      RadialMap.ext h
    have h1 := congrArg complexDegree key
    rwa [complexDegree_comp ha (by omega), complexDegree_comp (by omega) hb,
      complexDegree_ofIsometry, complexDegree_ofIsometry, mul_one, one_mul] at h1
  · rw [complexDegree_of_finrank_ne hd, complexDegree_of_finrank_ne (by omega)]

/-- For maps `V → V` the degree is the homological degree on the unit sphere. -/
theorem complexDegree_eq_degree {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (f : RadialMap V V) : f.complexDegree = f.degree := by
  let e := realIsometry (stdOrthonormalBasis ℂ V).repr
  rw [complexDegree_eq (.refl ℂ V) e e fun _ ↦ rfl]
  exact degree_conj e _ _ fun x ↦ by simp

end RadialMap

section Sphere

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The degree of a map `S(V) → S(W)`** between the unit spheres of complex inner product spaces
of the same finite dimension, for the canonical orientations of complex vector spaces. It is `1` if
the spheres are empty, and `0`, by convention, if the dimensions are different. -/
def complexSphereDegree (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) : ℤ :=
  (RadialMap.ofSphereMap f).complexDegree

/-- For self-maps of `S(V)`, `V ≠ 0`, the degree is the homological degree. -/
theorem complexSphereDegree_eq_sphereDegree {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (f : C(sphere (0 : V) 1, sphere (0 : V) 1)) : complexSphereDegree f = f.sphereDegree := by
  rw [complexSphereDegree, RadialMap.complexDegree_eq_degree, RadialMap.degree_ofSphereMap]

/-- Homotopic maps have the same degree. -/
theorem complexSphereDegree_eq_of_homotopic {f g : C(sphere (0 : V) 1, sphere (0 : W) 1)}
    (h : f.Homotopic g) : complexSphereDegree f = complexSphereDegree g := by
  by_cases hd : finrank ℂ W = finrank ℂ V
  swap
  · rw [complexSphereDegree, complexSphereDegree, RadialMap.complexDegree_of_finrank_ne hd,
      RadialMap.complexDegree_of_finrank_ne hd]
  let J := isometryOfFinrankEq hd.symm
  let e := (stdOrthonormalBasis ℂ V).repr
  have key (φ : C(sphere (0 : V) 1, sphere (0 : W) 1)) := RadialMap.complexDegree_eq J
    (realIsometry e) (realIsometry (J.symm.trans e)) (fun v ↦ congrArg e (J.symm_apply_apply v))
    (RadialMap.ofSphereMap φ)
  rw [complexSphereDegree, complexSphereDegree, key, key]
  rcases subsingleton_or_nontrivial (EuclideanSpace ℂ (Fin (finrank ℂ V))) with hn | hn
  · rw [RadialMap.degree_of_subsingleton, RadialMap.degree_of_subsingleton]
  rw [RadialMap.degree_eq_sphereDegree, RadialMap.degree_eq_sphereDegree]
  refine ContinuousMap.Homotopic.sphereDegree_eq ?_
  have h2 (φ : C(sphere (0 : V) 1, sphere (0 : W) 1)) :
      (((RadialMap.ofIsometry (realIsometry (J.symm.trans e))).comp (RadialMap.ofSphereMap φ)).comp
        (RadialMap.ofIsometry (realIsometry e).symm)).sphereMap =
      (RadialMap.ofIsometry (realIsometry (J.symm.trans e))).sphereMap.comp
        (φ.comp (RadialMap.ofIsometry (realIsometry e).symm).sphereMap) := by
    ext1 x
    exact Subtype.ext (congrArg (J.symm.trans e)
      (RadialMap.ofSphereMap_coe φ ((RadialMap.ofIsometry (realIsometry e).symm).sphereMap x)))
  rw [h2, h2]
  exact (ContinuousMap.Homotopic.refl _).comp (h.comp (ContinuousMap.Homotopic.refl _))

end Sphere

end TopComb
