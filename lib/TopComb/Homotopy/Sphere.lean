module

public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Unit spheres of finite-dimensional normed spaces

The program models spheres as unit spheres `Metric.sphere (0 : E) 1` of finite-dimensional real
normed spaces, for any norm (sup norms for the cube model of balls, Euclidean norms for TauCeti's
`π_n(Sⁿ)`). This file provides:

* `TopComb.unitSphereHomeomorph`: a continuous linear equivalence `E ≃L[ℝ] F` induces a homeomorphism
  of unit spheres, `x ↦ ‖L x‖⁻¹ • L x` (radial projection). In particular all unit spheres of
  spaces of the same finite dimension are homeomorphic, whatever the norms.
* `TopComb.nullhomotopic_of_subsingleton_homotopyGroup`: a map `Sⁿ → Y`, `n ≥ 1`, out of the unit
  sphere of an `(n+1)`-dimensional normed space is null-homotopic when `π_n(Y)` is trivial at its
  base point. For the Euclidean sphere this is TauCeti's
  `HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere`; the general case is transported along
  `unitSphereHomeomorph`.
* `TopComb.nullhomotopic_sphere_of_lt`: every map from an `n`-sphere to an `m`-sphere with
  `1 ≤ n < m` is null-homotopic (TauCeti's `subsingleton_homotopyGroup_sphere_of_lt`).

These are the facts behind `LowConnStmt` (`lib/TopComb/Homotopy/LowConn.lean`, [Sk17 §4]).
-/

namespace TopComb

open Metric Set ContinuousMap Module

section Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial map `x ↦ ‖L x‖⁻¹ • L x` sends the unit sphere of `E` to the unit sphere of `F`. -/
theorem norm_inv_smul_map_mem_sphere (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    ‖L x‖⁻¹ • L x ∈ sphere (0 : F) 1 := by
  have hx : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hL : L x ≠ 0 := by simpa using hx
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hL)]

/-- **Unit spheres of linearly equivalent normed spaces are homeomorphic**, by radial projection
`x ↦ ‖L x‖⁻¹ • L x`. -/
noncomputable def unitSphereHomeomorph (L : E ≃L[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun x := ⟨‖L x‖⁻¹ • L x, norm_inv_smul_map_mem_sphere L x⟩
  invFun y := ⟨‖L.symm y‖⁻¹ • L.symm y, norm_inv_smul_map_mem_sphere L.symm y⟩
  left_inv x := by
    ext
    have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hL : ‖L x‖ ≠ 0 := by
      simpa using ne_zero_of_mem_unit_sphere x
    simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul, norm_inv, norm_norm,
      hx, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hL, one_smul]
  right_inv y := by
    ext
    have hy : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have hL : ‖L.symm y‖ ≠ 0 := by
      simpa using ne_zero_of_mem_unit_sphere y
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, norm_smul, norm_inv, norm_norm,
      hy, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hL, one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ x : sphere (0 : E) 1, ‖L x‖ ≠ 0 := fun x => by
      simpa using ne_zero_of_mem_unit_sphere x
    exact ((continuous_norm.comp (L.continuous.comp continuous_subtype_val)).inv₀ h).smul
      (L.continuous.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ y : sphere (0 : F) 1, ‖L.symm y‖ ≠ 0 := fun y => by
      simpa using ne_zero_of_mem_unit_sphere y
    exact ((continuous_norm.comp (L.symm.continuous.comp continuous_subtype_val)).inv₀ h).smul
      (L.symm.continuous.comp continuous_subtype_val)

end Radial

section Null

variable {Y : Type*} [TopologicalSpace Y]

/-- A map out of the Euclidean `n`-sphere, `n ≥ 1`, is null-homotopic when `π_n` of the target is
trivial at the image of the north pole. -/
theorem nullhomotopic_of_subsingleton_euclidean {n : ℕ} [NeZero n]
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Y))
    (h : Subsingleton (HomotopyGroup (Fin n) Y (f (TauCeti.sphereNorthPole n)))) :
    f.Nullhomotopic := by
  set x := f (TauCeti.sphereNorthPole n)
  set p := (GenLoop.sphereEquiv n Y x).symm ⟨f, rfl⟩
  have hp : GenLoop.toSphere p = f := by
    have := congrArg Subtype.val ((GenLoop.sphereEquiv n Y x).apply_symm_apply ⟨f, rfl⟩)
    rwa [GenLoop.coe_sphereEquiv_apply] at this
  rw [← hp]
  exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).1
    (@Subsingleton.elim _ h _ _)

/-- **Maps out of an `n`-sphere into a space with trivial `π_n` are null-homotopic** (`n ≥ 1`),
for the unit sphere of any `(n+1)`-dimensional real normed space. -/
theorem nullhomotopic_of_subsingleton_homotopyGroup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} [NeZero n] (hE : finrank ℝ E = n + 1)
    (f : C(sphere (0 : E) 1, Y)) (h : ∀ y : Y, Subsingleton (HomotopyGroup (Fin n) Y y)) :
    f.Nullhomotopic := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let e := unitSphereHomeomorph L
  have h' : (f.comp ⟨e.symm, e.symm.continuous⟩).Nullhomotopic :=
    nullhomotopic_of_subsingleton_euclidean _ (h _)
  have hf : f = (f.comp ⟨e.symm, e.symm.continuous⟩).comp ⟨e, e.continuous⟩ := by
    ext x
    simp
  rw [hf]
  exact h'.comp_left _

/-- **Every map `Sⁿ → Sᵐ` with `1 ≤ n < m` is null-homotopic**, for unit spheres of real normed
spaces of dimensions `n + 1` and `m + 1` (any norms). -/
theorem nullhomotopic_sphere_of_lt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = m + 1)
    (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) : f.Nullhomotopic := by
  have : NeZero n := ⟨by omega⟩
  exact nullhomotopic_of_subsingleton_homotopyGroup hE f fun y =>
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt hF (by simpa using hnm) y

end Null

end TopComb
