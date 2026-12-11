module

public import TopComb.Rips.Angular
public import TauCeti.Analysis.InnerProductSpace.Hemisphere
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Equatorial coordinates and meridian distances on the unit sphere -/

@[expose] public section

noncomputable section
namespace GHSpheres.Equator

open TopComb.Rips Metric
open scoped RealInnerProductSpace

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- North pole in the final coordinate. -/
def pole (n : ℕ) : S (n+1) := ⟨EuclideanSpace.single (Fin.last (n+1)) 1, by simp⟩

/-- Orthogonal coordinates on the equatorial hyperplane. -/
def coordinates (n : ℕ) : Ambient (n+1) ≃ₗᵢ[ℝ] (ℝ ∙ (pole n).val)ᗮ := by
  letI : Fact (Module.finrank ℝ (Ambient (n+2)) = (n+1)+1) := ⟨by simp⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (n+1) (nz (pole n))).repr.symm

def inclusion (n : ℕ) : Ambient (n+1) →ₗᵢ[ℝ] Ambient (n+2) :=
  (ℝ ∙ (pole n).val)ᗮ.subtypeₗᵢ.comp (coordinates n).toLinearIsometry

def point (n : ℕ) (y : S n) : S (n+1) :=
  ⟨inclusion n y.val, mem_sphere_zero_iff_norm.mpr ((inclusion n).norm_map y.val |>.trans (unit y))⟩

@[simp] theorem coe_point (n : ℕ) (y : S n) : (point n y).val = inclusion n y.val := rfl

theorem angle_eq (n : ℕ) (y z : S n) : θ (point n y) (point n z) = θ y z := by
  rw [angle_formula,angle_formula,coe_point,coe_point,(inclusion n).inner_map_map]

theorem inner_pole (n : ℕ) (v : Ambient (n+1)) : ⟪inclusion n v,(pole n).val⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp (coordinates n v).2

theorem angle_pole (n : ℕ) (y : S n) : θ (point n y) (pole n) = Real.pi/2 := by
  rw [angle_formula,coe_point,inner_pole,Real.arccos_zero]

/-- Along a meridian of the upper hemisphere, the distances to the pole and
to its foot on the equator add up to `π/2`. -/
theorem exists_distance_eq (n : ℕ) (x : S (n+1)) (h : θ x (pole n) ≤ Real.pi/2) :
    ∃ y : S n, θ x (point n y) = Real.pi/2 - θ x (pole n) := by
  let base := (TopComb.sphere_nonempty n).some
  let u₀ : sphere (0 : (ℝ ∙ (pole n).val)ᗮ) 1 :=
    ⟨coordinates n base.val, mem_sphere_zero_iff_norm.mpr ((coordinates n).norm_map _ |>.trans (unit base))⟩
  obtain ⟨u,t,ht,hu⟩ := TauCeti.exists_latitude_eq (pole n) u₀ x
  let y : S n := ⟨(coordinates n).symm u.val, mem_sphere_zero_iff_norm.mpr
    ((coordinates n).symm.norm_map _ |>.trans (norm_eq_of_mem_sphere u))⟩
  have hey : (point n y).val = (u.val : Ambient (n+2)) :=
    congrArg Subtype.val ((coordinates n).apply_symm_apply u.val)
  have ht' : θ x (pole n) = Real.arccos t := by
    rw [← hu,angle_formula,TauCeti.inner_latitude,Set.projIcc_of_mem _ ht]
  have hxy : ⟪x.val,(point n y).val⟫ = Real.sqrt (1-t^2) := by
    rw [← hu,hey,TauCeti.coe_latitude_of_mem _ _ ht,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      inner_self_eq_one_of_norm_eq_one ((Submodule.norm_coe _).trans (norm_eq_of_mem_sphere u)),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.val.property,mul_one,mul_zero,add_zero]
  refine ⟨y, ?_⟩
  rw [angle_formula, hxy]
  apply Real.arccos_eq_of_eq_cos (by linarith) (by rw [ht']; linarith [Real.pi_pos, Real.arccos_nonneg t])
  rw [ht', Real.cos_pi_div_two_sub, Real.sin_arccos]

end GHSpheres.Equator
