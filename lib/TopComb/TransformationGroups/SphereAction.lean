module

public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Orthogonal actions on representation spheres

The restriction of a norm-preserving linear action to the unit sphere is smooth for
each group element. This is the action used for the comparison in Corollary 2.7 of
Kushkuley and Balanov.
-/

@[expose] public section

noncomputable section

open Module Metric
open scoped Manifold ContDiff

namespace TopComb

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)

/-- Restrict a norm-preserving action to the unit sphere. -/
def sphereActionHom : G →* Equiv.Perm (sphere (0 : V) 1) where
  toFun g :=
    { toFun x := ⟨ρ g x, mem_sphere_zero_iff_norm.mpr
        ((hρ g x).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
      invFun y := ⟨(ρ g).symm y, mem_sphere_zero_iff_norm.mpr (by
        rw [← hρ g, ContinuousLinearEquiv.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.mp y.property)⟩
      left_inv x := Subtype.ext ((ρ g).symm_apply_apply x)
      right_inv y := Subtype.ext ((ρ g).apply_symm_apply y) }
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change ρ 1 x = (x : V)
    rw [map_one]
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change ρ (g * h) x = ρ g (ρ h x)
    rw [map_mul]
    rfl

@[simp]
theorem sphereActionHom_apply (g : G) (x : sphere (0 : V) 1) :
    (sphereActionHom ρ hρ g x : V) = ρ g x :=
  rfl

/-- Each group element acts continuously on the sphere. -/
theorem continuous_sphereActionHom (g : G) : Continuous (sphereActionHom ρ hρ g) :=
  ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _

/-- Each group element acts smoothly on the sphere. -/
theorem contMDiff_sphereActionHom [FiniteDimensional ℝ V] {n : ℕ}
    [Fact (finrank ℝ V = n + 1)] (g : G) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereActionHom ρ hρ g) :=
  ((ρ g).contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
    (fun x => (sphereActionHom ρ hρ g x).property)

end TopComb
