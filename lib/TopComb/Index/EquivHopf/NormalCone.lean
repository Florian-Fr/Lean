module

public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Normal cones for maps between unit spheres

Bundle the homogeneous extension used in the normal models of Kushkuley and
Balanov, Chapter 3, as a continuous map preserving norms.
-/

@[expose] public section

noncomputable section

open Metric TauCeti

namespace TopComb.EquivHopf

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (u : C(sphere (0 : E) 1, sphere (0 : V) 1))

/-- The homogeneous extension of a sphere map to the ambient spaces. -/
def normalCone : C(E, V) :=
  ⟨sphereCone (fun z => (u z).val),
    continuous_sphereCone u.continuous.subtype_val (fun z => (norm_eq_of_mem_sphere (u z)).le)⟩

theorem normalCone_norm (x : E) : ‖normalCone u x‖ = ‖x‖ :=
  norm_sphereCone (f := fun z => (u z).val) (fun z => norm_eq_of_mem_sphere (u z)) x

@[simp] theorem normalCone_eq_zero_iff (x : E) : normalCone u x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, normalCone_norm, norm_eq_zero]

@[simp] theorem normalCone_zero : normalCone u 0 = 0 :=
  (normalCone_eq_zero_iff u _).mpr rfl

@[simp] theorem normalCone_coe (z : sphere (0 : E) 1) : normalCone u z = (u z : V) :=
  sphereCone_coe (f := fun z => (u z).val) z

theorem normalCone_smul_coe {r : ℝ} (hr : 0 ≤ r) (z : sphere (0 : E) 1) :
    normalCone u (r • (z : E)) = r • (u z : V) :=
  sphereCone_smul_coe (f := fun z => (u z).val) hr z

end TopComb.EquivHopf
