module

public import TopologicalFLM.TautologicalLines
public import TauCeti.Topology.ComplexProjectiveSpace.Charts
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.Topology.QuaternionicProjectiveSpace.Projectivization

public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory CategoryTheory.Limits Set Module Bundle TauCeti ProjectiveLines
open scoped LinearAlgebra.Projectivization Quaternion

/-- The affine coordinate ratios give continuous local representatives of complex lines. -/
theorem complex_representatives (n : ℕ) :
    HasLocalRepresentatives (ComplexProjectiveSpace.homeomorphProjectivization n) := by
  intro b
  obtain ⟨i,hi⟩ := ComplexProjectiveSpace.exists_mem_affineOpen b
  refine ⟨_,ComplexProjectiveSpace.isOpen_affineOpen i,hi,
    fun y j => ComplexProjectiveSpace.ratio i j y,
    continuousOn_pi.mpr (fun j => ComplexProjectiveSpace.continuousOn_ratio i j), ?_⟩
  intro y hy
  have hn : (fun j => ComplexProjectiveSpace.ratio i j y) ≠ 0 :=
    fun h => (ComplexProjectiveSpace.mem_affineOpen_iff i y).1 hy (congrFun h i)
  refine ⟨hn, ?_⟩
  obtain ⟨v,rfl⟩ := ComplexProjectiveSpace.mk_surjective n y
  rw [ComplexProjectiveSpace.homeomorphProjectivization_mk]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨(v.1 i)⁻¹, funext fun j => by simp [div_eq_mul_inv, mul_comm]⟩

/-- The right homogeneous-coordinate ratios give local representatives of quaternionic right lines. -/
theorem quaternion_representatives (n : ℕ) :
    HasLocalRepresentatives (QuaternionicProjectiveSpace.projectivizationHomeomorph n) := by
  intro b
  obtain ⟨i,hi⟩ := QuaternionicProjectiveSpace.exists_mem_affineOpen b
  refine ⟨_,QuaternionicProjectiveSpace.isOpen_affineOpen i,hi,
    fun y j => QuaternionicProjectiveSpace.ratio i j y,
    continuousOn_pi.mpr (fun j => QuaternionicProjectiveSpace.continuousOn_ratio i j), ?_⟩
  intro y hy
  have hn : (fun j => QuaternionicProjectiveSpace.ratio i j y) ≠ 0 :=
    fun h => (QuaternionicProjectiveSpace.mem_affineOpen_iff i y).1 hy (congrFun h i)
  refine ⟨hn, ?_⟩
  obtain ⟨v,rfl⟩ := QuaternionicProjectiveSpace.mk_surjective n y
  rw [QuaternionicProjectiveSpace.projectivizationHomeomorph_mk]
  apply (Projectivization.mk_eq_mk_iff' ℍᵐᵒᵖ _ _ _ _).mpr
  exact ⟨MulOpposite.op (v.1 i)⁻¹, funext fun j => (QuaternionicProjectiveSpace.ratio_mk i j v).symm⟩

end TopologicalFLM.Geometry
