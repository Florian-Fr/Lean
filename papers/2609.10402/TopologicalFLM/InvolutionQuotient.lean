module

public import TopologicalFLM.HeightProgram
public import Mathlib.Topology.Covering.Quotient
public import TopComb.Index.OrbitCover

@[expose] public section
noncomputable section

namespace TopologicalFLM.Algorithms.Involution
open TopComb

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

theorem map_involutive : Function.Involutive t.map := by
  intro x
  apply Subtype.ext
  ext v
  change Neighborhood.coord K (t.map (t.map x)) v = Neighborhood.coord K x v
  simp only [t.coord, Function.comp_apply, t.ss v]

theorem map_free : ∀ x, t.map x ≠ x := by
  intro x he
  obtain ⟨v,hv⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
  have hval := congrArg (fun y => Neighborhood.coord K y v) he
  rw [t.coord] at hval
  have hmem : t.s v ∈ x.val.support :=
    Finsupp.mem_support_iff.mpr (hval.trans_ne (Finsupp.mem_support_iff.mp hv))
  exact t.noPair _ (K.support_mem x) v hv hmem

/-- The quotient in the sheet algorithm carries the geometric double cover of the involution. -/
theorem principal_cover :
    letI := OrbitCover.signs t.map t.map_involutive
    IsQuotientCoveringMap (OrbitCover.projection t.map) ℤˣ :=
  OrbitCover.principal t.map t.map_involutive t.map_free

end TopologicalFLM.Algorithms.Involution
