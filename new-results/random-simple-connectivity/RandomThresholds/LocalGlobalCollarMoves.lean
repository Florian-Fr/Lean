import RandomThresholds.LocalGlobalCapTriangles
import RandomThresholds.LocalGlobalPathCost
import RandomThresholds.LocalGlobalCapPath

/-! Ordered cylinder squares have two actual triangles. Explicit
move sequences homotope the rim edge and each actual diagonal
to the bottom edge with endpoint spokes. -/
namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
local notation "Kp" => multiCapComplex S
local instance decEqCollarMoves : DecidableEq (MultiCapVertex S) := Classical.decEq _

theorem collar_lower_triangle (c : {c : CapIndex K // S c})
    (i j : Fin (c.val.b+3)) (q : Fin (c.val.b+3))
    (hij : i<j) (he : indexEdge q={i,j}) :
    (Kp).IsTriangle (capBottom S c i) (capRim S c i) (capRim S c j) := by
  let t : Finset (Fin (c.val.b+3) × Fin 2) := {(i,0),(i,1),(j,1)}
  have hsub : t⊆(indexEdge q).cylinderStaircase i := by
    intro p hp
    simp only [t,mem_insert,mem_singleton] at hp
    apply mem_cylinderStaircase.mpr
    rw [he]
    rcases hp with rfl|rfl|rfl <;> simp [hij.le]
  have ht : t∈(indexCycleComplex c.val.b).orderedCylinder :=
    AbstractSimplicialComplex.mem_orderedCylinder_iff_exists_subset_cylinderStaircase.mpr
      ⟨⟨(i,0),by simp [t]⟩,indexEdge q,indexEdge_mem q,i,by rw [he]; simp,hsub⟩
  refine (Kp).isTriangle_iff.mpr ⟨_,capTargetCollar_mem S c t ht,?_,?_,?_⟩
  · exact mem_image.mpr ⟨(i,0),by simp [t],rfl⟩
  · exact mem_image.mpr ⟨(i,1),by simp [t],rfl⟩
  · exact mem_image.mpr ⟨(j,1),by simp [t],rfl⟩

theorem collar_upper_triangle (c : {c : CapIndex K // S c})
    (i j : Fin (c.val.b+3)) (q : Fin (c.val.b+3))
    (hij : i<j) (he : indexEdge q={i,j}) :
    (Kp).IsTriangle (capBottom S c i) (capBottom S c j) (capRim S c j) := by
  let t : Finset (Fin (c.val.b+3) × Fin 2) := {(i,0),(j,0),(j,1)}
  have hsub : t⊆(indexEdge q).cylinderStaircase j := by
    intro p hp
    simp only [t,mem_insert,mem_singleton] at hp
    apply mem_cylinderStaircase.mpr
    rw [he]
    rcases hp with rfl|rfl|rfl <;> simp [hij.le]
  have ht : t∈(indexCycleComplex c.val.b).orderedCylinder :=
    AbstractSimplicialComplex.mem_orderedCylinder_iff_exists_subset_cylinderStaircase.mpr
      ⟨⟨(i,0),by simp [t]⟩,indexEdge q,indexEdge_mem q,j,by rw [he]; simp,hsub⟩
  refine (Kp).isTriangle_iff.mpr ⟨_,capTargetCollar_mem S c t ht,?_,?_,?_⟩
  · exact mem_image.mpr ⟨(i,0),by simp [t],rfl⟩
  · exact mem_image.mpr ⟨(j,0),by simp [t],rfl⟩
  · exact mem_image.mpr ⟨(j,1),by simp [t],rfl⟩

theorem capSpoke (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    (Kp).IsEdge (capRim S c i) (capBottom S c i) := by
  rcases lt_or_gt_of_ne (index_ne_next i) with h|h
  · exact (collar_lower_triangle S c i (i+1) i h rfl).isEdge₁₂.symm
  · exact (collar_upper_triangle S c (i+1) i i h (pair_comm _ _)).isEdge₂₃.symm

theorem capRimEdge (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    (Kp).IsEdge (capRim S c i) (capRim S c (i+1)) := (capFan_triangle S c i).isEdge₂₃

theorem capBottomEdge (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    (Kp).IsEdge (capBottom S c i) (capBottom S c (i+1)) :=
  (multiCap_base_simplicial S).isEdge (c.val.circle.edge i)

theorem capTopRimEdge (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    (Kp).IsEdge (capTop S c) (capRim S c i) := (capFan_triangle S c i).isEdge₁₂

theorem triangle_rotate {a b c : MultiCapVertex S} (h : (Kp).IsTriangle a b c) :
    (Kp).IsTriangle b c a := by
  obtain ⟨t,ht,ha,hb,hc⟩ := (Kp).isTriangle_iff.mp h
  exact (Kp).isTriangle_iff.mpr ⟨t,ht,hb,hc,ha⟩


theorem collar_rim_spoke_steps (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    EdgePathSteps 2
      ((EdgePath.single (capRimEdge S c i)).append (EdgePath.single (capSpoke S c (i+1))))
      ((EdgePath.single (capSpoke S c i)).append (EdgePath.single (capBottomEdge S c i))) := by
  rcases lt_or_gt_of_ne (index_ne_next i) with h|h
  · let T₁ := collar_lower_triangle S c i (i+1) i h rfl
    let T₂ := collar_upper_triangle S c i (i+1) i h rfl
    have t₁ : (Kp).IsTriangle (capRim S c i) (capBottom S c i) (capRim S c (i+1)) := by
      obtain ⟨t,ht,ha,hb,hc⟩ := (Kp).isTriangle_iff.mp T₁
      exact (Kp).isTriangle_iff.mpr ⟨t,ht,hb,ha,hc⟩
    have t₂ : (Kp).IsTriangle (capBottom S c i) (capRim S c (i+1)) (capBottom S c (i+1)) := by
      obtain ⟨t,ht,ha,hb,hc⟩ := (Kp).isTriangle_iff.mp T₂
      exact (Kp).isTriangle_iff.mpr ⟨t,ht,ha,hc,hb⟩
    have h₁ := (EdgePathSteps.contract_triangle (capSpoke S c i) T₁.isEdge₁₃ (capRimEdge S c i) t₁).symm
    have h₂ := EdgePathSteps.contract_triangle T₁.isEdge₁₃ (capSpoke S c (i+1)) (capBottomEdge S c i) t₂
    simpa only [EdgePath.append_assoc] using
      (h₁.append_right (EdgePath.single (capSpoke S c (i+1)))).trans
        (h₂.append_left (EdgePath.single (capSpoke S c i)))
  · let T₁ := collar_lower_triangle S c (i+1) i i h (pair_comm _ _)
    let T₂ := collar_upper_triangle S c (i+1) i i h (pair_comm _ _)
    have t₁ : (Kp).IsTriangle (capRim S c i) (capRim S c (i+1)) (capBottom S c (i+1)) :=
      EdgePathSteps.triangle_reverse T₁
    have t₂ : (Kp).IsTriangle (capRim S c i) (capBottom S c i) (capBottom S c (i+1)) :=
      EdgePathSteps.triangle_reverse T₂
    exact (EdgePathSteps.contract_triangle (capRimEdge S c i) (capSpoke S c (i+1)) T₁.isEdge₁₃.symm t₁).trans
      (EdgePathSteps.contract_triangle (capSpoke S c i) (capBottomEdge S c i) T₁.isEdge₁₃.symm t₂).symm

end
end RandomThresholds.LocalGlobal
