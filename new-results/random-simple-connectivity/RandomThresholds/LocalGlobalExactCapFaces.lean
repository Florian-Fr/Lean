import RandomThresholds.LocalGlobalCapTriangles
import RandomThresholds.LocalGlobalCapAnchor

/-! Retain the actual ordered staircase containing each collar face.
This distinguishes the real diagonal from the missing diagonal
even when unrelated bottom positions carry the same image label. -/
namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

def collarDomainVertex {b : ℕ} (p : Fin (b+3) × Fin 2) : CapDomainVertex b :=
  if p.2=0 then Sum.inl p.1 else Sum.inr (Sum.inl p.1)

theorem capDomainLabel_exact_face_class {b : ℕ} (s : Finset (Fin (capDomain b).n))
    (hs : s∈(capDomain b).complex) :
    (∃ i, s.image (capDomainLabel b) ⊆ (indexEdge i).image Sum.inl) ∨
    (∃ r : Bool × Fin (b+3), s.image (capDomainLabel b) ⊆ (staircaseTriangle r).image collarDomainVertex) ∨
    (∃ i, s.image (capDomainLabel b) ⊆ capFanFace i) := by
  let e := canonicalFanDrawing b
  let G := e.protectionGluing
  let U := Fin (b+3) ⊕ Fin (indexedFanDisk b).n
  let D := FiniteRelabel.equivFin (V:=U)
  let J : Fin (indexedFanDisk b).n ≃ (Fin (b+3) ⊕ PUnit.{1}) := FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ PUnit.{1})
  let L : U → CapDomainVertex b := Sum.map id J
  have hm : FiniteRelabel.faceLabel (V:=U) s∈G.orderedGlue :=
    (FiniteRelabel.mem_relabel G.orderedGlue).mp hs
  let t := FiniteRelabel.faceLabel (V:=U) s
  have he : s.image (capDomainLabel b)=t.image L := by
    ext v
    constructor
    · intro hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨D j,mem_map_of_mem D.toEmbedding hj,rfl⟩
    · intro hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact mem_image.mpr ⟨i,hi,rfl⟩
  rw [he]
  rcases G.mem_orderedGlue.mp hm with h|h|h
  · obtain ⟨u,hu,hu'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp hu
    left
    refine ⟨i,?_⟩
    rw [show t=u.image Sum.inl from hu'.symm]
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem Sum.inl (hi hj)
  · obtain ⟨u,hu,hu'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    have hf : FiniteRelabel.faceLabel (V:=Fin (b+3) ⊕ PUnit.{1}) u∈fanComplex b :=
      (FiniteRelabel.mem_relabel _).mp hu
    obtain ⟨i,hi⟩ := fan_face_subtriangle hf
    right; right
    refine ⟨i,?_⟩
    rw [show t=u.image Sum.inr from hu'.symm]
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem Sum.inr (hi (mem_map_of_mem J.toEmbedding hj))
  · obtain ⟨u,hu,hu'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    obtain ⟨i,hi⟩ := cylinder_face_subtriangle hu
    right; left
    refine ⟨i,?_⟩
    rw [show t=u.image G.annulusVertex from hu'.symm]
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨(j,k),hi hj,?_⟩
    rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl
    · rw [RimGluing.annulusVertex_zero]
      rfl
    · rw [RimGluing.annulusVertex_one]
      change Sum.inr (Sum.inl j)=Sum.inr (J (e.domain.boundaryVertex j))
      congr 1
      change _=J (J.symm (Sum.inl j))
      exact (J.apply_symm_apply _).symm

variable {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
local instance decEqExactCapFaces : DecidableEq (MultiCapVertex S) := Classical.decEq _

theorem multiCap_exact_face_class (s : Finset (MultiCapVertex S)) (hs : s∈multiCapComplex S) :
    (∃ t∈K,s⊆t.image Sum.inl) ∨
    (∃ c : {c : CapIndex K // S c}, ∃ r : Bool × Fin (c.val.b+3), s⊆(staircaseTriangle r).image (collarVertex S c)) ∨
    (∃ c : {c : CapIndex K // S c}, ∃ i, s⊆capTargetFan S c i) := by
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  change multiCapGenerator S t at ht
  rcases ht with ⟨u,hu,rfl⟩|⟨c,u,hu,rfl⟩
  · exact Or.inl ⟨u,hu,hst⟩
  · have he : u.image (multiCapMap S c)=(u.image (capDomainLabel c.val.b)).image (capLabelMap S c) := by
      rw [image_image]
      rfl
    rw [he] at hst
    rcases capDomainLabel_exact_face_class u hu with ⟨i,hi⟩|⟨r,hr⟩|⟨i,hi⟩
    · left
      obtain ⟨v,hv,h₁,h₂⟩ := K.isEdge_iff.mp (c.val.circle.edge i)
      refine ⟨v,hv,hst.trans ?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (hi hy)
      refine mem_image.mpr ⟨c.val.circle.vertex j,?_,rfl⟩
      simp only [indexEdge,mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl <;> assumption
    · right; left
      refine ⟨c,r,hst.trans ?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_image.mp (hr hy)
      refine mem_image.mpr ⟨(j,k),hj,?_⟩
      rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl <;> rfl
    · exact Or.inr (Or.inr ⟨c,i,hst.trans (capLabelMap_fan S c i ▸ image_subset_image hi)⟩)

end
end RandomThresholds.LocalGlobal
