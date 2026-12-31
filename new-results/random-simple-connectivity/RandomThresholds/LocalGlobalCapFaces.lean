import RandomThresholds.LocalGlobalOrderedCaps

/-! Exact local shape information of actual cap faces. A domain face
is in one ordered cylinder square, or one fan triangle. In
particular different private cap labels never meet in a simplex. -/
namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

abbrev CapDomainVertex (b : ℕ) := Fin (b+3) ⊕ (Fin (b+3) ⊕ PUnit.{1})

def capSquare {b : ℕ} (i : Fin (b+3)) : Finset (CapDomainVertex b) :=
  {Sum.inl i,Sum.inl (i+1),Sum.inr (Sum.inl i),Sum.inr (Sum.inl (i+1))}

def capFanFace {b : ℕ} (i : Fin (b+3)) : Finset (CapDomainVertex b) :=
  (fanTriangle i).image Sum.inr

theorem capDomainLabel_face_class {b : ℕ} (s : Finset (Fin (capDomain b).n))
    (hs : s∈(capDomain b).complex) :
    (∃ i, s.image (capDomainLabel b) ⊆ capSquare i) ∨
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
    have hmem := hi hj
    simp only [indexEdge,mem_insert,mem_singleton] at hmem
    rcases hmem with rfl|rfl <;> simp [capSquare,L]
  · obtain ⟨u,hu,hu'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    have hf : FiniteRelabel.faceLabel (V:=Fin (b+3) ⊕ PUnit.{1}) u∈fanComplex b :=
      (FiniteRelabel.mem_relabel _).mp hu
    obtain ⟨i,hi⟩ := fan_face_subtriangle hf
    right
    refine ⟨i,?_⟩
    rw [show t=u.image Sum.inr from hu'.symm]
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hmem : J j∈fanTriangle i := hi (mem_map_of_mem J.toEmbedding hj)
    exact mem_image_of_mem Sum.inr hmem
  · obtain ⟨u,hu,hu'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    obtain ⟨i,hi⟩ := cylinder_face_subtriangle hu
    left
    refine ⟨i.2,?_⟩
    rw [show t=u.image G.annulusVertex from hu'.symm]
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_image.mp hx
    have hj' := (mem_cylinderStaircase.mp (hi hj)).1
    simp only [indexEdge,mem_insert,mem_singleton] at hj'
    rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl
    · rw [RimGluing.annulusVertex_zero]
      change Sum.inl j∈capSquare i.2
      rcases hj' with rfl|rfl <;> simp [capSquare]
    · rw [RimGluing.annulusVertex_one]
      change Sum.inr (J (e.domain.boundaryVertex j))∈capSquare i.2
      have hJ : J (e.domain.boundaryVertex j)=Sum.inl j := by
        change J (J.symm (Sum.inl j))=_
        exact J.apply_symm_apply _
      rw [hJ]
      rcases hj' with rfl|rfl <;> simp [capSquare]

variable {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
local instance decEqCapFaces : DecidableEq (MultiCapVertex S) := Classical.decEq _

def capLabelMap (c : {c : CapIndex K // S c}) : CapDomainVertex c.val.b → MultiCapVertex S :=
  Sum.elim (Sum.inl ∘ c.val.circle.vertex) (fun v => Sum.inr ⟨c,v⟩)

def capBottom (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) : MultiCapVertex S :=
  Sum.inl (c.val.circle.vertex i)

def capRim (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) : MultiCapVertex S :=
  Sum.inr ⟨c,Sum.inl i⟩

def capTop (c : {c : CapIndex K // S c}) : MultiCapVertex S :=
  Sum.inr ⟨c,Sum.inr PUnit.unit⟩

def capTargetSquare (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) : Finset (MultiCapVertex S) :=
  {capBottom S c i,capBottom S c (i+1),capRim S c i,capRim S c (i+1)}

def capTargetFan (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) : Finset (MultiCapVertex S) :=
  {capTop S c,capRim S c i,capRim S c (i+1)}

theorem capLabelMap_square (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    (capSquare i).image (capLabelMap S c)=capTargetSquare S c i := by
  simp [capSquare,capLabelMap,capTargetSquare,capBottom,capRim]

theorem capLabelMap_fan (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    (capFanFace i).image (capLabelMap S c)=capTargetFan S c i := by
  simp [capFanFace,capLabelMap,capTargetFan,capTop,capRim,fanTriangle,indexEdge,fanApex]

theorem multiCap_face_class (s : Finset (MultiCapVertex S)) (hs : s∈multiCapComplex S) :
    (∃ t∈K,s⊆t.image Sum.inl) ∨
    (∃ c : {c : CapIndex K // S c}, ∃ i, s⊆capTargetSquare S c i) ∨
    (∃ c : {c : CapIndex K // S c}, ∃ i, s⊆capTargetFan S c i) := by
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  change multiCapGenerator S t at ht
  rcases ht with ⟨u,hu,rfl⟩|⟨c,u,hu,rfl⟩
  · exact Or.inl ⟨u,hu,hst⟩
  · have he : u.image (multiCapMap S c)=(u.image (capDomainLabel c.val.b)).image (capLabelMap S c) := by
      rw [image_image]
      rfl
    rw [he] at hst
    rcases capDomainLabel_face_class u hu with ⟨i,hi⟩|⟨i,hi⟩
    · exact Or.inr (Or.inl ⟨c,i,hst.trans (capLabelMap_square S c i ▸ image_subset_image hi)⟩)
    · exact Or.inr (Or.inr ⟨c,i,hst.trans (capLabelMap_fan S c i ▸ image_subset_image hi)⟩)

end
end RandomThresholds.LocalGlobal
