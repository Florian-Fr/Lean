import RandomThresholds.LocalGlobalCapFaces

/-! The exact actual fan triangles and the two ordered collar
triangles per side in the simultaneous cap target. -/
namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
local instance decEqCapTriangles : DecidableEq (MultiCapVertex S) := Classical.decEq _

def collarVertex (c : {c : CapIndex K // S c}) (p : Fin (c.val.b+3) × Fin 2) : MultiCapVertex S :=
  if p.2=0 then capBottom S c p.1 else capRim S c p.1

@[simp] theorem collarVertex_zero (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    collarVertex S c (i,0)=capBottom S c i := rfl

@[simp] theorem collarVertex_one (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    collarVertex S c (i,1)=capRim S c i := rfl

/-- Every actual face of the cap's ordered pre-relabelled complex
is sent to an actual target face by the canonical cap map. -/
theorem capGluedFace_mem (c : {c : CapIndex K // S c})
    (t : Finset (Fin (c.val.b+3) ⊕ Fin (indexedFanDisk c.val.b).n))
    (ht : t∈(canonicalFanDrawing c.val.b).protectionGluing.orderedGlue) :
    t.image (capLabelMap S c ∘ Sum.map id (FiniteRelabel.equivFin (V:=Fin (c.val.b+3) ⊕ PUnit.{1})))∈multiCapComplex S := by
  let U := Fin (c.val.b+3) ⊕ Fin (indexedFanDisk c.val.b).n
  let G := (canonicalFanDrawing c.val.b).protectionGluing
  let J : Fin (indexedFanDisk c.val.b).n ≃ _ := FiniteRelabel.equivFin (V:=Fin (c.val.b+3) ⊕ PUnit.{1})
  let L : U → MultiCapVertex S := capLabelMap S c ∘ Sum.map id J
  change t.image L∈_
  obtain ⟨s,hs⟩ := FiniteRelabel.faceLabel_surjective (V:=U) t
  have hm : s∈(capDomain c.val.b).complex := (FiniteRelabel.mem_relabel G.orderedGlue).mpr (hs.symm ▸ ht)
  have hface : s.image (multiCapMap S c)∈multiCapComplex S :=
    TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem (Or.inr ⟨c,s,hm,rfl⟩)
      (((capDomain c.val.b).complex.isRelLowerSet_faces hm).1.image _)
  have he : t.image L=s.image (multiCapMap S c) := by
    rw [← hs]
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_image.mpr ⟨y,hy,rfl⟩
    · intro hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨FiniteRelabel.equivFin y,mem_map_of_mem _ hy,rfl⟩
  rwa [he]

theorem capTargetFan_mem (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    capTargetFan S c i∈multiCapComplex S := by
  let J : Fin (indexedFanDisk c.val.b).n ≃ (Fin (c.val.b+3) ⊕ PUnit.{1}) :=
    FiniteRelabel.equivFin (V:=Fin (c.val.b+3) ⊕ PUnit.{1})
  let e := canonicalFanDrawing c.val.b
  let G := e.protectionGluing
  obtain ⟨u,hu⟩ := FiniteRelabel.faceLabel_surjective (V:=Fin (c.val.b+3) ⊕ PUnit.{1}) (fanTriangle i)
  have hm : u∈e.domain.complex := (FiniteRelabel.mem_relabel _).mpr (hu.symm ▸ fanTriangle_mem i)
  have ht : u.image Sum.inr∈G.orderedGlue :=
    G.rightPre_le (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨u,hm,rfl⟩)
  have h := capGluedFace_mem S c _ ht
  let L : Fin (c.val.b+3) ⊕ Fin (indexedFanDisk c.val.b).n → MultiCapVertex S :=
    capLabelMap S c ∘ Sum.map id J
  change (u.image Sum.inr).image L∈_ at h
  have he : (u.image Sum.inr).image L=capTargetFan S c i := by
    rw [← capLabelMap_fan S c i,capFanFace,← hu]
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨Sum.inr (J j),mem_image_of_mem _ (mem_map_of_mem J.toEmbedding hj),rfl⟩
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
      exact mem_image.mpr ⟨Sum.inr k,mem_image_of_mem _ hk,rfl⟩
  rwa [he] at h

theorem capTargetCollar_mem (c : {c : CapIndex K // S c})
    (t : Finset (Fin (c.val.b+3) × Fin 2)) (ht : t∈(indexCycleComplex c.val.b).orderedCylinder) :
    t.image (collarVertex S c)∈multiCapComplex S := by
  let e := canonicalFanDrawing c.val.b
  let G := e.protectionGluing
  let J : Fin (indexedFanDisk c.val.b).n ≃ (Fin (c.val.b+3) ⊕ PUnit.{1}) :=
    FiniteRelabel.equivFin (V:=Fin (c.val.b+3) ⊕ PUnit.{1})
  let L : Fin (c.val.b+3) ⊕ Fin (indexedFanDisk c.val.b).n → MultiCapVertex S :=
    capLabelMap S c ∘ Sum.map id J
  have hm : t.image G.annulusVertex∈G.orderedGlue :=
    G.collarPre_le (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨t,ht,rfl⟩)
  have h := capGluedFace_mem S c _ hm
  change (t.image G.annulusVertex).image L∈_ at h
  have he (p : Fin (c.val.b+3) × Fin 2) : L (G.annulusVertex p)=collarVertex S c p := by
    obtain ⟨i,k⟩ := p
    rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl
    · rw [RimGluing.annulusVertex_zero]; rfl
    · rw [RimGluing.annulusVertex_one,collarVertex_one]
      change (Sum.inr ⟨c,J (e.domain.boundaryVertex i)⟩ : MultiCapVertex S)=_
      have hJ : J (e.domain.boundaryVertex i)=Sum.inl i := by
        change J (J.symm (Sum.inl i))=_
        exact J.apply_symm_apply _
      rw [hJ]
      rfl
  have he' : (t.image G.annulusVertex).image L=t.image (collarVertex S c) := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨p,hp,(he p).symm⟩
    · intro hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨G.annulusVertex p,mem_image_of_mem _ hp,he p⟩
  rwa [he'] at h

theorem capFan_triangle (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    (multiCapComplex S).IsTriangle (capTop S c) (capRim S c i) (capRim S c (i+1)) :=
  (multiCapComplex S).isTriangle_iff.mpr ⟨_,capTargetFan_mem S c i,by simp [capTargetFan],by simp [capTargetFan],by simp [capTargetFan]⟩

end
end RandomThresholds.LocalGlobal
