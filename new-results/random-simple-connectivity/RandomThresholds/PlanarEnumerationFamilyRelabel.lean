import RandomThresholds.PlanarEnumerationFamilyRootUnique
import RandomThresholds.IrredAmbientStability
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.IrredAmbientStability
variable {V : Type} [LinearOrder V] [Finite V]

def mapFamily (e : Equiv.Perm V) (fam : RootFamily V) : RootFamily V :=
  fam.map fun p => (p.1.map e.toEmbedding,p.2.map e)

theorem validFamily_map (B : OrderedBlock V) (fam : RootFamily V) (hv : ValidRootFamily B.block fam)
    (e : Equiv.Perm V) : ValidRootFamily (mapOrdered B e.toEmbedding).block (mapFamily e fam) := by
  induction fam with
  | nil => trivial
  | cons p ps ih =>
    rcases p with ⟨t,C⟩
    change t∈B.block.sphere ∧ t.card=3 ∧ t≠B.block.root ∧ C.IsCombinatorialSphere 2 ∧ t∈C ∧
      B.block.sphere.vertices∩C.vertices=↑t ∧
      (∀ p∈ps,t≠p.1 ∧ C.vertices∩p.2.vertices⊆B.block.sphere.vertices) ∧ ValidRootFamily B.block ps at hv
    obtain ⟨ht,ht3,htr,hC,hCt,hI,hsp,hps⟩ := hv
    change t.map e.toEmbedding∈B.block.sphere.map e ∧ (t.map e.toEmbedding).card=3 ∧
      t.map e.toEmbedding≠B.block.root.map e.toEmbedding ∧ (C.map e).IsCombinatorialSphere 2 ∧
      t.map e.toEmbedding∈C.map e ∧ (B.block.sphere.map e).vertices∩(C.map e).vertices=↑(t.map e.toEmbedding) ∧
      (∀ p∈mapFamily e ps,t.map e.toEmbedding≠p.1 ∧ (C.map e).vertices∩p.2.vertices⊆(B.block.sphere.map e).vertices) ∧
      ValidRootFamily (mapOrdered B e.toEmbedding).block (mapFamily e ps)
    refine ⟨mem_map_iff.mpr ⟨t,ht,by rw [Finset.map_eq_image]; rfl⟩,by rwa [Finset.card_map],
      fun h => htr (Finset.map_injective _ h),hC.map e e.injective,
      mem_map_iff.mpr ⟨t,hCt,by rw [Finset.map_eq_image]; rfl⟩,?_,?_,ih hps⟩
    · rw [vertices_map_perm,vertices_map_perm,← Set.image_inter e.injective,hI]
      ext v
      simp
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      obtain ⟨hn,hsub⟩ := hsp q hq
      refine ⟨fun h => hn (Finset.map_injective _ h),?_⟩
      rw [vertices_map_perm,vertices_map_perm,vertices_map_perm,← Set.image_inter e.injective]
      exact Set.image_mono hsub

omit [Finite V] in theorem faceIndicator_map (K : PC V) (e : Equiv.Perm V) (f : Finset V) :
    faceIndicator (K.map e) (f.map e.toEmbedding)=faceIndicator K f := by
  classical
  unfold faceIndicator
  rw [Finset.map_eq_image,Equiv.coe_toEmbedding,Finset.card_image_of_injective _ e.injective,image_mem_map_iff e.injective]

omit [Finite V] in theorem familyFacetCount_map (e : Equiv.Perm V) (fam : RootFamily V) (f : Finset V) :
    familyFacetCount (f.map e.toEmbedding) (mapFamily e fam)=familyFacetCount f fam := by
  induction fam with
  | nil => rfl
  | cons p ps ih =>
    change faceIndicator (p.2.map e) (f.map e.toEmbedding)+familyFacetCount (f.map e.toEmbedding) (mapFamily e ps)=
      faceIndicator p.2 f+familyFacetCount f ps
    rw [faceIndicator_map,ih]

omit [Finite V] in theorem familySlotCount_map (e : Equiv.Perm V) (fam : RootFamily V) (f : Finset V) :
    familySlotCount (f.map e.toEmbedding) (mapFamily e fam)=familySlotCount f fam := by
  induction fam with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨t,C⟩
    change familySlotCount (f.map e.toEmbedding) ((t.map e.toEmbedding,C.map e)::mapFamily e ps)=_
    rw [familySlotCount_cons,familySlotCount_cons,ih]
    have he : f.map e.toEmbedding=t.map e.toEmbedding ↔ f=t := ⟨fun h => Finset.map_injective _ h,fun h=>congrArg _ h⟩
    simp [he]

omit [Finite V] in theorem familyWeight_map (e : Equiv.Perm V) (fam : RootFamily V) :
    familyWeight (mapFamily e fam)=familyWeight fam := by
  induction fam with
  | nil => rfl
  | cons p ps ih =>
    change ((p.2.map e).vertices.ncard-3)+familyWeight (mapFamily e ps)=
      (p.2.vertices.ncard-3)+familyWeight ps
    rw [vertices_map_perm,Set.ncard_image_of_injective _ e.injective,ih]

theorem realizesFamily_map (B : OrderedBlock V) (fam : RootFamily V) {S : PC V}
    (hS : RealizesRootFamily B.block fam S) (e : Equiv.Perm V) :
    RealizesRootFamily (mapOrdered B e.toEmbedding).block (mapFamily e fam) (S.map e) := by
  refine ⟨hS.sphere.map e e.injective,?_,?_,?_,?_⟩
  · intro v
    have he : v=e (e.symm v) := (e.apply_symm_apply _).symm
    rw [he]
    change e (e.symm v)∈(S.map e).vertices ↔ e (e.symm v)∈(B.block.sphere.map e).vertices ∨ _
    rw [vertices_map_perm,vertices_map_perm,Set.mem_image_equiv,Set.mem_image_equiv]
    simp only [Equiv.symm_apply_apply]
    rw [hS.vertices]
    constructor
    · rintro (h|⟨p,hp,hpv⟩)
      · exact Or.inl h
      · refine Or.inr ⟨(p.1.map e.toEmbedding,p.2.map e),List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
        change e (e.symm v)∈(p.2.map e).vertices
        rw [vertices_map_perm,Set.mem_image_equiv,Equiv.symm_apply_apply]
        exact hpv
    · rintro (h|⟨p,hp,hpv⟩)
      · exact Or.inl h
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        change e (e.symm v)∈(q.2.map e).vertices at hpv
        rw [vertices_map_perm,Set.mem_image_equiv,Equiv.symm_apply_apply] at hpv
        exact Or.inr ⟨q,hq,hpv⟩
  · intro f
    have he : (f.map e.symm.toEmbedding).map e.toEmbedding=f := by
      rw [Finset.map_map]
      have hh : e.symm.toEmbedding.trans e.toEmbedding=Function.Embedding.refl V := by ext v; simp
      rw [hh,Finset.map_refl]
    rw [← he]
    change faceIndicator (S.map e) ((f.map e.symm.toEmbedding).map e.toEmbedding)+2*familySlotCount ((f.map e.symm.toEmbedding).map e.toEmbedding) (mapFamily e fam)=
      faceIndicator (B.block.sphere.map e) ((f.map e.symm.toEmbedding).map e.toEmbedding)+familyFacetCount ((f.map e.symm.toEmbedding).map e.toEmbedding) (mapFamily e fam)
    rw [faceIndicator_map,faceIndicator_map,familySlotCount_map,familyFacetCount_map]
    exact hS.facets _
  · intro f hf
    have he : (f.map e.symm.toEmbedding).map e.toEmbedding=f := by
      rw [Finset.map_map]
      have hh : e.symm.toEmbedding.trans e.toEmbedding=Function.Embedding.refl V := by ext v; simp
      rw [hh,Finset.map_refl]
    have hc : (f.map e.symm.toEmbedding).card=2 := by rwa [Finset.card_map]
    rw [← he]
    change (f.map e.symm.toEmbedding).map e.toEmbedding∈S.map e ↔
      (f.map e.symm.toEmbedding).map e.toEmbedding∈B.block.sphere.map e ∨ _
    have helper (A : PC V) : (f.map e.symm.toEmbedding).map e.toEmbedding∈A.map e ↔ f.map e.symm.toEmbedding∈A := by
      rw [Finset.map_eq_image,Equiv.coe_toEmbedding,image_mem_map_iff e.injective]
    rw [helper S,helper B.block.sphere,hS.edges _ hc]
    constructor
    · rintro (h|⟨p,hp,hpf⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(p.1.map e.toEmbedding,p.2.map e),List.mem_map.mpr ⟨p,hp,rfl⟩,(helper p.2).mpr hpf⟩
    · rintro (h|⟨p,hp,hpf⟩)
      · exact Or.inl h
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact Or.inr ⟨q,hq,(helper q.2).mp hpf⟩
  · change (S.map e).vertices.ncard=(B.block.sphere.map e).vertices.ncard+familyWeight (mapFamily e fam)
    rw [vertices_map_perm,vertices_map_perm,Set.ncard_image_of_injective _ e.injective,
      Set.ncard_image_of_injective _ e.injective,familyWeight_map]
    exact hS.weight

omit [Finite V] in theorem capTriangle_relabel (K : OrderedDisk V 0) (e : Equiv.Perm V) :
    capTriangle (K.relabel e)=(capTriangle K).map e := by
  unfold capTriangle triangleRoot
  rw [complex_map_sup,map_simplex]
  simp [OrderedDisk.relabel]

#print axioms realizesFamily_map
end RandomThresholds.PlanarEnumeration
