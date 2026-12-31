import RandomThresholds.LocalGlobalReplacementDegrees

/-! The original perimeter is retained exactly by the private collar
replacement; the degree-one edges are precisely the original cyclic
outer edge word, including edges on the old replaced rim. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace DiskDomain.ActualSubdisk
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b c : ℕ}
  {γ : WeakDrawnCircle K b} (f : WeakDrawnDisk γ)
  {U : Finset (Finset (Fin f.domain.n))} (d : f.domain.ActualSubdisk U c)
  (e : WeakDrawnDisk (d.subCircle f))

abbrev ExteriorVertex := Fin (f.domain.activeVertices (f.domain.outsideGenerators U)).card

theorem replacement_edge_cases
    (s : Finset (ExteriorVertex (U:=U) f ⊕ Fin e.domain.n))
    (hs : s ∈ RimGluing.finiteFaces (d.replacementGluing f e).orderedGlue 2) :
    (∃ t ∈ sizeFaces (f.domain.relabeledComplex (f.domain.outsideGenerators U)) 2, s=t.image Sum.inl) ∨
    (∃ t ∈ sizeFaces e.domain.complex 2, s=t.image Sum.inr) ∨
    ∃ i j : Fin (c+3), ({(i,(0:Fin 2)),(j,1)}:Finset _) ∈ (indexCycleComplex c).orderedCylinder ∧
      s={Sum.inl (d.outsideRim i),Sum.inr (e.domain.boundaryVertex j)} := by
  let G := d.replacementGluing f e
  obtain ⟨hm,hc⟩ := (RimGluing.mem_finiteFaces _ _ _).mp hs
  rcases G.mem_orderedGlue.mp hm with hm|hm|hm
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hm
    rw [card_image_of_injective _ Sum.inl_injective] at hc
    exact Or.inl ⟨t,(mem_sizeFaces _ _).mpr ⟨ht,hc⟩,rfl⟩
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hm
    rw [card_image_of_injective _ Sum.inr_injective] at hc
    exact Or.inr (Or.inl ⟨t,(mem_sizeFaces _ _).mpr ⟨ht,hc⟩,rfl⟩)
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hm
    rw [card_image_of_injective _ G.annulusVertex.injective] at hc
    obtain ⟨⟨i,k⟩,⟨j,l⟩,hij,rfl⟩ := card_eq_two.mp hc
    rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl <;>
      rcases Fin.exists_fin_two.mp ⟨l,rfl⟩ with rfl|rfl
    · let t : Finset (ExteriorVertex (U:=U) f) := {G.leftRim i,G.leftRim j}
      have hi : i≠j := fun h => hij (by rw [h])
      have hcard : t.card=2 := card_pair (fun h => hi (G.left_inj h))
      have he : t.image Sum.inl = ({(i,(0:Fin 2)),(j,0)}:Finset _).image G.annulusVertex := by simp [t]
      have hcollar : t.image Sum.inl ∈ G.collarPre :=
        PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,ht,he.symm⟩
      obtain ⟨r,hr⟩ := (G.leftEdge_collar_iff hcard).mp hcollar
      refine Or.inl ⟨t,(mem_sizeFaces _ _).mpr ⟨?_,hcard⟩,he.symm⟩
      rw [hr]
      exact d.outsideRim_face r
    · exact Or.inr (Or.inr ⟨i,j,ht,by simp [G,replacementGluing]⟩)
    · rw [show ({(i,(1:Fin 2)),(j,0)}:Finset (Fin (c+3) × Fin 2))={(j,0),(i,1)} from pair_comm _ _] at ht ⊢
      exact Or.inr (Or.inr ⟨j,i,ht,by simp [G,replacementGluing]⟩)
    · let t : Finset (Fin e.domain.n) := {G.rightRim i,G.rightRim j}
      have hi : i≠j := fun h => hij (by rw [h])
      have hcard : t.card=2 := card_pair (fun h => hi (G.right_inj h))
      have he : t.image Sum.inr = ({(i,(1:Fin 2)),(j,1)}:Finset _).image G.annulusVertex := by simp [t]
      have hcollar : t.image Sum.inr ∈ G.collarPre :=
        PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,ht,he.symm⟩
      obtain ⟨r,hr⟩ := (G.rightEdge_collar_iff hcard).mp hcollar
      refine Or.inr (Or.inl ⟨t,(mem_sizeFaces _ _).mpr ⟨?_,hcard⟩,he.symm⟩)
      rw [hr]
      exact e.domain.rim_face r

theorem outerVertex_active (hU : U ⊆ f.domain.incidence.faces) (i : Fin (b+3)) :
    f.domain.boundaryVertex i∈f.domain.activeVertices (f.domain.outsideGenerators U) := by
  have h := f.domain.outer_edge_in_exterior hU (f.domain.rim_in_boundary i)
  obtain ⟨_,g,hg,hsub⟩ := TauCeti.PreAbstractSimplicialComplex.mem_ofGenerators.mp h
  exact mem_biUnion.mpr ⟨g,hg,hsub (by simp [DiskDomain.rim])⟩

def outerWord (hU : U ⊆ f.domain.incidence.faces) (i : Fin (b+3)) : ExteriorVertex (U:=U) f :=
  (f.domain.relabelEquiv _).symm ⟨f.domain.boundaryVertex i,outerVertex_active f hU i⟩

@[simp] theorem outerWord_label (hU : U ⊆ f.domain.incidence.faces) (i : Fin (b+3)) :
    f.domain.relabelVertex (f.domain.outsideGenerators U) (outerWord f hU i) = f.domain.boundaryVertex i := by
  change ((f.domain.relabelEquiv _) ((f.domain.relabelEquiv _).symm _)).val = _
  rw [Equiv.apply_symm_apply]

theorem outerWord_injective (hU : U ⊆ f.domain.incidence.faces) : Function.Injective (outerWord f hU) := by
  intro i j h
  apply f.domain.boundary_inj
  rw [← outerWord_label f hU i,← outerWord_label f hU j,h]

theorem outerWord_face (hU : U ⊆ f.domain.incidence.faces) (i : Fin (b+3)) :
    ({outerWord f hU i,outerWord f hU (i+1)}:Finset _) ∈
      sizeFaces (f.domain.relabeledComplex (f.domain.outsideGenerators U)) 2 := by
  refine (mem_sizeFaces _ _).mpr ⟨f.domain.mem_relabeledComplex.mpr ?_,card_pair
    (fun h => index_ne_next i (outerWord_injective f hU h))⟩
  have he : f.domain.relabelFace (f.domain.outsideGenerators U) {outerWord f hU i,outerWord f hU (i+1)} =
      f.domain.rim i := by simp [DiskDomain.relabelFace,DiskDomain.rim]
  rw [he]
  exact f.domain.outer_edge_in_exterior hU (f.domain.rim_in_boundary i)

def gluedOuterWord (hU : U ⊆ f.domain.incidence.faces) (i : Fin (b+3)) :
    ExteriorVertex (U:=U) f ⊕ Fin e.domain.n := Sum.inl (outerWord f hU i)

theorem gluedOuterWord_injective (hU : U ⊆ f.domain.incidence.faces) :
    Function.Injective (gluedOuterWord f d e hU) := Sum.inl_injective.comp (outerWord_injective f hU)

theorem gluedOuterWord_side_face (hU : U ⊆ f.domain.incidence.faces) (i : Fin (b+3)) :
    ({gluedOuterWord f d e hU i,gluedOuterWord f d e hU (i+1)}:Finset _) ∈
      RimGluing.finiteFaces (d.replacementGluing f e).orderedGlue 2 := by
  refine (RimGluing.mem_finiteFaces _ _ _).mpr ⟨?_,card_pair
    (fun h => index_ne_next i (gluedOuterWord_injective f d e hU h))⟩
  exact (d.replacementGluing f e).mem_orderedGlue.mpr (Or.inl
    (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,((mem_sizeFaces _ _).mp (outerWord_face f hU i)).1,
      by simp [gluedOuterWord]⟩))

theorem replacement_boundary_exact (hU : U ⊆ f.domain.incidence.faces)
    (s : Finset (ExteriorVertex (U:=U) f ⊕ Fin e.domain.n)) :
    s ∈ (RimGluing.finiteFaces (d.replacementGluing f e).orderedGlue 2).filter
      (fun s => cofaceDegree (d.replacementGluing f e).orderedGlue s=1) ↔
      ∃ i : Fin (b+3), s={gluedOuterWord f d e hU i,gluedOuterWord f d e hU (i+1)} := by
  constructor
  · intro hs
    obtain ⟨hs,hd⟩ := mem_filter.mp hs
    rcases d.replacement_edge_cases f e s hs with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩|⟨i,j,hij,rfl⟩
    · rw [d.replacement_left_edge_degree f e hU ht] at hd
      have hb : f.domain.relabelFace (f.domain.outsideGenerators U) t ∈ f.domain.incidence.boundary f.domain.incidence.faces :=
        mem_filter.mpr ⟨f.domain.exterior_edge_old ht,hd⟩
      rw [f.domain.boundary_exact_rim] at hb
      obtain ⟨i,_,hi⟩ := mem_image.mp hb
      have heq : t = {outerWord f hU i,outerWord f hU (i+1)} := by
        apply f.domain.relabelFace_injective _
        rw [← hi]
        simp [DiskDomain.relabelFace,DiskDomain.rim]
      exact ⟨i,by rw [heq]; simp [gluedOuterWord]⟩
    · rw [d.replacement_right_edge_degree f e ht] at hd
      contradiction
    · change cofaceDegree (d.replacementGluing f e).orderedGlue
        {Sum.inl ((d.replacementGluing f e).leftRim i),Sum.inr ((d.replacementGluing f e).rightRim j)}=1 at hd
      rw [RimGluing.cofaceDegree_cross _ i j hij] at hd
      contradiction
  · rintro ⟨i,rfl⟩
    refine mem_filter.mpr ⟨d.gluedOuterWord_side_face f e hU i,?_⟩
    rw [show ({gluedOuterWord f d e hU i,gluedOuterWord f d e hU (i+1)}:Finset _) =
      ({outerWord f hU i,outerWord f hU (i+1)}:Finset _).image Sum.inl by simp [gluedOuterWord],
      d.replacement_left_edge_degree f e hU (outerWord_face f hU i)]
    have he : f.domain.relabelFace (f.domain.outsideGenerators U) {outerWord f hU i,outerWord f hU (i+1)} =
        f.domain.rim i := by simp [DiskDomain.relabelFace,DiskDomain.rim]
    rw [he]
    exact (mem_filter.mp (f.domain.rim_in_boundary i)).2

end DiskDomain.ActualSubdisk
end
end RandomThresholds.LocalGlobal
