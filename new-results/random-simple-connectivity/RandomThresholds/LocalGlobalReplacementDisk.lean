import RandomThresholds.LocalGlobalFiniteRelabel

/-! Actual drawn-disk replacement and its minimum-area consequence.
The private collar makes the replacement simplicial without
identifying unintended diagonals, at exactly two triangles per rim
edge. All disk-domain obligations, including original perimeter,
are proved. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace DiskDomain.ActualSubdisk
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b c : ℕ}
  {γ : WeakDrawnCircle K b} (f : WeakDrawnDisk γ)
  {U : Finset (Finset (Fin f.domain.n))} (d : f.domain.ActualSubdisk U c)
  (e : WeakDrawnDisk (d.subCircle f))

/-- A genuine replacement weak drawn disk, with precisely the original
boundary word and the exact collar area loss. -/
theorem exists_replacementDisk (hU : U ⊆ f.domain.incidence.faces)
    (hne : U.Nonempty) (hconn : f.domain.incidence.DualConnected U)
    (hminimal : ∀ C ⊆ f.domain.incidence.boundary U, EvenEdges id C → C=∅ ∨ C=f.domain.incidence.boundary U) :
    ∃ g : WeakDrawnDisk γ, g.domain.area =
      (f.domain.incidence.faces \ U).card + e.domain.area + 2*(c+3) := by
  let G := d.replacementGluing f e
  let V := ExteriorVertex (U:=U) f ⊕ Fin e.domain.n
  let C := FiniteRelabel.relabel G.orderedGlue
  let E := FiniteRelabel.equivFin (V:=V)
  let w : Fin (b+3) → Fin (Fintype.card V) := fun i => E.symm (gluedOuterWord f d e hU i)
  have hw : Function.Injective w := E.symm.injective.comp (gluedOuterWord_injective f d e hU)
  have hside : Function.Injective (fun i => ({w i,w (i+1)}:Finset _)) := by
    intro i j h
    apply cycle_pair_inj
    apply image_injective hw
    simpa using h
  have hface (s : Finset (Fin (Fintype.card V))) (n : ℕ) :
      s ∈ sizeFaces C n ↔ FiniteRelabel.faceLabel s ∈ RimGluing.finiteFaces G.orderedGlue n := by
    rw [mem_sizeFaces,RimGluing.mem_finiteFaces,FiniteRelabel.faceLabel_card]
    exact and_congr (FiniteRelabel.mem_relabel _) Iff.rfl
  have hdeg (s : Finset (Fin (Fintype.card V))) (hs : s∈sizeFaces C 2) :
      0 < ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card ∧
      ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card≤2 := by
    rw [FiniteRelabel.relabel_degree G.orderedGlue s ((mem_sizeFaces _ _).mp hs).2]
    exact d.replacement_degree_bounds f e hU _ ((hface s 2).mp hs)
  let I := simplexIncidence C (fun s hs => (hdeg s hs).2)
  have hb : I.boundary I.faces = univ.image fun i => ({w i,w (i+1)}:Finset _) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hs,hd⟩ := mem_filter.mp hs
      change s∈sizeFaces C 2 at hs
      change ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card=1 at hd
      rw [FiniteRelabel.relabel_degree G.orderedGlue s ((mem_sizeFaces _ _).mp hs).2] at hd
      obtain ⟨i,hi⟩ := (d.replacement_boundary_exact f e hU _).mp
        (mem_filter.mpr ⟨(hface s 2).mp hs,hd⟩)
      refine mem_image.mpr ⟨i,mem_univ _,FiniteRelabel.faceLabel_injective ?_⟩
      rw [hi]
      simp [FiniteRelabel.faceLabel,w,E]
    · intro hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      have heq : FiniteRelabel.faceLabel ({w i,w (i+1)}:Finset _) =
          {gluedOuterWord f d e hU i,gluedOuterWord f d e hU (i+1)} := by simp [FiniteRelabel.faceLabel,w,E]
      have hm := (d.replacement_boundary_exact f e hU _).mpr ⟨i,heq⟩
      obtain ⟨hm,hd⟩ := mem_filter.mp hm
      have hs := (hface _ 2).mpr hm
      refine mem_filter.mpr ⟨hs,?_⟩
      change ((sizeFaces C 3).filter fun t => ({w i,w (i+1)}:Finset _)∈t.powersetCard 2).card=1
      rw [FiniteRelabel.relabel_degree G.orderedGlue _ ((mem_sizeFaces _ _).mp hs).2]
      exact hd
  obtain ⟨hHomeo,_⟩ := d.exists_replacementHomeo f e hU hne hconn hminimal
  let N : DiskDomain b :=
    ⟨Fintype.card V,C,FiniteRelabel.relabel_dimension G.orderedGlue (G.orderedGlue_dimension_two
      (f.domain.genRegion_dimension_two (f.domain.outsideGenerators_faces U)) e.domain.dimension_two),
      ⟨(FiniteRelabel.realizationHomeo G.orderedGlue).trans
        (hHomeo.trans (Classical.choice f.domain.diskHomeo))⟩,
      (fun s hs => (hdeg s hs).2),(fun s hs => (hdeg s hs).1),w,hw,hside,hb⟩
  let g : WeakDrawnDisk γ := ⟨N,G.gluedMap ∘ E,?_,?_⟩
  · refine ⟨g,?_⟩
    change (sizeFaces C 3).card=_
    rw [FiniteRelabel.relabel_area]
    exact d.replacement_area_count f e
  · intro s hs
    obtain ⟨t,ht,hm⟩ := G.orderedGlueMap_simplicial _ ((FiniteRelabel.mem_relabel _).mp hs)
    exact ⟨t,ht,fun v hv => hm _ (mem_map_of_mem _ hv)⟩
  · intro i
    change G.gluedMap (E (E.symm (gluedOuterWord f d e hU i))) = γ.vertex i
    rw [E.apply_symm_apply]
    change f.vertexMap (f.domain.relabelVertex _ (outerWord f hU i)) = γ.vertex i
    rw [outerWord_label,f.boundary_agrees]

omit e in
/-- Any actual Jordan subdisk of a globally minimum weak drawn disk
has area at most its own minimum area plus twice its perimeter. -/
theorem subdisk_minimum_comparison (hU : U ⊆ f.domain.incidence.faces)
    (hne : U.Nonempty) (hconn : f.domain.incidence.DualConnected U)
    (hminimal : ∀ C ⊆ f.domain.incidence.boundary U, EvenEdges id C → C=∅ ∨ C=f.domain.incidence.boundary U)
    (hmin : f.domain.area=γ.minimumArea) :
    U.card ≤ (d.subCircle f).minimumArea + 2*(c+3) := by
  obtain ⟨e,he⟩ := (d.subCircle f).exists_minimum ⟨d.subDrawing f⟩
  obtain ⟨g,hg⟩ := d.exists_replacementDisk f e hU hne hconn hminimal
  have hge := γ.minimum_le g
  rw [← hmin,hg,he] at hge
  have hCard := card_sdiff_add_card_eq_card hU
  rw [f.domain.area_eq_faces_card] at hge
  omega

omit e in
theorem subdisk_minimum_le_area :
    (d.subCircle f).minimumArea ≤ U.card := by
  have h := (d.subCircle f).minimum_le (d.subDrawing f)
  rw [show (d.subDrawing f).domain.area = U.card from d.area_eq] at h
  exact h

end DiskDomain.ActualSubdisk
end
end RandomThresholds.LocalGlobal
