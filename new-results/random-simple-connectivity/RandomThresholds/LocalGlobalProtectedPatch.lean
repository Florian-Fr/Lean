import RandomThresholds.LocalGlobalWeakCircleLoop

/-! A private ordered annulus protects the boundary of an arbitrary
weak drawn disk, at precisely two extra triangles per boundary edge.
Only the small inserted patch needs this collar. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace WeakDrawnDisk
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}
  {γ : WeakDrawnCircle K b} (e : WeakDrawnDisk γ)

def protectionGluing : RimGluing (indexCycleComplex b) e.domain.complex K b where
  leftRim := id
  rightRim := e.domain.boundaryVertex
  left_inj := Function.injective_id
  right_inj := e.domain.boundary_inj
  left_edge i := (indexCycleComplex b).isEdge_iff.mpr ⟨indexEdge i,indexEdge_mem i,by simp [indexEdge],by simp [indexEdge]⟩
  right_edge := e.domain.boundary_isEdge
  leftMap := γ.vertex
  rightMap := e.vertexMap
  left_simplicial s hs := by
    obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp hs
    obtain ⟨t,ht,h₁,h₂⟩ := K.isEdge_iff.mp (γ.edge i)
    refine ⟨t,ht,fun v hv => ?_⟩
    have hm := hi hv
    simp only [indexEdge,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl <;> assumption
  right_simplicial := e.simplicial
  agreement i := (e.boundary_agrees i).symm

theorem protection_left_rim (x : (indexCycleComplex b).Realization) :
    (e.protectionGluing.leftRimHomeo x).val = x := by
  apply Subtype.ext
  rw [RimGluing.leftRimHomeo_val]
  change Finsupp.mapDomain id x.val = x.val
  simp

theorem protection_right_rim (x : (indexCycleComplex b).Realization) :
    (e.protectionGluing.rightRimHomeo x).val = (e.domain.domainRimHomeo x).val := by
  apply Subtype.ext
  rw [RimGluing.rightRimHomeo_val,DiskDomain.domainRimHomeo_val]
  rfl

def protectionHomeo : e.protectionGluing.orderedGlue.Realization ≃ₜ DiskBall := by
  let G := e.protectionGluing
  let u := indexCycleSphereHomeo b
  let h := Classical.choose e.domain.disk_pair_homeo
  have hp := Classical.choose_spec e.domain.disk_pair_homeo
  let h' := reMarkDisk _ h hp e.domain.domainRimHomeo u
  have hr (x : (indexCycleComplex b).Realization) :
      h' (G.rightRimHomeo x).val = sphereInDisk (u x) := by
    change h' (e.protectionGluing.rightRimHomeo x).val = _
    rw [e.protection_right_rim]
    exact Subtype.ext (reMarkDisk_boundary _ h hp e.domain.domainRimHomeo u x)
  let outer : (indexCycleComplex b).Realization → DiskBall := sphereInDisk ∘ u
  have hio : Function.Injective outer := fun x y hxy => u.injective (Subtype.ext (congrArg (fun z : DiskBall => z.val) hxy))
  have ho : Continuous outer := by
    exact (show Continuous sphereInDisk from by unfold sphereInDisk; fun_prop).comp u.continuous
  have hs (a : (indexCycleComplex b).Realization) (z : DiskBall) :
      outer a = id z ↔ ∃ x, a=(G.leftRimHomeo x).val ∧ z=sphereInDisk (u x) := by
    change outer a=z ↔ _
    constructor
    · intro hz
      exact ⟨a,(e.protection_left_rim a).symm,hz.symm⟩
    · rintro ⟨x,hx,rfl⟩
      change a=(e.protectionGluing.leftRimHomeo x).val at hx
      rw [e.protection_left_rim] at hx
      rw [hx]
      rfl
  exact G.actualThreePiece.homeo (radialThreePiece u h' hr outer id ho continuous_id hio
    Function.injective_id hs (fun y => Or.inr ⟨y,rfl⟩))

theorem indexCycle_dimension (s : Finset (Fin (b+3))) (hs : s∈indexCycleComplex b) :
    s.card≤2 := by
  obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp hs
  exact (card_le_card hi).trans (by rw [indexEdge_card])

theorem indexCycle_no_triangles : sizeFaces (indexCycleComplex b) 3=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  have h := indexCycle_dimension s ((mem_sizeFaces _ _).mp hs).1
  have hc := ((mem_sizeFaces _ _).mp hs).2
  omega

theorem protection_left_degree {s : Finset (Fin (b+3))} (hs : s∈sizeFaces (indexCycleComplex b) 2) :
    cofaceDegree e.protectionGluing.orderedGlue (s.image Sum.inl)=1 := by
  classical
  obtain ⟨hm,hc⟩ := (mem_sizeFaces _ _).mp hs
  obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp hm
  have he : s=indexEdge i := eq_of_subset_of_card_le hi (by rw [indexEdge_card,hc])
  rw [RimGluing.cofaceDegree_inl _ _ hc,cofaceDegree_sizeFaces _ _ hc,indexCycle_no_triangles]
  have h : ∃ j, s={e.protectionGluing.leftRim j,e.protectionGluing.leftRim (j+1)} := ⟨i,he⟩
  simp [h]

theorem protection_right_degree {s : Finset (Fin e.domain.n)} (hs : s∈sizeFaces e.domain.complex 2) :
    cofaceDegree e.protectionGluing.orderedGlue (s.image Sum.inr)=2 := by
  classical
  rw [RimGluing.cofaceDegree_inr _ _ ((mem_sizeFaces _ _).mp hs).2,
    cofaceDegree_sizeFaces _ _ ((mem_sizeFaces _ _).mp hs).2]
  change e.domain.incidence.degree e.domain.incidence.faces s +
    (if ∃ i, s=e.domain.rim i then 1 else 0)=2
  have hiff : (∃ i, s=e.domain.rim i) ↔ s∈e.domain.incidence.boundary e.domain.incidence.faces := by
    rw [e.domain.boundary_exact_rim]
    exact ⟨fun ⟨i,hi⟩ => mem_image.mpr ⟨i,mem_univ _,hi.symm⟩,fun h => by
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact ⟨i,hi.symm⟩⟩
  simp only [hiff]
  have hl := e.domain.degree_le_two s hs
  have hp := e.domain.edge_in_triangle s hs
  change e.domain.incidence.degree e.domain.incidence.faces s ≤ 2 at hl
  change 0 < e.domain.incidence.degree e.domain.incidence.faces s at hp
  by_cases h : s∈e.domain.incidence.boundary e.domain.incidence.faces
  · rw [ite_eq_left h,(mem_filter.mp h).2]
  · rw [ite_eq_right h,add_zero]
    have hn : e.domain.incidence.degree e.domain.incidence.faces s ≠ 1 := fun h' => h (mem_filter.mpr ⟨hs,h'⟩)
    omega

/-- Both the positive degree and exact boundary determination follow
from the three disjoint categories of actual annulus edges. -/
theorem protection_edge_class (s : Finset (Fin (b+3) ⊕ Fin e.domain.n))
    (hs : s∈RimGluing.finiteFaces e.protectionGluing.orderedGlue 2) :
    (cofaceDegree e.protectionGluing.orderedGlue s=1 ∧ ∃ i, s=(indexEdge i).image Sum.inl) ∨
      cofaceDegree e.protectionGluing.orderedGlue s=2 := by
  classical
  let G := e.protectionGluing
  have hleft (t : Finset (Fin (b+3))) (ht : t∈sizeFaces (indexCycleComplex b) 2) :
      cofaceDegree G.orderedGlue (t.image Sum.inl)=1 ∧ ∃ i, t.image (Sum.inl : Fin (b+3) → Fin (b+3) ⊕ Fin e.domain.n)=(indexEdge i).image Sum.inl := by
    obtain ⟨hm,hc⟩ := (mem_sizeFaces _ _).mp ht
    obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp hm
    exact ⟨e.protection_left_degree ht,⟨i,congrArg (fun t : Finset (Fin (b+3)) => t.image (Sum.inl : Fin (b+3) → Fin (b+3) ⊕ Fin e.domain.n))
      (eq_of_subset_of_card_le hi (by rw [indexEdge_card,hc]))⟩⟩
  obtain ⟨hm,hc⟩ := (RimGluing.mem_finiteFaces _ _ _).mp hs
  rcases G.mem_orderedGlue.mp hm with hm|hm|hm
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hm
    rw [card_image_of_injective _ Sum.inl_injective] at hc
    exact Or.inl (hleft t ((mem_sizeFaces _ _).mpr ⟨ht,hc⟩))
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hm
    rw [card_image_of_injective _ Sum.inr_injective] at hc
    exact Or.inr (e.protection_right_degree ((mem_sizeFaces _ _).mpr ⟨ht,hc⟩))
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hm
    rw [card_image_of_injective _ G.annulusVertex.injective] at hc
    obtain ⟨⟨i,k⟩,⟨j,l⟩,hij,rfl⟩ := card_eq_two.mp hc
    rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl <;>
      rcases Fin.exists_fin_two.mp ⟨l,rfl⟩ with rfl|rfl
    · have hi : i≠j := fun h => hij (by rw [h])
      obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
      have he := indexEdge_eq_of_contains hi (mem_cylinderStaircase.mp (hr (mem_insert_self _ _))).1
        (mem_cylinderStaircase.mp (hr (mem_insert_of_mem (mem_singleton_self _)))).1
      have heq : ({(i,(0:Fin 2)),(j,0)}:Finset _).image G.annulusVertex =
          (indexEdge r.2).image Sum.inl := by
        simp only [image_insert,image_singleton,RimGluing.annulusVertex_zero]
        change ({Sum.inl i,Sum.inl j}:Finset _) = _
        rw [he]
        simp
      rw [heq]
      exact Or.inl (hleft _ ((mem_sizeFaces _ _).mpr ⟨indexEdge_mem _,indexEdge_card _⟩))
    · simp only [image_insert,image_singleton,RimGluing.annulusVertex_zero,RimGluing.annulusVertex_one]
      exact Or.inr (G.cofaceDegree_cross i j ht)
    · rw [show ({(i,(1:Fin 2)),(j,0)} : Finset (Fin (b+3) × Fin 2)) = {(j,0),(i,1)} from pair_comm _ _] at ht ⊢
      simp only [image_insert,image_singleton,RimGluing.annulusVertex_zero,RimGluing.annulusVertex_one]
      exact Or.inr (G.cofaceDegree_cross j i ht)
    · have hi : i≠j := fun h => hij (by rw [h])
      obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
      have he := indexEdge_eq_of_contains hi (mem_cylinderStaircase.mp (hr (mem_insert_self _ _))).1
        (mem_cylinderStaircase.mp (hr (mem_insert_of_mem (mem_singleton_self _)))).1
      have hpair' := congrArg (fun s => s.image G.rightRim) he.symm
      have heq : ({(i,(1:Fin 2)),(j,1)}:Finset _).image G.annulusVertex =
          ({G.rightRim r.2,G.rightRim (r.2+1)}:Finset _).image Sum.inr := by
        simp [indexEdge] at hpair'
        simp only [image_insert,image_singleton,RimGluing.annulusVertex_one]
        simpa only [image_insert,image_singleton] using congrArg (fun s : Finset (Fin e.domain.n) => s.image (Sum.inr : Fin e.domain.n → Fin (b+3) ⊕ Fin e.domain.n)) hpair'
      rw [heq]
      exact Or.inr (e.protection_right_degree ((mem_sizeFaces _ _).mpr ⟨e.domain.rim_face r.2,card_pair
        (fun h => index_ne_next r.2 (e.domain.boundary_inj h))⟩))


theorem protection_outer_face (s : Finset (Fin (b+3) ⊕ Fin e.domain.n))
    (hs : s∈e.protectionGluing.orderedGlue)
    (hleft : ∀ v∈s, ∃ i, v=Sum.inl i) : ∃ i, s ⊆ (indexEdge i).image Sum.inl := by
  let G := e.protectionGluing
  rcases G.mem_orderedGlue.mp hs with hs|hs|hs
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp ht
    exact ⟨i,image_subset_image hi⟩
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    obtain ⟨v,hv⟩ := (e.domain.complex.isRelLowerSet_faces ht).1
    obtain ⟨i,hi⟩ := hleft (Sum.inr v) (mem_image_of_mem _ hv)
    contradiction
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
    refine ⟨r.2,?_⟩
    intro v hv
    obtain ⟨⟨i,l⟩,hp,rfl⟩ := mem_image.mp hv
    have hil := (mem_cylinderStaircase.mp (hr hp)).1
    rcases Fin.exists_fin_two.mp ⟨l,rfl⟩ with rfl|rfl
    · simpa [G,protectionGluing] using mem_image_of_mem (Sum.inl : Fin (b+3) → Fin (b+3) ⊕ Fin e.domain.n) hil
    · obtain ⟨j,hj⟩ := hleft (G.annulusVertex (i,1)) (mem_image_of_mem _ hp)
      rw [RimGluing.annulusVertex_one] at hj
      contradiction

theorem protection_boundary_exact (s : Finset (Fin (b+3) ⊕ Fin e.domain.n)) :
    s∈(RimGluing.finiteFaces e.protectionGluing.orderedGlue 2).filter
        (fun t => cofaceDegree e.protectionGluing.orderedGlue t=1) ↔
      ∃ i, s=(indexEdge i).image Sum.inl := by
  constructor
  · intro hs
    rcases e.protection_edge_class s (mem_filter.mp hs).1 with h|h
    · exact h.2
    · have hd := (mem_filter.mp hs).2
      omega
  · rintro ⟨i,rfl⟩
    refine mem_filter.mpr ⟨?_,e.protection_left_degree ((mem_sizeFaces _ _).mpr ⟨indexEdge_mem i,indexEdge_card i⟩)⟩
    apply (RimGluing.mem_finiteFaces _ _ _).mpr
    exact ⟨e.protectionGluing.leftPre_le (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,indexEdge_mem i,rfl⟩),
      by rw [card_image_of_injective _ Sum.inl_injective,indexEdge_card]⟩

/-- The protected disk has exactly the old boundary word. Its outer
rim is induced, and its new area is the old area plus twice the
perimeter. -/
def protectedDomain : DiskDomain b := by
  let G := e.protectionGluing
  let V := Fin (b+3) ⊕ Fin e.domain.n
  let E := FiniteRelabel.equivFin (V:=V)
  let C := FiniteRelabel.relabel G.orderedGlue
  let w : Fin (b+3) → Fin (Fintype.card V) := fun i => E.symm (Sum.inl i)
  have hw : Function.Injective w := E.symm.injective.comp Sum.inl_injective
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
    rcases e.protection_edge_class _ ((hface s 2).mp hs) with h|h
    · rw [h.1]; decide
    · rw [h]; decide
  let I := simplexIncidence C (fun s hs => (hdeg s hs).2)
  have hb : I.boundary I.faces = univ.image fun i => ({w i,w (i+1)}:Finset _) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hs,hd⟩ := mem_filter.mp hs
      change s∈sizeFaces C 2 at hs
      change ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card=1 at hd
      rw [FiniteRelabel.relabel_degree G.orderedGlue s ((mem_sizeFaces _ _).mp hs).2] at hd
      obtain ⟨i,hi⟩ := (e.protection_boundary_exact _).mp
        (mem_filter.mpr ⟨(hface s 2).mp hs,hd⟩)
      refine mem_image.mpr ⟨i,mem_univ _,FiniteRelabel.faceLabel_injective ?_⟩
      rw [hi]
      simp [FiniteRelabel.faceLabel,w,E,indexEdge]
    · intro hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      have heq : FiniteRelabel.faceLabel ({w i,w (i+1)}:Finset _) =
          (indexEdge i).image Sum.inl := by simp [FiniteRelabel.faceLabel,w,E,indexEdge]
      obtain ⟨hm,hd⟩ := mem_filter.mp ((e.protection_boundary_exact _).mpr ⟨i,heq⟩)
      have hs := (hface _ 2).mpr hm
      refine mem_filter.mpr ⟨hs,?_⟩
      change ((sizeFaces C 3).filter fun t => ({w i,w (i+1)}:Finset _)∈t.powersetCard 2).card=1
      rw [FiniteRelabel.relabel_degree G.orderedGlue _ ((mem_sizeFaces _ _).mp hs).2]
      exact hd
  exact ⟨Fintype.card V,C,FiniteRelabel.relabel_dimension G.orderedGlue (G.orderedGlue_dimension_two
      (fun s hs => (indexCycle_dimension s hs).trans (by decide)) e.domain.dimension_two),
    ⟨(FiniteRelabel.realizationHomeo G.orderedGlue).trans e.protectionHomeo⟩,
    (fun s hs => (hdeg s hs).2),(fun s hs => (hdeg s hs).1),w,hw,hside,hb⟩

theorem protectedDomain_area : e.protectedDomain.area=e.domain.area+2*(b+3) := by
  change (sizeFaces (FiniteRelabel.relabel e.protectionGluing.orderedGlue) 3).card=_
  rw [FiniteRelabel.relabel_area,RimGluing.orderedGlue_triangle_count]
  change (sizeFaces (indexCycleComplex b) 3).card+e.domain.area+2*(b+3)=_
  simp [indexCycle_no_triangles]

theorem protectedDomain_inducedRim (s : Finset (Fin e.protectedDomain.n)) (hs : s∈e.protectedDomain.complex)
    (h : ∀ v∈s,∃ i,v=e.protectedDomain.boundaryVertex i) :
    ∃ i,s⊆e.protectedDomain.rim i := by
  have hm : FiniteRelabel.faceLabel (V:=Fin (b+3) ⊕ Fin e.domain.n) s∈e.protectionGluing.orderedGlue :=
    (FiniteRelabel.mem_relabel _).mp hs
  have hl (v : Fin (b+3) ⊕ Fin e.domain.n) (hv : v∈FiniteRelabel.faceLabel (V:=Fin (b+3) ⊕ Fin e.domain.n) s) :
      ∃ i,v=Sum.inl i := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    obtain ⟨i,rfl⟩ := h a ha
    refine ⟨i,?_⟩
    change (FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ Fin e.domain.n)) ((FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ Fin e.domain.n)).symm (Sum.inl i))=_
    simp
  obtain ⟨i,hi⟩ := e.protection_outer_face _ hm hl
  refine ⟨i,?_⟩
  have heq : FiniteRelabel.faceLabel (V:=Fin (b+3) ⊕ Fin e.domain.n) (e.protectedDomain.rim i) = (indexEdge i).image Sum.inl := by
    change FiniteRelabel.faceLabel (V:=Fin (b+3) ⊕ Fin e.domain.n) ({(FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ Fin e.domain.n)).symm (Sum.inl i),(FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ Fin e.domain.n)).symm (Sum.inl (i+1))}:Finset _) = _
    simp [FiniteRelabel.faceLabel,indexEdge]
  rw [← heq] at hi
  exact map_subset_map.mp hi

def protectedDrawing : WeakDrawnDisk γ where
  domain := e.protectedDomain
  vertexMap := e.protectionGluing.gluedMap ∘ (FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ Fin e.domain.n))
  simplicial s hs := by
    obtain ⟨t,ht,hm⟩ := e.protectionGluing.orderedGlueMap_simplicial _ ((FiniteRelabel.mem_relabel _).mp hs)
    exact ⟨t,ht,fun v hv => hm _ (mem_map_of_mem _ hv)⟩
  boundary_agrees i := by
    change e.protectionGluing.gluedMap ((FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ Fin e.domain.n)) ((FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ Fin e.domain.n)).symm (Sum.inl i))) = _
    rw [Equiv.apply_symm_apply]
    rfl

end WeakDrawnDisk
end
end RandomThresholds.LocalGlobal
