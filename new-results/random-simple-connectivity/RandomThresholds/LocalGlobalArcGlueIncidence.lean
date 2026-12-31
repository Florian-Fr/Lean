import RandomThresholds.LocalGlobalArcGlue

/-! Exact simplicial incidences of the common-boundary-arc gluing.
Triangles are disjoint, common edges are precisely the arc sides,
and all nonseam boundary edges retain their unique coface. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

theorem arcSide_card (k : ℕ) (hk : k<b+3) (i : Fin k) : (D.arcSide k hk i).card=2 := by
  rw [arcSide_eq,card_pair]
  intro h
  have hh := congrArg (fun j : Fin (k+1) => j.val) (D.arcVertex_injective k hk h)
  change i.val=i.val+1 at hh
  omega

theorem arcSide_boundary (k : ℕ) (hk : k<b+3) (i : Fin k) :
    D.arcSide k hk i∈D.incidence.boundary D.incidence.faces :=
  D.rim_in_boundary ⟨i.val,by omega⟩

theorem arcSide_face (k : ℕ) (hk : k<b+3) (i : Fin k) : D.arcSide k hk i∈D.complex :=
  D.rim_face ⟨i.val,by omega⟩

end DiskDomain

namespace ArcGlue
variable {b c k : ℕ} {D : DiskDomain b} {E : DiskDomain c} {V : Type*}
  [DecidableEq V] [Fintype V] (G : ArcGlue D E V k)

def seamSide (i : Fin k) : Finset V := (D.arcSide k G.kD i).image G.left

omit [Fintype V] in
theorem seamSide_eq (i : Fin k) : G.seamSide i=(E.arcSide k G.kE i).image G.right := by
  rw [seamSide,D.arcSide_eq,E.arcSide_eq]
  simp only [image_insert,image_singleton,G.common_label]

omit [Fintype V] in
/-- The exact common-edge family, not just its cardinality. -/
theorem common_edge_iff {s : Finset V} (hc : s.card=2) :
    s∈G.leftPre ∧ s∈G.rightPre ↔ ∃ i, s=G.seamSide i := by
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨u,hu,hu'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hl
    obtain ⟨v,hv,hv'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hr
    have hcom (w : Fin E.n) (hw : w∈v) : ∃ z, G.left z=G.right w := by
      have hm := mem_image_of_mem G.right hw
      rw [hv',← hu'] at hm
      obtain ⟨z,_,hz⟩ := mem_image.mp hm
      exact ⟨z,hz⟩
    obtain ⟨i,hi⟩ := G.common_faces v hv hcom
    have hvc : v.card=2 := by rw [← card_image_of_injective v G.right.injective,hv',hc]
    have he := eq_of_subset_of_card_le hi (by rw [hvc,E.arcSide_card])
    exact ⟨i,by rw [G.seamSide_eq,← he,hv']⟩
  · rintro ⟨i,rfl⟩
    refine ⟨PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,D.arcSide_face k G.kD i,rfl⟩,?_⟩
    rw [G.seamSide_eq]
    exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,E.arcSide_face k G.kE i,rfl⟩

omit [Fintype V] in
theorem no_common_triangle {s : Finset V} (hc : s.card=3) : ¬ (s∈G.leftPre ∧ s∈G.rightPre) := by
  rintro ⟨hl,hr⟩
  obtain ⟨u,hu,hu'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hl
  obtain ⟨v,hv,hv'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hr
  have hcom (w : Fin E.n) (hw : w∈v) : ∃ z, G.left z=G.right w := by
    have hm := mem_image_of_mem G.right hw
    rw [hv',← hu'] at hm
    obtain ⟨z,_,hz⟩ := mem_image.mp hm
    exact ⟨z,hz⟩
  obtain ⟨i,hi⟩ := G.common_faces v hv hcom
  have hle := card_le_card hi
  rw [← card_image_of_injective v G.right.injective,hv',hc,E.arcSide_card] at hle
  omega

def leftTriangles : Finset (Finset V) := (sizeFaces D.complex 3).image (fun t => t.image G.left)
def rightTriangles : Finset (Finset V) := (sizeFaces E.complex 3).image (fun t => t.image G.right)

theorem triangles_eq : RimGluing.finiteFaces G.complex 3 = G.leftTriangles ∪ G.rightTriangles := by
  ext s
  rw [RimGluing.mem_finiteFaces]
  constructor
  · rintro ⟨hs,hc⟩
    rcases G.mem_complex.mp hs with hs|hs
    · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
      rw [card_image_of_injective _ G.left.injective] at hc
      exact mem_union_left _ (mem_image.mpr ⟨t,(mem_sizeFaces _ _).mpr ⟨ht,hc⟩,rfl⟩)
    · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
      rw [card_image_of_injective _ G.right.injective] at hc
      exact mem_union_right _ (mem_image.mpr ⟨t,(mem_sizeFaces _ _).mpr ⟨ht,hc⟩,rfl⟩)
  · intro hs
    rcases mem_union.mp hs with hs|hs
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      have ht' := (mem_sizeFaces _ _).mp ht
      exact ⟨G.mem_complex.mpr (Or.inl (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨t,ht'.1,rfl⟩)),
        by rw [card_image_of_injective _ G.left.injective,ht'.2]⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      have ht' := (mem_sizeFaces _ _).mp ht
      exact ⟨G.mem_complex.mpr (Or.inr (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨t,ht'.1,rfl⟩)),
        by rw [card_image_of_injective _ G.right.injective,ht'.2]⟩

omit [Fintype V] in
theorem triangles_disjoint : Disjoint G.leftTriangles G.rightTriangles := by
  rw [disjoint_left]
  intro s hl hr
  obtain ⟨u,hu,hu'⟩ := mem_image.mp hl
  obtain ⟨v,hv,hv'⟩ := mem_image.mp hr
  have hcard : s.card=3 := by rw [← hu',card_image_of_injective _ G.left.injective,((mem_sizeFaces _ _).mp hu).2]
  exact G.no_common_triangle hcard ⟨PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨u,((mem_sizeFaces _ _).mp hu).1,hu'⟩,
    PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨v,((mem_sizeFaces _ _).mp hv).1,hv'⟩⟩

theorem triangle_count : (RimGluing.finiteFaces G.complex 3).card=D.area+E.area := by
  rw [G.triangles_eq,card_union_of_disjoint G.triangles_disjoint,leftTriangles,rightTriangles,
    card_image_of_injective _ (image_injective G.left.injective),card_image_of_injective _ (image_injective G.right.injective)]
  rfl

omit [Fintype V] in
theorem dimension_two : ∀ s∈G.complex,s.card≤3 := by
  intro s hs
  rcases G.mem_complex.mp hs with hs|hs
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    rw [card_image_of_injective _ G.left.injective]
    exact D.dimension_two _ ht
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    rw [card_image_of_injective _ G.right.injective]
    exact E.dimension_two _ ht

theorem degree_formula (s : Finset V) :
    cofaceDegree G.complex s = (G.leftTriangles.filter (s⊆·)).card +
      (G.rightTriangles.filter (s⊆·)).card := by
  rw [cofaceDegree,G.triangles_eq,filter_union,card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) G.triangles_disjoint

omit [Fintype V] in
theorem degree_left (s : Finset (Fin D.n)) (hs : s.card=2) :
    (G.leftTriangles.filter (s.image G.left⊆·)).card=D.incidence.degree D.incidence.faces s := by
  rw [leftTriangles,RimGluing.card_filter_image _ (image_injective G.left.injective)]
  change _ = ((sizeFaces D.complex 3).filter (fun f => s∈f.powersetCard 2)).card
  congr 1
  ext t
  simp [image_subset_image_iff G.left.injective,mem_powersetCard,hs]

omit [Fintype V] in
theorem degree_right (s : Finset (Fin E.n)) (hs : s.card=2) :
    (G.rightTriangles.filter (s.image G.right⊆·)).card=E.incidence.degree E.incidence.faces s := by
  rw [rightTriangles,RimGluing.card_filter_image _ (image_injective G.right.injective)]
  change _ = ((sizeFaces E.complex 3).filter (fun f => s∈f.powersetCard 2)).card
  congr 1
  ext t
  simp [image_subset_image_iff G.right.injective,mem_powersetCard,hs]

omit [Fintype V] in
theorem degree_left_zero {s : Finset V} (hne : s.Nonempty) (hn : s∉G.leftPre) :
    (G.leftTriangles.filter (s⊆·)).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
  have hm : u.image G.left∈G.leftPre := PreAbstractSimplicialComplex.mem_map_iff.mpr
    ⟨u,((mem_sizeFaces _ _).mp hu).1,rfl⟩
  exact hn ((G.leftPre.isRelLowerSet_faces hm).2 (mem_filter.mp ht).2 hne)

omit [Fintype V] in
theorem degree_right_zero {s : Finset V} (hne : s.Nonempty) (hn : s∉G.rightPre) :
    (G.rightTriangles.filter (s⊆·)).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
  have hm : u.image G.right∈G.rightPre := PreAbstractSimplicialComplex.mem_map_iff.mpr
    ⟨u,((mem_sizeFaces _ _).mp hu).1,rfl⟩
  exact hn ((G.rightPre.isRelLowerSet_faces hm).2 (mem_filter.mp ht).2 hne)

theorem seam_degree (i : Fin k) : cofaceDegree G.complex (G.seamSide i)=2 := by
  rw [G.degree_formula,seamSide,G.degree_left _ (D.arcSide_card k G.kD i)]
  have h := G.seamSide_eq i
  change (D.arcSide k G.kD i).image G.left = _ at h
  rw [h,G.degree_right _ (E.arcSide_card k G.kE i),
    (mem_filter.mp (D.arcSide_boundary k G.kD i)).2,(mem_filter.mp (E.arcSide_boundary k G.kE i)).2]

theorem degree_bounds {s : Finset V} (hs : s∈RimGluing.finiteFaces G.complex 2) :
    0<cofaceDegree G.complex s ∧ cofaceDegree G.complex s≤2 := by
  obtain ⟨hm,hc⟩ := (RimGluing.mem_finiteFaces _ _ _).mp hs
  by_cases h : s∈G.leftPre ∧ s∈G.rightPre
  · obtain ⟨i,rfl⟩ := (G.common_edge_iff hc).mp h
    rw [G.seam_degree]
    decide
  · rcases G.mem_complex.mp hm with hl|hr
    · have hn : s∉G.rightPre := fun h' => h ⟨hl,h'⟩
      rw [G.degree_formula,G.degree_right_zero (card_pos.mp (by omega)) hn,add_zero]
      obtain ⟨u,hu,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hl
      rw [card_image_of_injective _ G.left.injective] at hc
      rw [G.degree_left _ hc]
      exact ⟨D.edge_in_triangle _ ((mem_sizeFaces _ _).mpr ⟨hu,hc⟩),D.degree_le_two _ ((mem_sizeFaces _ _).mpr ⟨hu,hc⟩)⟩
    · have hn : s∉G.leftPre := fun h' => h ⟨h',hr⟩
      rw [G.degree_formula,G.degree_left_zero (card_pos.mp (by omega)) hn,zero_add]
      obtain ⟨u,hu,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hr
      rw [card_image_of_injective _ G.right.injective] at hc
      rw [G.degree_right _ hc]
      exact ⟨E.edge_in_triangle _ ((mem_sizeFaces _ _).mpr ⟨hu,hc⟩),E.degree_le_two _ ((mem_sizeFaces _ _).mpr ⟨hu,hc⟩)⟩

/-- Exact degree-one boundary after deleting the common seam sides
from either original boundary. -/
theorem boundary_iff (s : Finset V) :
    s∈(RimGluing.finiteFaces G.complex 2).filter (fun s => cofaceDegree G.complex s=1) ↔
      ((∃ i : Fin (b+3), k ≤ i.val ∧ s=(D.rim i).image G.left) ∨
       (∃ i : Fin (c+3), k ≤ i.val ∧ s=(E.rim i).image G.right)) := by
  constructor
  · intro hs
    obtain ⟨hs,hdeg⟩ := mem_filter.mp hs
    obtain ⟨hm,hc⟩ := (RimGluing.mem_finiteFaces _ _ _).mp hs
    have hn : ¬ (s∈G.leftPre ∧ s∈G.rightPre) := by
      intro h
      obtain ⟨i,rfl⟩ := (G.common_edge_iff hc).mp h
      rw [G.seam_degree] at hdeg
      contradiction
    rcases G.mem_complex.mp hm with hl|hr
    · have hnot : s∉G.rightPre := fun h => hn ⟨hl,h⟩
      rw [G.degree_formula,G.degree_right_zero (card_pos.mp (by omega)) hnot,add_zero] at hdeg
      obtain ⟨u,hu,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hl
      rw [card_image_of_injective _ G.left.injective] at hc
      rw [G.degree_left _ hc] at hdeg
      have hb : u∈D.incidence.boundary D.incidence.faces := mem_filter.mpr ⟨(mem_sizeFaces _ _).mpr ⟨hu,hc⟩,hdeg⟩
      rw [D.boundary_exact_rim] at hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      refine Or.inl ⟨i,?_,rfl⟩
      by_contra! hi
      let j : Fin k := ⟨i.val,hi⟩
      have he : (D.rim i).image G.left=G.seamSide j := by rfl
      rw [he,G.seamSide_eq] at hnot
      exact hnot (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,E.arcSide_face k G.kE j,rfl⟩)
    · have hnot : s∉G.leftPre := fun h => hn ⟨h,hr⟩
      rw [G.degree_formula,G.degree_left_zero (card_pos.mp (by omega)) hnot,zero_add] at hdeg
      obtain ⟨u,hu,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hr
      rw [card_image_of_injective _ G.right.injective] at hc
      rw [G.degree_right _ hc] at hdeg
      have hb : u∈E.incidence.boundary E.incidence.faces := mem_filter.mpr ⟨(mem_sizeFaces _ _).mpr ⟨hu,hc⟩,hdeg⟩
      rw [E.boundary_exact_rim] at hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      refine Or.inr ⟨i,?_,rfl⟩
      by_contra! hi
      let j : Fin k := ⟨i.val,hi⟩
      have he : (E.rim i).image G.right=G.seamSide j := (G.seamSide_eq j).symm
      rw [he] at hnot
      exact hnot (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,D.arcSide_face k G.kD j,rfl⟩)
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · have hc : (D.rim i).card=2 := ((mem_sizeFaces _ _).mp (mem_filter.mp (D.rim_in_boundary i)).1).2
      have hl : (D.rim i).image G.left∈G.leftPre := PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,D.rim_face i,rfl⟩
      have hnot : (D.rim i).image G.left∉G.rightPre := by
        intro hr
        obtain ⟨j,hj⟩ := (G.common_edge_iff (by rw [card_image_of_injective _ G.left.injective,hc])).mp ⟨hl,hr⟩
        have he := image_injective G.left.injective hj
        have hij := D.boundarySide_inj he
        have hv := congrArg Fin.val hij
        change i.val=j.val at hv
        omega
      refine mem_filter.mpr ⟨(RimGluing.mem_finiteFaces _ _ _).mpr ⟨G.mem_complex.mpr (Or.inl hl),by
        rw [card_image_of_injective _ G.left.injective,hc]⟩,?_⟩
      rw [G.degree_formula,G.degree_left _ hc,G.degree_right_zero (card_pos.mp (by rw [card_image_of_injective _ G.left.injective,hc]; decide)) hnot,
        add_zero,(mem_filter.mp (D.rim_in_boundary i)).2]
    · have hc : (E.rim i).card=2 := ((mem_sizeFaces _ _).mp (mem_filter.mp (E.rim_in_boundary i)).1).2
      have hr : (E.rim i).image G.right∈G.rightPre := PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,E.rim_face i,rfl⟩
      have hnot : (E.rim i).image G.right∉G.leftPre := by
        intro hl
        obtain ⟨j,hj⟩ := (G.common_edge_iff (by rw [card_image_of_injective _ G.right.injective,hc])).mp ⟨hl,hr⟩
        rw [G.seamSide_eq] at hj
        have he := image_injective G.right.injective hj
        have hij := E.boundarySide_inj he
        have hv := congrArg Fin.val hij
        change i.val=j.val at hv
        omega
      refine mem_filter.mpr ⟨(RimGluing.mem_finiteFaces _ _ _).mpr ⟨G.mem_complex.mpr (Or.inr hr),by
        rw [card_image_of_injective _ G.right.injective,hc]⟩,?_⟩
      rw [G.degree_formula,G.degree_right _ hc,G.degree_left_zero (card_pos.mp (by rw [card_image_of_injective _ G.right.injective,hc]; decide)) hnot,
        zero_add,(mem_filter.mp (E.rim_in_boundary i)).2]

end ArcGlue
end
end RandomThresholds.LocalGlobal
