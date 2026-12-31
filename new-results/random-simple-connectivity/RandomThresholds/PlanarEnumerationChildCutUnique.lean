import RandomThresholds.PlanarEnumerationRootBlock
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.Pseudomanifold
variable {V : Type} [LinearOrder V] [Finite V] {A B C D S : PC V} {t : Finset V}

omit [Finite V] in theorem ball_carried_triangle_side (hA : A.IsCombinatorialBall 2)
    (hAb : A.pseudomanifoldBoundary 2=simplexBoundary t)
    (hsub : ∀ f∈A,f.card=3 → f∈C∨f∈D) (hI : C⊓D=simplexBoundary t)
    {f : Finset V} (hf : f∈A) (hc : f.card=3) (hfc : f∈C) : A≤C := by
  intro s hs
  obtain ⟨g,hg,hsg,hgc⟩ := hA.isPure.exists_coface hs
  let F' : {t : Finset V // t∈A ∧ t.card=3} := ⟨f,hf,hc⟩
  let G' : {t : Finset V // t∈A ∧ t.card=3} := ⟨g,hg,hgc⟩
  have hp := ball_dual_path hA F' G'
  have hkey : ∀ W : {t : Finset V // t∈A ∧ t.card=3},
      Relation.ReflTransGen (fun x y : {t : Finset V // t∈A ∧ t.card=3} => RidgeAdjacent 2 x.1 y.1) F' W →
      W.1∈C := by
    intro W hW
    induction hW with
    | refl => exact hfc
    | @tail R T hRT hadj ih =>
      rcases hsub T.1 T.2.1 T.2.2 with hTC|hTD
      · exact hTC
      · have hcard := (ridgeAdjacent_iff_card_inter.mp hadj).2
        have hne : (R.1∩T.1).Nonempty := card_pos.mp (by omega)
        have hrC := (C.isRelLowerSet_faces ih).2 inter_subset_left hne
        have hrD := (D.isRelLowerSet_faces hTD).2 inter_subset_right hne
        have hm : R.1∩T.1∈A.pseudomanifoldBoundary 2 := by
          rw [hAb,← hI]
          exact mem_inf.mpr ⟨hrC,hrD⟩
        obtain ⟨_,r,hr,hrs⟩ := mem_pseudomanifoldBoundary_iff.mp hm
        have he := eq_of_subset_of_card_le hrs (by rw [hcard,(isRidge_iff.mp hr.1).2])
        have hr' : A.IsBoundaryRidge 2 (R.1∩T.1) := he.symm ▸ hr
        obtain ⟨U,_,hU⟩ := (boundary_iff_unique_incident hcard).mp hr'
        have hRI : R.1∈A.incidentFacets 2 (R.1∩T.1) :=
          mem_incidentFacets_iff.mpr ⟨R.2.1,inter_subset_left,R.2.2⟩
        have hTI : T.1∈A.incidentFacets 2 (R.1∩T.1) :=
          mem_incidentFacets_iff.mpr ⟨T.2.1,inter_subset_right,T.2.2⟩
        exact (hU T.1 hTI).trans (hU R.1 hRI).symm ▸ ih
  exact (C.isRelLowerSet_faces (hkey G' hp)).2 hsg (A.isRelLowerSet_faces hs).1

omit [Finite V] in theorem triangle_side_cut_unique (ht : t.card=3)
    (hA : A.IsCombinatorialBall 2) (hB : B.IsCombinatorialBall 2)
    (hC : C.IsCombinatorialBall 2) (hD : D.IsCombinatorialBall 2)
    (hAb : A.pseudomanifoldBoundary 2=simplexBoundary t)
    (hCb : C.pseudomanifoldBoundary 2=simplexBoundary t)
    (hU : A⊔B=S) (hV : C⊔D=S)
    (hI : A⊓B=simplexBoundary t) (hJ : C⊓D=simplexBoundary t)
    {r : Finset V} (hr : r.card=3) (hrA : r∈A) (hrC : r∈C) :
    A=C ∧ B=D := by
  have hAC : A≤C := ball_carried_triangle_side hA hAb (fun f hf _ => by
    have hm : f∈S := hU ▸ mem_sup.mpr (Or.inl hf)
    rwa [← hV,mem_sup] at hm) hJ hrA hr hrC
  have hCA : C≤A := ball_carried_triangle_side hC hCb (fun f hf _ => by
    have hm : f∈S := hV ▸ mem_sup.mpr (Or.inl hf)
    rwa [← hU,mem_sup] at hm) hI hrC hr hrA
  have hEq := le_antisymm hAC hCA
  subst C
  have helper : ∀ P Q R : PC V, Q.IsCombinatorialBall 2 → P⊔Q=S → P⊔R=S → P⊓Q=simplexBoundary t → Q≤R := by
    intro P Q R hQ hPQ hPR hPQI s hs
    obtain ⟨f,hf,hsub,hc⟩ := hQ.isPure.exists_coface hs
    have hm : f∈S := hPQ ▸ mem_sup.mpr (Or.inr hf)
    rw [← hPR,mem_sup] at hm
    have hfR : f∈R := hm.resolve_left (fun hh => by
      have hI : f∈P⊓Q := mem_inf.mpr ⟨hh,hf⟩
      rw [hPQI,mem_simplexBoundary] at hI
      have hlt := card_lt_card hI.2
      omega)
    exact (R.isRelLowerSet_faces hfR).2 hsub (Q.isRelLowerSet_faces hs).1
  exact ⟨rfl,le_antisymm (helper A B D hB hU hV hI) (helper A D B hD hV hU hJ)⟩

omit [Finite V] in theorem graft_cut_intersection (ht : t.card=3) (P : CappedPair t) :
    sdiffFacets P.first (simplex t) 2 ⊓ sdiffFacets P.second (simplex t) 2=simplexBoundary t := by
  have htmem : t∈P.first⊓P.second := P.intersection.symm ▸ mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  apply SetLike.ext
  intro f
  rw [mem_inf,mem_simplexBoundary]
  constructor
  · rintro ⟨ha,hb⟩
    have hm : f∈P.first⊓P.second := mem_inf.mpr ⟨sdiffFacets_le _ _ _ ha,sdiffFacets_le _ _ _ hb⟩
    rw [P.intersection,mem_simplex] at hm
    exact ⟨hm.1,Finset.ssubset_iff_subset_ne.mpr ⟨hm.2,fun he => triangle_not_erase P.first ht (he ▸ ha)⟩⟩
  · intro hf
    have hm : f∈simplexBoundary t := mem_simplexBoundary.mpr hf
    exact ⟨pseudomanifoldBoundary_le _ 2 ((erase_triangle_boundary ht P.first_isSphere (mem_inf.mp htmem).1).symm ▸ hm),
      pseudomanifoldBoundary_le _ 2 ((erase_triangle_boundary ht P.second_isSphere (mem_inf.mp htmem).2).symm ▸ hm)⟩

omit [Finite V] in
/-- A direct child sphere and its root-side complement are uniquely
determined by the full sphere, the separating triangle and a surviving
root triangle. -/
theorem graft_pair_unique (ht : t.card=3) (P Q : CappedPair t)
    (hS : (graftTriangle ht P).sphere=(graftTriangle ht Q).sphere)
    {r : Finset V} (hr : r.card=3) (hrt : r≠t) (hrP : r∈P.first) (hrQ : r∈Q.first) :
    P.first=Q.first ∧ P.second=Q.second := by
  have htP : t∈P.first⊓P.second := P.intersection.symm ▸ mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  have htQ : t∈Q.first⊓Q.second := Q.intersection.symm ▸ mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  have hPA := P.first_isSphere.isCombinatorialBall_eraseFacets (by decide) (isCombinatorialBall_simplex ht) (simplex_le_of_triangle (mem_inf.mp htP).1)
  have hPB := P.second_isSphere.isCombinatorialBall_eraseFacets (by decide) (isCombinatorialBall_simplex ht) (simplex_le_of_triangle (mem_inf.mp htP).2)
  have hQA := Q.first_isSphere.isCombinatorialBall_eraseFacets (by decide) (isCombinatorialBall_simplex ht) (simplex_le_of_triangle (mem_inf.mp htQ).1)
  have hQB := Q.second_isSphere.isCombinatorialBall_eraseFacets (by decide) (isCombinatorialBall_simplex ht) (simplex_le_of_triangle (mem_inf.mp htQ).2)
  have hc := triangle_side_cut_unique ht hPA hPB hQA hQB
    (erase_triangle_boundary ht P.first_isSphere (mem_inf.mp htP).1)
    (erase_triangle_boundary ht Q.first_isSphere (mem_inf.mp htQ).1) rfl hS.symm
    (graft_cut_intersection ht P) (graft_cut_intersection ht Q) hr
    ((erase_triangle_facet_iff ht hr).mpr ⟨hrP,hrt⟩) ((erase_triangle_facet_iff ht hr).mpr ⟨hrQ,hrt⟩)
  constructor
  · rw [← sup_eraseFacets_eq_self P.first_isSphere.isPure (simplex_le_of_triangle (mem_inf.mp htP).1),
      ← sup_eraseFacets_eq_self Q.first_isSphere.isPure (simplex_le_of_triangle (mem_inf.mp htQ).1),hc.1]
  · rw [← sup_eraseFacets_eq_self P.second_isSphere.isPure (simplex_le_of_triangle (mem_inf.mp htP).2),
      ← sup_eraseFacets_eq_self Q.second_isSphere.isPure (simplex_le_of_triangle (mem_inf.mp htQ).2),hc.2]

#print axioms graft_pair_unique
end RandomThresholds.PlanarEnumeration
