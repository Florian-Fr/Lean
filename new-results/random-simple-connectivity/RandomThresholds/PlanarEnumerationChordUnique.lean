import RandomThresholds.PlanarEnumerationMergePair
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb TopComb.Pseudomanifold
variable {V : Type} [LinearOrder V] [Finite V] {A B C D K : PC V} {e : Finset V}

omit [Finite V] in theorem ball_carried_chord_side (hA : A.IsCombinatorialBall 2)
    (hAe : A.IsBoundaryRidge 2 e)
    (hsub : ∀ f∈A, f.card=3 → f∈C ∨ f∈D) (hI : C⊓D=PreAbstractSimplicialComplex.simplex e)
    {f : Finset V} (hf : f∈A) (hc : f.card=3) (hfc : f∈C) : A≤C := by
  intro s hs
  obtain ⟨g,hg,hsg,hgc⟩ := hA.isPure.exists_coface hs
  let F' : {t : Finset V // t∈A ∧ t.card=3} := ⟨f,hf,hc⟩
  let G' : {t : Finset V // t∈A ∧ t.card=3} := ⟨g,hg,hgc⟩
  have hp := ball_dual_path hA F' G'
  have he := (isRidge_iff.mp hAe.1).2
  obtain ⟨U,_,hU⟩ := (boundary_iff_unique_incident he).mp hAe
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
        have hm : R.1∩T.1∈C⊓D := mem_inf.mpr ⟨hrC,hrD⟩
        rw [hI,mem_simplex] at hm
        have hEq := eq_of_subset_of_card_le hm.2 (by omega : e.card≤(R.1∩T.1).card)
        have hRI : R.1∈A.incidentFacets 2 e :=
          mem_incidentFacets_iff.mpr ⟨R.2.1,hEq ▸ inter_subset_left,R.2.2⟩
        have hTI : T.1∈A.incidentFacets 2 e :=
          mem_incidentFacets_iff.mpr ⟨T.2.1,hEq ▸ inter_subset_right,T.2.2⟩
        exact (hU T.1 hTI).trans (hU R.1 hRI).symm ▸ ih
  exact (C.isRelLowerSet_faces (hkey G' hp)).2 hsg (A.isRelLowerSet_faces hs).1

theorem chord_cut_unique {z : V}
    (hA : A.IsCombinatorialBall 2) (hB : B.IsCombinatorialBall 2)
    (hC : C.IsCombinatorialBall 2) (hD : D.IsCombinatorialBall 2)
    (hK : K.IsCombinatorialBall 2) (he : e.card=2)
    (hu : A⊔B=K) (hv : C⊔D=K)
    (hi : A⊓B=PreAbstractSimplicialComplex.simplex e) (hj : C⊓D=PreAbstractSimplicialComplex.simplex e)
    (hz : z∉e) (hAz : z∈A.vertices) (hCz : z∈C.vertices) :
    A=C ∧ B=D := by
  have hWA : (A⊔B).IsWeakPseudomanifold 2 := hu.symm ▸ PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold hK
  have hWC : (C⊔D).IsWeakPseudomanifold 2 := hv.symm ▸ PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold hK
  have hAb := (chord_boundary_both hA hB hWA he hi).1
  have hCb := (chord_boundary_both hC hD hWC he hj).1
  have helper : ∀ P Q R S : PC V,
      P.IsCombinatorialBall 2 → P.IsBoundaryRidge 2 e →
      P⊔Q=K → R⊔S=K → R⊓S=PreAbstractSimplicialComplex.simplex e →
      z∈P.vertices → z∈R.vertices → P≤R := by
    intro P Q R S hP hPe hPQ hRS hRSI hPz hRz
    have hzS : z∉S.vertices := by
      intro hm
      have hh : z∈R.vertices∩S.vertices := ⟨hRz,hm⟩
      have hv := congrArg PreAbstractSimplicialComplex.vertices hRSI
      rw [vertices_inf_eq,vertices_simplex_eq] at hv
      rw [hv] at hh
      exact hz hh
    have hcover : ∀ f∈P, f.card=3 → f∈R∨f∈S := by
      intro f hf _
      have hm : f∈K := hPQ ▸ PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl hf)
      rwa [← hRS,PreAbstractSimplicialComplex.mem_sup] at hm
    obtain ⟨f,hf,hsub,hc⟩ := hP.isPure.exists_coface hPz
    have hfR : f∈R := (hcover f hf hc).resolve_right (fun hh => hzS ((S.isRelLowerSet_faces hh).2 hsub (by simp)))
    exact ball_carried_chord_side hP hPe hcover hRSI hf hc hfR
  have hAC := helper A B C D hA hAb hu hv hj hAz hCz
  have hCA := helper C D A B hC hCb hv hu hi hCz hAz
  have hEq := le_antisymm hAC hCA
  subst C
  have helper₂ : ∀ P Q R : PC V, Q.IsCombinatorialBall 2 → P⊔Q=K → P⊔R=K → P⊓Q=PreAbstractSimplicialComplex.simplex e → Q≤R := by
    intro P Q R hQ hPQ hPR hPQI s hs
    obtain ⟨f,hf,hsub,hc⟩ := hQ.isPure.exists_coface hs
    have hm : f∈K := hPQ ▸ PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr hf)
    rw [← hPR,PreAbstractSimplicialComplex.mem_sup] at hm
    have hfR : f∈R := hm.resolve_left (fun hh => by
      have hI : f∈P⊓Q := mem_inf.mpr ⟨hh,hf⟩
      rw [hPQI,mem_simplex] at hI
      have hh := card_le_card hI.2
      omega)
    exact (R.isRelLowerSet_faces hfR).2 hsub (Q.isRelLowerSet_faces hs).1
  exact ⟨rfl,le_antisymm (helper₂ A B D hB hu hv hi) (helper₂ A D B hD hv hu hj)⟩

#print axioms ball_carried_chord_side
#print axioms chord_cut_unique
end RandomThresholds.PlanarEnumeration
