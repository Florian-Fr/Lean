import RandomThresholds.PlanarEnumerationDisjointCharts
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V] {A B : PC V} {x y z : V}

omit [Finite V] in theorem triangle_pair_classification {f : Finset V} (hc : f.card=2)
    (hs : f⊆{x,y,z}) : f={x,y} ∨ f={x,z} ∨ f={y,z} := by
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp hc
  have hu := hs (show u∈f by rw [he]; simp)
  have hv := hs (show v∈f by rw [he]; simp)
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first | exact False.elim (huv rfl) | exact Or.inl he | exact Or.inl (he.trans (pair_comm _ _)) | exact Or.inr (Or.inl he) | exact Or.inr (Or.inl (he.trans (pair_comm _ _))) | exact Or.inr (Or.inr he) | exact Or.inr (Or.inr (he.trans (pair_comm _ _)))

omit [Finite V] in theorem triangle_root_boundary (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    (simplex ({x,y,z} : Finset V)).IsBoundaryRidge 2 {x,y} := by
  have hh := (triangle_two_edge_boundary hxz hxy hyz.symm).1
  rw [show ({x,z,y} : Finset V)={x,y,z} by ext v; simp [or_comm]] at hh
  exact hh

omit [Finite V] in
/-- Exact boundary set of the inverse two-disk gluing operation. -/
theorem graft_root_boundary_set (hA : A.IsCombinatorialBall 2)
    (hB : B.IsCombinatorialBall 2)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hAB : A⊓B=simplex {z})
    (hAF : A⊓simplex {x,y,z}=simplex {x,z})
    (hBF : B⊓simplex {x,y,z}=simplex {y,z})
    (hAc : A.IsBoundaryRidge 2 {x,z}) (hBc : B.IsBoundaryRidge 2 {y,z}) :
    boundaryEdges (A⊔B⊔simplex {x,y,z}) =
      (boundaryEdges A \ {{x,z}}) ∪ (boundaryEdges B \ {{y,z}}) ∪ {{x,y}} := by
  let F := simplex ({x,y,z} : Finset V)
  let K := A⊔B⊔F
  have hc : ({x,y,z} : Finset V).card=3 := by simp [hxy,hxz,hyz]
  have hxzA := (isRidge_iff.mp hAc.1).1
  have hyzB := (isRidge_iff.mp hBc.1).1
  have rootF := triangle_root_boundary hxy hxz hyz
  have hxynA : ({x,y} : Finset V) ∉ A := by
    intro hh
    have hm : ({x,y} : Finset V) ∈ A⊓F := mem_inf.mpr ⟨hh,mem_simplex.mpr ⟨by simp,by simp [insert_subset]⟩⟩
    rw [show F=simplex {x,y,z} from rfl,hAF,mem_simplex] at hm
    have he := hm.2 (show y∈({x,y}:Finset V) by simp)
    simp [hxy.symm,hyz] at he
  have hxynB : ({x,y} : Finset V) ∉ B := by
    intro hh
    have hm : ({x,y} : Finset V) ∈ B⊓F := mem_inf.mpr ⟨hh,mem_simplex.mpr ⟨by simp,by simp [insert_subset]⟩⟩
    rw [show F=simplex {x,y,z} from rfl,hBF,mem_simplex] at hm
    have he := hm.2 (show x∈({x,y}:Finset V) by simp)
    simp [hxy,hxz] at he
  have hroot : K.IsBoundaryRidge 2 {x,y} := by
    change (A⊔B⊔F).IsBoundaryRidge 2 {x,y}
    rw [sup_comm (A⊔B) F,boundary_union_of_notMem (card_pair hxy)]
    · exact rootF
    · intro hh
      exact (mem_sup.mp hh).elim hxynA hxynB
  have helper : ∀ P Q : PC V, ∀ u v w : V,
      u≠v → u≠w → v≠w → P.IsCombinatorialBall 2 →
      P.IsBoundaryRidge 2 {u,w} →
      P⊓simplex {u,v,w}=simplex {u,w} →
      ¬ (P⊔Q⊔simplex {u,v,w}).IsBoundaryRidge 2 {u,w} := by
    intro P Q u v w huv huw hvw hP hPc hPF hm
    obtain ⟨T,hT,hsub,hTc⟩ := hP.isPure.exists_coface (isRidge_iff.mp hPc.1).1
    have hf : ({u,v,w} : Finset V) ∈ simplex ({u,v,w} : Finset V) := mem_simplex.mpr ⟨by simp,Subset.rfl⟩
    have hfc : ({u,v,w} : Finset V).card=3 := by simp [huv,huw,hvw]
    have hne : T≠{u,v,w} := by
      intro he
      have hh : T∈P⊓simplex {u,v,w} := mem_inf.mpr ⟨hT,he.symm ▸ hf⟩
      rw [hPF,mem_simplex] at hh
      have hh' := card_le_card hh.2
      rw [hTc,card_pair huw] at hh'
      omega
    obtain ⟨U,hU,huniq⟩ := (boundary_iff_unique_incident (card_pair huw)).mp hm
    have hTI : T∈(P⊔Q⊔simplex {u,v,w}).incidentFacets 2 {u,w} :=
      mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inl (mem_sup.mpr (Or.inl hT))),hsub,hTc⟩
    have hfI : ({u,v,w} : Finset V)∈(P⊔Q⊔simplex {u,v,w}).incidentFacets 2 {u,w} :=
      mem_incidentFacets_iff.mpr ⟨mem_sup.mpr (Or.inr hf),by simp [insert_subset],hfc⟩
    exact hne ((huniq T hTI).trans (huniq _ hfI).symm)
  have hxac : ¬ K.IsBoundaryRidge 2 {x,z} := helper A B x y z hxy hxz hyz hA hAc hAF
  have hybc : ¬ K.IsBoundaryRidge 2 {y,z} := by
    intro h
    apply helper B A y x z hxy.symm hyz hxz hB hBc (by simpa [Finset.insert_comm] using hBF)
    simpa only [sup_comm B A,Finset.insert_comm] using h
  ext r
  change K.IsBoundaryRidge 2 r ↔ _
  rw [Set.mem_union,Set.mem_union,Set.mem_sdiff,Set.mem_sdiff]
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hr
    have hrK := (isRidge_iff.mp hr.1).1
    have hrc := (isRidge_iff.mp hr.1).2
    change r∈A⊔B⊔F at hrK
    rw [PreAbstractSimplicialComplex.mem_sup,PreAbstractSimplicialComplex.mem_sup] at hrK
    rcases hrK with (ha | hb) | hf
    · left; left
      have hn : r≠{x,z} := fun h => hxac (h ▸ hr)
      exact ⟨((split_side_boundary (rfl : A⊔B⊔simplex {x,y,z}=K) hAB hAF hAc r).mpr
        (Or.inr ⟨hr,ha⟩)),hn⟩
    · left; right
      have hn : r≠{y,z} := fun h => hybc (h ▸ hr)
      have hU : B⊔A⊔simplex ({y,x,z} : Finset V)=K := by
        simp [K,F,sup_comm B A,Finset.insert_comm]
      exact ⟨(split_side_boundary hU ((inf_comm _ _).trans hAB)
        (by simpa [Finset.insert_comm] using hBF) hBc r).mpr (Or.inr ⟨hr,hb⟩),hn⟩
    · rcases triangle_pair_classification hrc (mem_simplex.mp hf).2 with he | he | he
      · exact Or.inr he
      · exact False.elim (hxac (he ▸ hr))
      · exact False.elim (hybc (he ▸ hr))
  · rintro ((⟨ha,hna⟩ | ⟨hb,hnb⟩) | rfl)
    · exact ((split_side_boundary (rfl : A⊔B⊔simplex {x,y,z}=K) hAB hAF hAc r).mp ha).resolve_left hna |>.1
    · have hU : B⊔A⊔simplex ({y,x,z} : Finset V)=K := by
        simp [K,F,sup_comm B A,Finset.insert_comm]
      exact ((split_side_boundary hU ((inf_comm _ _).trans hAB)
        (by simpa [Finset.insert_comm] using hBF) hBc r).mp hb).resolve_left hnb |>.1
    · exact hroot

#print axioms graft_root_boundary_set
end RandomThresholds.PlanarEnumeration
