import RandomThresholds.PlanarEnumerationRootGraft
import RandomThresholds.PlanarEnumerationArcOrder
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb TopComb.Pseudomanifold
variable {V : Type} [LinearOrder V] [Finite V] {A B C D F : PC V}

omit [Finite V] in
/-- A connected dual of a pure ball carried by two complexes with no
shared edge must lie in one side, once one of its facets is known there. -/
theorem ball_carried_one_side (hA : A.IsCombinatorialBall 2)
    (hsub : ∀ f∈A, f.card=3 → f∈C ∨ f∈D)
    (hI : ∀ r∈C⊓D, r.card≤1)
    {f : Finset V} (hf : f∈A) (hc : f.card=3) (hfc : f∈C) : A ≤ C := by
  intro s hs
  obtain ⟨g,hg,hsg,hgc⟩ := hA.isPure.exists_coface hs
  let F' : {t : Finset V // t∈A ∧ t.card=3} := ⟨f,hf,hc⟩
  let G' : {t : Finset V // t∈A ∧ t.card=3} := ⟨g,hg,hgc⟩
  have hp := ball_dual_path hA F' G'
  have hkey : ∀ U : {t : Finset V // t∈A ∧ t.card=3},
      Relation.ReflTransGen (fun x y : {t : Finset V // t∈A ∧ t.card=3} => RidgeAdjacent 2 x.1 y.1) F' U →
      U.1∈C := by
    intro U hU
    induction hU with
    | refl => exact hfc
    | @tail R T hRT hadj ih =>
      rcases hsub T.1 T.2.1 T.2.2 with hTC | hTD
      · exact hTC
      · have hcard := (ridgeAdjacent_iff_card_inter.mp hadj).2
        have hne : (R.1∩T.1).Nonempty := card_pos.mp (by omega)
        have hrC := (C.isRelLowerSet_faces ih).2 inter_subset_left hne
        have hrD := (D.isRelLowerSet_faces hTD).2 inter_subset_right hne
        have hh := hI _ (mem_inf.mpr ⟨hrC,hrD⟩)
        omega
  exact (C.isRelLowerSet_faces (hkey G' hp)).2 hsg (A.isRelLowerSet_faces hs).1

omit [Finite V] in
/-- Given the actual two-disk root-triangle data, each side is uniquely
determined by the triangulated disk and the two incident chords. -/
theorem root_split_unique {K A' B' : PC V} {x y z : V}
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hA : A.IsCombinatorialBall 2) (hB : B.IsCombinatorialBall 2)
    (hA' : A'.IsCombinatorialBall 2) (hB' : B'.IsCombinatorialBall 2)
    (hu : A ⊔ B ⊔ simplex {x,y,z}=K)
    (hu' : A' ⊔ B' ⊔ simplex {x,y,z}=K)
    (hi : A⊓B=simplex {z}) (hi' : A'⊓B'=simplex {z})
    (ha : A⊓simplex {x,y,z}=simplex {x,z})
    (hb : B⊓simplex {x,y,z}=simplex {y,z})
    (ha' : A'⊓simplex {x,y,z}=simplex {x,z})
    (hb' : B'⊓simplex {x,y,z}=simplex {y,z}) :
    A=A' ∧ B=B' := by
  have helper : ∀ P Q R S : PC V, ∀ u v w : V,
      u≠v → u≠w → v≠w →
      P.IsCombinatorialBall 2 →
      P⊔Q⊔simplex {u,v,w}=K →
      R⊔S⊔simplex {u,v,w}=K →
      R⊓S=simplex {w} →
      P⊓simplex {u,v,w}=simplex {u,w} →
      S⊓simplex {u,v,w}=simplex {v,w} →
      P≤R := by
    intro P Q R S u v w huv huw hvw hP hPQ hRS hI hPF hSF
    have hcover : ∀ f∈P, f.card=3 → f∈R ∨ f∈S := by
      intro f hf hc
      have hm : f∈K := hPQ ▸ mem_sup.mpr (Or.inl (mem_sup.mpr (Or.inl hf)))
      rw [← hRS,PreAbstractSimplicialComplex.mem_sup,PreAbstractSimplicialComplex.mem_sup] at hm
      rcases hm with hm | hm
      · exact hm
      · have hi : f∈P⊓simplex {u,v,w} := mem_inf.mpr ⟨hf,hm⟩
        rw [hPF,mem_simplex] at hi
        have h := card_le_card hi.2
        rw [hc,card_pair huw] at h; omega
    have hI' : ∀ r∈R⊓S, r.card≤1 := by
      intro r hr
      rw [hI,mem_simplex] at hr
      simpa using card_le_card hr.2
    have hm : ({u,w} : Finset V) ∈ P := (mem_inf.mp
      (hPF.symm ▸ mem_simplex.mpr ⟨by simp,Subset.rfl⟩)).1
    obtain ⟨f,hf,hsub,hc⟩ := hP.isPure.exists_coface hm
    have hfR : f∈R := by
      rcases hcover f hf hc with hh | hh
      · exact hh
      · apply False.elim
        have hus : ({u,w} : Finset V) ∈ S := (S.isRelLowerSet_faces hh).2 hsub (by simp)
        have hh' : ({u,w} : Finset V) ∈ S⊓simplex {u,v,w} :=
          mem_inf.mpr ⟨hus,mem_simplex.mpr ⟨by simp,by simp [insert_subset]⟩⟩
        rw [hSF,mem_simplex] at hh'
        have hh'' := hh'.2 (show u∈({u,w}:Finset V) by simp)
        simp [huv,huw] at hh''
    exact ball_carried_one_side hP hcover hI' hf hc hfR
  have hAA' := helper A B A' B' x y z hxy hxz hyz hA hu hu' hi' ha hb'
  have hA'A := helper A' B' A B x y z hxy hxz hyz hA' hu' hu hi ha' hb
  have hBB' := helper B A B' A' y x z hxy.symm hyz hxz hB
    (by simpa [sup_comm B A,Finset.insert_comm] using hu)
    (by simpa [sup_comm B' A',Finset.insert_comm] using hu')
    ((inf_comm _ _).trans hi') (by simpa [Finset.insert_comm] using hb)
    (by simpa [Finset.insert_comm] using ha')
  have hB'B := helper B' A' B A y x z hxy.symm hyz hxz hB'
    (by simpa [sup_comm B' A',Finset.insert_comm] using hu')
    (by simpa [sup_comm B A,Finset.insert_comm] using hu)
    ((inf_comm _ _).trans hi) (by simpa [Finset.insert_comm] using hb')
    (by simpa [Finset.insert_comm] using ha)
  exact ⟨le_antisymm hAA' hA'A,le_antisymm hBB' hB'B⟩

#print axioms root_split_unique
end RandomThresholds.PlanarEnumeration
