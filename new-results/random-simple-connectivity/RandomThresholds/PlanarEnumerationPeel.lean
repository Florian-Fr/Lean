import RandomThresholds.PlanarEnumerationQuadGraft
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] {D : PC V} {a : V}

def diskCap (D : PC V) (a : V) : PC V :=
  disjJoin (point a) (D.pseudomanifoldBoundary 2)

theorem diskCap_ball (hD : D.IsCombinatorialBall 2)
    (ha : ({a} : Finset V) ∉ D) : (diskCap D a).IsCombinatorialBall 2 := by
  have hb : (D.pseudomanifoldBoundary 2).IsCombinatorialSphere 1 :=
    PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hD (by decide)
  exact hb.disjJoin_point (fun h => ha (pseudomanifoldBoundary_le D 2 h))

theorem diskCap_boundary (hD : D.IsCombinatorialBall 2)
    (ha : ({a} : Finset V) ∉ D) :
    (diskCap D a).pseudomanifoldBoundary 2 = D.pseudomanifoldBoundary 2 := by
  have hb : (D.pseudomanifoldBoundary 2).IsCombinatorialSphere 1 :=
    PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hD (by decide)
  exact hb.pseudomanifoldBoundary_disjJoin_point (fun h => ha (pseudomanifoldBoundary_le D 2 h))

theorem diskCap_inf (ha : ({a} : Finset V) ∉ D) :
    D ⊓ diskCap D a = D.pseudomanifoldBoundary 2 := by
  apply SetLike.ext
  intro f
  rw [mem_inf]
  constructor
  · rintro ⟨hD,hC⟩
    rcases mem_disjJoin_iff.mp hC with hm | hm | ⟨s,hs,t,ht,he⟩
    · exact False.elim (ha ((mem_point.mp hm) ▸ hD))
    · exact hm
    · have has : a ∈ s := by rw [mem_point.mp hs]; simp
      have haf : a ∈ f := he ▸ mem_union_left _ has
      exact False.elim (ha ((D.isRelLowerSet_faces hD).2 (singleton_subset_iff.mpr haf) (by simp)))
  · intro h
    exact ⟨pseudomanifoldBoundary_le D 2 h,mem_disjJoin_iff.mpr (Or.inr (Or.inl h))⟩

theorem diskCap_sphere (hD : D.IsCombinatorialBall 2)
    (ha : ({a} : Finset V) ∉ D) :
    (D ⊔ diskCap D a).IsCombinatorialSphere 2 :=
  IsCombinatorialSphere.of_sup_isCombinatorialBall (by decide) hD
    (diskCap_ball hD ha) (diskCap_inf ha) ((diskCap_inf ha).trans (diskCap_boundary hD ha).symm)

/-- Peeling a triangular facet that meets the old boundary in a
combinatorial interval leaves an actual ball. This is the key
topological operation in the root-edge Tutte recurrence. -/
theorem peel_ball (hD : D.IsCombinatorialBall 2)
    (ha : ({a} : Finset V) ∉ D) {f : Finset V}
    (hf : f ∈ D) (hfc : f.card=3)
    (hI : (simplex f ⊓ D.pseudomanifoldBoundary 2).IsCombinatorialBall 1) :
    (sdiffFacets D (simplex f) 2).IsCombinatorialBall 2 := by
  let C := diskCap D a
  let F := simplex f
  have hF : F ≤ D := simplex_le_of_triangle hf
  have hi : F ⊓ C = F ⊓ D.pseudomanifoldBoundary 2 := by
    calc
      F ⊓ C = F ⊓ (D ⊓ C) := by rw [← inf_assoc,inf_eq_left.mpr hF]
      _ = _ := by rw [diskCap_inf ha]
  have hleft : F ⊓ C ≤ F.pseudomanifoldBoundary 2 := by
    intro s hs
    have ⟨hsF,hsC⟩ := mem_inf.mp hs
    have hsD := hF hsF
    have hsB : s ∈ D.pseudomanifoldBoundary 2 := diskCap_inf ha ▸ mem_inf.mpr ⟨hsD,hsC⟩
    obtain ⟨hne,hsub⟩ := mem_simplex.mp hsF
    rw [pseudomanifoldBoundary_simplex (by decide) hfc]
    refine mem_simplexBoundary.mpr ⟨hne,Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩⟩
    intro he
    have hh := (D.pseudomanifoldBoundary 2).IsPure
    obtain ⟨_,r,hr,hsubr⟩ := mem_pseudomanifoldBoundary_iff.mp (show f ∈ D.pseudomanifoldBoundary 2 from he ▸ hsB)
    have hc := card_le_card hsubr
    rw [hfc,(isRidge_iff.mp hr.1).2] at hc
    omega
  have hright : F ⊓ C ≤ C.pseudomanifoldBoundary 2 := by
    rw [diskCap_boundary hD ha,hi]
    exact inf_le_right
  have hFC : (F ⊔ C).IsCombinatorialBall 2 :=
    (isCombinatorialBall_simplex hfc).sup_of_inf_isCombinatorialBall
      (diskCap_ball hD ha) (hi.symm ▸ hI) hleft hright
  have hS := diskCap_sphere hD ha
  have hsub : F ⊔ C ≤ D ⊔ C := sup_le_sup_right hF _
  have hE := hS.isCombinatorialBall_eraseFacets (by decide) hFC hsub
  have hEq : sdiffFacets (D ⊔ C) (F ⊔ C) 2 = sdiffFacets D F 2 := by
    apply SetLike.ext
    intro s
    rw [mem_sdiffFacets_iff,mem_sdiffFacets_iff]
    constructor
    · rintro ⟨hne,T,hT,hTc,hn,hsub⟩
      rw [mem_sup] at hT
      have hTD := hT.resolve_right (fun h => hn (mem_sup.mpr (Or.inr h)))
      exact ⟨hne,T,hTD,hTc,fun h => hn (mem_sup.mpr (Or.inl h)),hsub⟩
    · rintro ⟨hne,T,hT,hTc,hn,hsub⟩
      refine ⟨hne,T,mem_sup.mpr (Or.inl hT),hTc,?_,hsub⟩
      intro hm
      rcases mem_sup.mp hm with hm | hm
      · exact hn hm
      · have hTb : T ∈ D.pseudomanifoldBoundary 2 := diskCap_inf ha ▸ mem_inf.mpr ⟨hT,hm⟩
        obtain ⟨_,r,hr,hsr⟩ := mem_pseudomanifoldBoundary_iff.mp hTb
        have hcr := card_le_card hsr
        rw [hTc,(isRidge_iff.mp hr.1).2] at hcr
        omega
  rwa [hEq] at hE

#print axioms diskCap_sphere
#print axioms peel_ball
end RandomThresholds.PlanarEnumeration
