import RandomThresholds.PlanarEnumerationRootPeel
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb TopComb.Pseudomanifold
variable {V : Type} [LinearOrder V] [Finite V] {D : PC V} {a x y z : V}

omit [Finite V] in theorem two_edges_at_vertex {r : Finset V} (hr : r.card=2)
    (hx : x∈r) (hsub : r ⊆ {x,y,z}) : r={x,y} ∨ r={x,z} := by
  have hc : (r.erase x).card = 1 := by rw [card_erase_of_mem hx,hr]
  obtain ⟨u,hu⟩ := card_eq_one.mp hc
  have he : insert x {u} = r := by rw [← hu,insert_erase hx]
  have hum : u ∈ r.erase x := by rw [hu]; simp
  have hum' := mem_erase.mp hum
  have hh := hsub hum'.2
  simp only [mem_insert,mem_singleton] at hh
  rcases hh.resolve_left hum'.1 with rfl | rfl
  · exact Or.inl he.symm
  · exact Or.inr he.symm

omit [Finite V] in
/-- A facet with both edges through x on the boundary is the unique facet
through x. This uses normality of the actual combinatorial disk, not
only incidence counts. -/
theorem ear_unique_facet (hD : D.IsCombinatorialBall 2)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hf : ({x,y,z} : Finset V) ∈ D)
    (h1 : D.IsBoundaryRidge 2 {x,y}) (h2 : D.IsBoundaryRidge 2 {x,z}) :
    ∀ G ∈ D, G.card=3 → x∈G → G={x,y,z} := by
  let f : Finset V := {x,y,z}
  have hf3 : f.card=3 := by simp [f,hxy,hxz,hyz]
  have hxD : ({x} : Finset V) ∈ D := (D.isRelLowerSet_faces hf).2 (by simp) (by simp)
  have hnorm := ball_normal hD
  intro G hG hGc hxG
  let s : Finset V := {x}
  let F' : {A : {q : Finset V // q∈D ∧ q.card=2+1} // s ⊆ A.1} :=
    ⟨⟨f,hf,hf3⟩,by simp [s,f]⟩
  let G' : {A : {q : Finset V // q∈D ∧ q.card=2+1} // s ⊆ A.1} :=
    ⟨⟨G,hG,hGc⟩,singleton_subset_iff.mpr hxG⟩
  have hp := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (hnorm.2 s (Or.inr hxD) F' G')
  have hkey : ∀ U : {A : {q : Finset V // q∈D ∧ q.card=2+1} // s ⊆ A.1},
      Relation.ReflTransGen ((FacetPaths.dualGraph D 2).induce {A | s ⊆ A.1}).Adj F' U →
      U.1.1=f := by
    intro U hU
    induction hU with
    | refl => rfl
    | @tail R T hRT hadj ih =>
      have hc : (R.1.1 ∩ T.1.1).card=2 := hadj
      rw [ih] at hc
      have hxT : x∈T.1.1 := T.2 (by simp [s])
      have hxr : x∈f ∩ T.1.1 := mem_inter.mpr ⟨by simp [f],hxT⟩
      have hsub : f ∩ T.1.1 ⊆ f := inter_subset_left
      rcases two_edges_at_vertex hc hxr hsub with he | he
      · obtain ⟨q,hq,hu⟩ := (boundary_iff_unique_incident (card_pair hxy)).mp h1
        have hfI : f∈D.incidentFacets 2 {x,y} :=
          mem_incidentFacets_iff.mpr ⟨hf,by rw [← he]; exact inter_subset_left,hf3⟩
        have hTI : T.1.1 ∈ D.incidentFacets 2 {x,y} :=
          mem_incidentFacets_iff.mpr ⟨T.1.2.1,by rw [← he]; exact inter_subset_right,T.1.2.2⟩
        exact (hu _ hTI).trans (hu _ hfI).symm
      · obtain ⟨q,hq,hu⟩ := (boundary_iff_unique_incident (card_pair hxz)).mp h2
        have hfI : f∈D.incidentFacets 2 {x,z} :=
          mem_incidentFacets_iff.mpr ⟨hf,by rw [← he]; exact inter_subset_left,hf3⟩
        have hTI : T.1.1 ∈ D.incidentFacets 2 {x,z} :=
          mem_incidentFacets_iff.mpr ⟨T.1.2.1,by rw [← he]; exact inter_subset_right,T.1.2.2⟩
        exact (hu _ hTI).trans (hu _ hfI).symm
  exact hkey G' hp

omit [Finite V] in
/-- A disk ear removes precisely its tip vertex. -/
theorem ear_tip_removed (hD : D.IsCombinatorialBall 2)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hf : ({x,y,z} : Finset V) ∈ D)
    (h1 : D.IsBoundaryRidge 2 {x,y}) (h2 : D.IsBoundaryRidge 2 {x,z}) :
    ({x} : Finset V) ∉ sdiffFacets D (simplex {x,y,z}) 2 := by
  intro hm
  obtain ⟨_,G,hG,hc,hn,hsub⟩ := mem_sdiffFacets_iff.mp hm
  have he := ear_unique_facet hD hxy hxz hyz hf h1 h2 G hG hc (hsub (by simp))
  exact hn (he.symm ▸ mem_simplex.mpr ⟨by simp, Subset.rfl⟩)

#print axioms ear_unique_facet
#print axioms ear_tip_removed
end RandomThresholds.PlanarEnumeration
