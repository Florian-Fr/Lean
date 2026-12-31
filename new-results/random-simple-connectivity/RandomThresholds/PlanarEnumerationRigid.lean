import RandomThresholds.PlanarEnumerationLaminar

/-! Rigidity of rooted triangulations and recovery of a pure irreducible
2-complex from its graph. These eliminate automorphism and face ambiguity
in the labelled witness enumeration. -/

namespace RandomThresholds.PlanarEnumeration

open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb TopComb.Pseudomanifold

variable {V : Type} [LinearOrder V] [Finite V] {K L : PC V}

omit [Finite V] [LinearOrder V] in theorem map_eq_of_pointwise_fixed (e : V ≃ V) {s : Finset V}
    (h : ∀ v ∈ s, e v = v) : s.map e.toEmbedding = s := by
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hv
    change e u = v at he
    rw [h u hu] at he
    exact he ▸ hu
  · intro hv
    exact Finset.mem_map.mpr ⟨v,hv,h v hv⟩

omit [Finite V] in
/-- On an invariant triangle, fixing two vertices forces the third fixed. -/
theorem triangle_fixed_of_ridge_fixed (e : V ≃ V)
    {r F : Finset V} (hr : r.card=2) (hF : F.card=3)
    (hsub : r ⊆ F) (he : F.map e.toEmbedding = F)
    (hfix : ∀ v∈r, e v=v) : ∀ v∈F, e v=v := by
  intro v hv
  by_cases hvr : v ∈ r
  · exact hfix v hvr
  · have hev : e v ∈ F := he ▸ Finset.mem_map.mpr ⟨v,hv,rfl⟩
    have hevr : e v ∉ r := fun hm => hvr (show v ∈ r from
      ((e.injective (hfix (e v) hm)).symm) ▸ hm)
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (show (F \ r).card = 1 by
      rw [card_sdiff_of_subset hsub,hF,hr])
    have hvm : v ∈ F \ r := mem_sdiff.mpr ⟨hv,hvr⟩
    have hevm : e v ∈ F \ r := mem_sdiff.mpr ⟨hev,hevr⟩
    rw [hu,mem_singleton] at hvm hevm
    exact hevm.trans hvm.symm

/-- In a weak pseudomanifold a ridge with two given distinct incidences has
exactly those incident facets. -/
theorem weak_incident_pair {r F G : Finset V} (hK : K.IsWeakPseudomanifold 2)
    (hc : r.card = 2) (hF : F ∈ K.incidentFacets 2 r)
    (hG : G ∈ K.incidentFacets 2 r) (hne : F≠G) :
    K.incidentFacets 2 r = {F,G} := by
  classical
  have hFm := mem_incidentFacets_iff.mp hF
  have hr : r ∈ K := (K.isRelLowerSet_faces hFm.1).2 hFm.2.1 (card_pos.mp (by omega))
  have hcount := hK.2 (isRidge_iff.mpr ⟨hr,hc⟩)
  let d := (Set.toFinite (K.incidentFacets 2 r)).toFinset
  have hd : d.card ≤ 2 := by
    have he' : (d.card : ENat) ≤ 2 := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card (Set.toFinite (K.incidentFacets 2 r))]
      exact hcount
    exact ENat.natCast_le_natCast.mp he'
  have hsub : ({F,G} : Finset (Finset V)) ⊆ d := by
    intro q hq
    rw [Set.Finite.mem_toFinset]
    rcases mem_insert.mp hq with rfl | hh
    · exact hF
    · obtain rfl := mem_singleton.mp hh
      exact hG
  have heq := eq_of_subset_of_card_le hsub (by rwa [Finset.card_pair hne])
  ext q
  rw [← Set.Finite.mem_toFinset (Set.toFinite (K.incidentFacets 2 r))]
  change q ∈ d ↔ _
  rw [← heq]
  simp

theorem adjacent_fix_propagates (hK : K.IsWeakPseudomanifold 2) (e : V ≃ V)
    (hmap : ∀ F ∈ K, F.map e.toEmbedding ∈ K)
    {F G : Finset V} (hF : F ∈ K ∧ F.card=3) (hG : G ∈ K ∧ G.card=3)
    (hAdj : RidgeAdjacent 2 F G) (hfix : ∀ v∈F, e v=v) : ∀ v∈G, e v=v := by
  let r := F∩G
  obtain ⟨hne,hc⟩ := ridgeAdjacent_iff_card_inter.mp hAdj
  have hFr : F ∈ K.incidentFacets 2 r := mem_incidentFacets_iff.mpr
    ⟨hF.1,inter_subset_left,hF.2⟩
  have hGr : G ∈ K.incidentFacets 2 r := mem_incidentFacets_iff.mpr
    ⟨hG.1,inter_subset_right,hG.2⟩
  have hrfix : ∀ v∈r, e v=v := fun v hv => hfix v (inter_subset_left hv)
  have hGr' : G.map e.toEmbedding ∈ K.incidentFacets 2 r := by
    refine mem_incidentFacets_iff.mpr ⟨hmap G hG.1,?_,by simpa using hG.2⟩
    intro v hv
    exact Finset.mem_map.mpr ⟨v,inter_subset_right hv,hrfix v hv⟩
  have hpair := weak_incident_pair hK hc hFr hGr hne
  rw [hpair] at hGr'
  have he : G.map e.toEmbedding = F ∨ G.map e.toEmbedding = G := by simpa using hGr'
  have hGG : G.map e.toEmbedding = G := by
    rcases he with h | h
    · have hFfix := map_eq_of_pointwise_fixed e hfix
      exact False.elim (hne (Finset.map_injective e.toEmbedding (h.trans hFfix.symm)).symm)
    · exact h
  exact triangle_fixed_of_ridge_fixed e hc hG.2 inter_subset_right hGG hrfix

/-- Any simplicial automorphism of a pure weak 2-pseudomanifold, whose dual
is connected, fixing one triangular facet pointwise fixes all actual
vertices. -/
theorem fixed_on_vertices_from_root_facet
    (hK : K.IsWeakPseudomanifold 2)
    (hconn : ∀ F G : {s : Finset V // s∈K ∧ s.card=3},
      Relation.ReflTransGen (fun x y => RidgeAdjacent 2 x.1 y.1) F G)
    (e : V ≃ V) (hmap : ∀ F∈K, F.map e.toEmbedding ∈ K)
    {F : Finset V} (hF : F∈K ∧ F.card=3) (hfix : ∀ v∈F, e v=v) :
    ∀ v ∈ K.vertices, e v=v := by
  intro v hv
  obtain ⟨G,hG,hsub,hc⟩ := hK.isPure.exists_coface hv
  let A : {s : Finset V // s∈K ∧ s.card=3} := ⟨F,hF⟩
  let B : {s : Finset V // s∈K ∧ s.card=3} := ⟨G,hG,hc⟩
  have hpath := hconn A B
  have hkey : ∀ C : {s : Finset V // s∈K ∧ s.card=3},
      Relation.ReflTransGen (fun x y => RidgeAdjacent 2 x.1 y.1) A C →
      ∀ w∈C.1, e w=w := by
    intro C hp
    induction hp with
    | refl => exact hfix
    | @tail x y hp hadj ih => exact adjacent_fix_propagates hK e hmap x.2 y.2 hadj ih
  exact hkey B hpath v (singleton_subset_iff.mp hsub)

/-- A boundary edge fixed pointwise forces its unique triangle fixed. For an
actual combinatorial 2-ball this propagates through the connected dual. -/
theorem disk_aut_rigid_boundary_edge (hK : K.IsCombinatorialBall 2)
    (e : V ≃ V) (hmap : ∀ F∈K, F.map e.toEmbedding ∈ K)
    {r : Finset V} (hr : K.IsBoundaryRidge 2 r) (hfix : ∀ v∈r, e v=v) :
    ∀ v∈K.vertices, e v=v := by
  obtain ⟨hrr,F,hF,hu⟩ := isBoundaryRidge_iff_existsUnique.mp hr
  have hc := (isRidge_iff.mp hrr).2
  obtain ⟨hm,hsub,hcF⟩ := mem_incidentFacets_iff.mp hF
  have hF' : F.map e.toEmbedding ∈ K.incidentFacets 2 r := mem_incidentFacets_iff.mpr
    ⟨hmap F hm,fun v hv => Finset.mem_map.mpr ⟨v,hsub hv,hfix v hv⟩,by simpa using hcF⟩
  have he := hu _ hF'
  have hfixF := triangle_fixed_of_ridge_fixed e hc hcF hsub he hfix
  exact fixed_on_vertices_from_root_facet
    (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold.isWeakPseudomanifold
      (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold hK))
    (ball_dual_path hK) e hmap ⟨hm,hcF⟩ hfixF

theorem sphere_aut_rigid_root_triangle (hK : K.IsCombinatorialSphere 2)
    (e : V ≃ V) (hmap : ∀ F∈K, F.map e.toEmbedding ∈ K)
    {r : Finset V} (hr : r∈K ∧ r.card=3) (hfix : ∀ v∈r, e v=v) :
    ∀ v∈K.vertices, e v=v :=
  fixed_on_vertices_from_root_facet hK.isPseudomanifold.isWeakPseudomanifold
    (isPseudomanifold_iff.mp hK.isPseudomanifold).2 e hmap hr hfix

omit [Finite V] in
/-- In a pure two-dimensional complex with no missing triangle, graph edges
determine all triangles and thus all faces. -/
theorem irreducible_faces_from_edges
    (hK : K.IsPure 2) (hL : L.IsPure 2)
    (hKno : ∀ f, ¬ MissingTriangle K f) (hLno : ∀ f, ¬ MissingTriangle L f)
    (hedge : ∀ r : Finset V, r.card=2 → (r∈K ↔ r∈L)) : K = L := by
  have helper : ∀ A B : PC V, (∀ f, ¬ MissingTriangle B f) →
      (∀ r : Finset V, r.card=2 → r∈A → r∈B) →
      ∀ F∈A, F.card=3 → F∈B := by
    intro A B hB he F hF hc
    by_contra hn
    apply hB F
    refine ⟨hc,?_,hn⟩
    intro s hs
    obtain ⟨hne,hsub⟩ := PreAbstractSimplicialComplex.mem_simplexBoundary.mp hs
    have hsc : s.card ≤ 2 := by have := Finset.card_lt_card hsub; omega
    by_cases h2 : s.card=2
    · exact he s h2 ((A.isRelLowerSet_faces hF).2 hsub.subset hne)
    · have h1 : s.card=1 := by have := hne.card_pos; omega
      obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      have hv : v∈F := hsub.subset (mem_singleton_self v)
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (F.erase v).card by rw [card_erase_of_mem hv,hc]; omega)
      obtain ⟨hwv,hwF⟩ := mem_erase.mp hw
      have hpairA : ({v,w} : Finset V) ∈ A := (A.isRelLowerSet_faces hF).2
        (insert_subset hv (singleton_subset_iff.mpr hwF)) (by simp)
      have hpairB := he _ (card_pair hwv.symm) hpairA
      exact (B.isRelLowerSet_faces hpairB).2 (by simp) (by simp)
  apply hK.eq_of_facets_iff hL
  intro f hc
  exact ⟨fun hf => helper K L hLno (fun r hr => (hedge r hr).mp) f hf hc,
    fun hf => helper L K hKno (fun r hr => (hedge r hr).mpr) f hf hc⟩

#print axioms disk_aut_rigid_boundary_edge
#print axioms sphere_aut_rigid_root_triangle
#print axioms irreducible_faces_from_edges

end RandomThresholds.PlanarEnumeration

