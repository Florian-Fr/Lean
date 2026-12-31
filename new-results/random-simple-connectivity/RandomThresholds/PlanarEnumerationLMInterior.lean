import RandomThresholds.PlanarEnumerationLMTwoPoleWitness
import RandomThresholds.PlanarEnumerationGraftCounts
namespace RandomThresholds.PlanarEnumeration
open Finset SimpleGraph PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.ActualSphereGraph
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]

omit [Fintype V] [LinearOrder V] in
/-- A noncap triangle of the actual triangular disk contains an interior
vertex (the three boundary vertices determine the cap uniquely). -/
theorem noncap_has_interior {root f : Finset V} (hr : root.card=3)
    (hf : f.card=3) (hn : f≠root) : ∃ v∈f, v∉root := by
  apply not_subset.mp
  intro hsub
  exact hn (eq_of_subset_of_card_le hsub (by omega))

omit [Fintype V] in
/-- Two distinct noncap triangles sharing an edge share an interior
vertex. If their edge were in the root triangle, it would have three
incident sphere facets, contradicting the actual sphere ridge degree. -/
theorem noncap_adjacent_interior (K : PC V) (hS : K.IsCombinatorialSphere 2)
    {root f g : Finset V} (hr : root∈K) (hrc : root.card=3)
    (hf : f∈K) (hfc : f.card=3) (hfn : f≠root)
    (hg : g∈K) (hgc : g.card=3) (hgn : g≠root)
    (hadj : RidgeAdjacent 2 f g) : ∃ v∈f∩g, v∉root := by
  have hh := ridgeAdjacent_iff_card_inter.mp hadj
  let e := f∩g
  have hpair := incident_pair_of_two hS hh.2
    (mem_incidentFacets_iff.mpr ⟨hf,inter_subset_left,hfc⟩)
    (mem_incidentFacets_iff.mpr ⟨hg,inter_subset_right,hgc⟩) hh.1
  apply not_subset.mp
  intro hs
  have hm : root∈K.incidentFacets 2 e := mem_incidentFacets_iff.mpr ⟨hr,hs,hrc⟩
  rw [hpair] at hm
  have h := Set.mem_insert_iff.mp hm
  rcases h with h|h
  · exact hfn h.symm
  · exact hgn (Set.mem_singleton_iff.mp h).symm

omit [Fintype V] in
/-- Actual interior vertex graph of an ordinary triangular disk is
connected, using the disk's genuine connected facet dual. -/
theorem triangular_disk_interior_reachable (K : PC V) (hS : K.IsCombinatorialSphere 2)
    (hfull : ∀ v : V, ({v}:Finset V)∈K)
    (root : Finset V) (hr : root∈K) (hrc : root.card=3) :
    let P : Set V := {v | v∉root}
    ∀ u v : ↥P, ((sphereGraph K).induce P).Reachable u v := by
  classical
  let P : Set V := {v | v∉root}
  let D := sdiffFacets K (simplex root) 2
  have hD : D.IsCombinatorialBall 2 := hS.isCombinatorialBall_eraseFacets (by decide)
    (isCombinatorialBall_simplex hrc) (simplex_le_of_triangle hr)
  let H := (sphereGraph K).induce P
  let FType := {f : Finset V // f∈D ∧ f.card=3}
  have hfin : ∀ f : FType, ∃ v∈f.val, v∉root := by
    intro f
    exact noncap_has_interior hrc f.property.2 ((erase_triangle_facet_iff hrc f.property.2).mp f.property.1).2
  choose pick hpick hpick' using hfin
  let pv (f : FType) : ↥P := ⟨pick f,hpick' f⟩
  have reachFace (f : FType) (v u : ↥P) (hv : v.val∈f.val) (hu : u.val∈f.val) :
      H.Reachable v u := by
    by_cases he : v=u
    · subst u; exact .refl _
    · have hn : v.val≠u.val := fun h => he (Subtype.ext h)
      have hf := (erase_triangle_facet_iff hrc f.property.2).mp f.property.1
      have hedge : ({v.val,u.val}:Finset V)∈K :=
        (K.isRelLowerSet_faces hf.1).2 (insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hu⟩) (by simp)
      exact SimpleGraph.Adj.reachable (G:=H) (oneSkeleton_adj.mpr ⟨hn,hedge⟩)
  have reachAdj (f g : FType) (h : RidgeAdjacent 2 f.val g.val) :
      H.Reachable (pv f) (pv g) := by
    have hf := (erase_triangle_facet_iff hrc f.property.2).mp f.property.1
    have hg := (erase_triangle_facet_iff hrc g.property.2).mp g.property.1
    obtain ⟨v,hvm,hvn⟩ := noncap_adjacent_interior K hS hr hrc hf.1 f.property.2 hf.2
      hg.1 g.property.2 hg.2 h
    let t : ↥P := ⟨v,hvn⟩
    exact (reachFace f (pv f) t (hpick f) (mem_inter.mp hvm).1).trans
      (reachFace g t (pv g) (mem_inter.mp hvm).2 (hpick g))
  change ∀ u v : ↥P, H.Reachable u v
  intro u v
  have huv : ({u.val}:Finset V)∈D := by
    change u.val∈D.vertices
    rw [show D.vertices=K.vertices from vertices_erase_triangle hrc hS hr]
    exact hfull u.val
  have hvv : ({v.val}:Finset V)∈D := by
    change v.val∈D.vertices
    rw [show D.vertices=K.vertices from vertices_erase_triangle hrc hS hr]
    exact hfull v.val
  obtain ⟨f,hf,huf,hfc⟩ := hD.isPure.exists_coface huv
  obtain ⟨g,hg,hvg,hgc⟩ := hD.isPure.exists_coface hvv
  let F : FType := ⟨f,hf,hfc⟩
  let G : FType := ⟨g,hg,hgc⟩
  have hp := ball_dual_path hD F G
  have hreach' : ∀ G' : FType, Relation.ReflTransGen
      (fun x y : FType => RidgeAdjacent 2 x.val y.val) F G' → H.Reachable (pv F) (pv G') := by
    intro G' hp'
    induction hp' with
    | refl => exact .refl _
    | @tail a b hp hadj ih => exact ih.trans (reachAdj a b hadj)
  exact (reachFace F u (pv F) (singleton_subset_iff.mp huf) (hpick F)).trans
    ((hreach' G hp).trans (reachFace G (pv G) v (hpick G) (singleton_subset_iff.mp hvg)))

omit [Fintype V] in
/-- Each boundary vertex of a genuine triangular disk with interior is
adjacent to an actual interior vertex. -/
theorem triangular_disk_boundary_interior_neighbor (K : PC V) (hS : K.IsCombinatorialSphere 2)
    (root : Finset V) (hr : root∈K) (hrc : root.card=3)
    {v : V} (hv : v∈root) :
    ∃ u, u∉root ∧ (sphereGraph K).Adj v u := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(root.erase v).card by rw [card_erase_of_mem hv,hrc]; decide)
  have hwv := (mem_erase.mp hw).1
  have hwroot := (mem_erase.mp hw).2
  let e : Finset V := {v,w}
  have hec : e.card=2 := card_pair hwv.symm
  have her : e⊆root := insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hwroot⟩
  have he : e∈K := (K.isRelLowerSet_faces hr).2 her (by simp [e])
  obtain ⟨f,g,hne,hpair⟩ := all_sphere_edges hS he hec
  have hm : root∈K.incidentFacets 2 e := mem_incidentFacets_iff.mpr ⟨hr,her,hrc⟩
  rw [hpair] at hm
  have hother : ∃ t∈K.incidentFacets 2 e,t≠root := by
    rw [hpair]
    rcases Set.mem_insert_iff.mp hm with hh|hh
    · exact ⟨g,by simp,fun he => hne (hh.symm.trans he.symm)⟩
    · have hh' := Set.mem_singleton_iff.mp hh
      exact ⟨f,by simp,fun he => hne (he.trans hh')⟩
  obtain ⟨t,ht,htn⟩ := hother
  obtain ⟨htK,hes,htc⟩ := mem_incidentFacets_iff.mp ht
  obtain ⟨u,hu,hun⟩ := noncap_has_interior hrc htc htn
  have hvt : v∈t := hes (by simp [e])
  have huv : v≠u := fun h => hun (h ▸ hv)
  exact ⟨u,hun,oneSkeleton_adj.mpr ⟨huv,
    (K.isRelLowerSet_faces htK).2 (insert_subset_iff.mpr ⟨hvt,singleton_subset_iff.mpr hu⟩) (by simp)⟩⟩

#print axioms triangular_disk_interior_reachable
#print axioms triangular_disk_boundary_interior_neighbor
end
end RandomThresholds.PlanarEnumeration
