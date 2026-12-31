import RandomThresholds.SpherePlanarity
import RandomThresholds.PlanarEnumerationTriangleCap
import TopComb.GNumbers.InducedEdges

namespace RandomThresholds.PlanarEnumeration
open Finset TopComb SimpleGraph PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.SpherePlanarity RandomThresholds.ActualSphereGraph
open TopComb.GNumbers
open scoped BigOperators Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]

/-- The number of edges supported on a proper or full vertex subset of
a genuine combinatorial sphere has the planar Euler upper bound. -/
theorem sphere_induced_edges_bound (K : PC V) (hS : K.IsCombinatorialSphere 2)
    (hfull : ∀ v : V, ({v}:Finset V)∈K)
    (root : Finset V) (hr : root∈K) (hc : root.card=3)
    (W : Finset V) (hW : 3≤W.card) :
    (edgesIn K W).card+6≤3*W.card := by
  have hp := sphereGraph_planar K hfull hS root hr hc
  have hcard : Nat.card (↑W : Set V)=W.card := by
    rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]
  have hbound := hp.ncard_edgeSet_minor_add_six_le
    (isMinorOf_induce (G:=sphereGraph K) (↑W : Set V)) (by omega)
  let L := inducedOn K W
  let e : (↑W : Set V) ≃ Rigidity.vertices L :=
    ⟨fun v => ⟨v.val,(mem_inducedOn (K:=K) (W:=W)).mpr ⟨hfull v.val,singleton_subset_iff.mpr v.property⟩⟩,
      fun v => ⟨v.val,singleton_subset_iff.mp v.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  let iso : (sphereGraph K).induce (↑W : Set V) ≃g vertexGraph L := {
    toEquiv := e,
    map_rel_iff' := by
      intro u v
      rw [vertexGraph_adj]
      change (u.val≠v.val ∧ ({u.val,v.val}:Finset V)∈L) ↔ (sphereGraph K).Adj u.val v.val
      rw [oneSkeleton_adj,mem_inducedOn]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,insert_subset_iff.mpr
        ⟨u.property,singleton_subset_iff.mpr v.property⟩⟩⟩ }
  have hE := iso_edge_ncard iso
  let : Fintype (vertexGraph L).edgeSet := Fintype.ofFinite _
  have hh := card_edgeSet_vertexGraph (L:=L)
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,faceCount_one_inducedOn] at hh
  rw [hE,hh,hcard] at hbound
  exact hbound

/-- For a nonempty proper selection of sphere facets, some edge has
exactly one selected incident facet: otherwise selected status would
propagate through the connected actual facet dual. -/
theorem selected_facet_boundary_edge (K : PC V) (hK : K.IsCombinatorialSphere 2)
    (A : Finset (Finset V))
    (hA : ∀ f∈A, f∈K ∧ f.card=3)
    (hn : A.Nonempty) (hproper : ∃ f∈K, f.card=3 ∧ f∉A) :
    ∃ e∈K, e.card=2 ∧
      (A.filter (fun f => e⊆f)).card=1 := by
  obtain ⟨f,hf⟩ := hn
  obtain ⟨g,hg,hgc,hgn⟩ := hproper
  let f' : {s : Finset V // s∈K ∧ s.card=3} := ⟨f,hA f hf⟩
  let g' : {s : Finset V // s∈K ∧ s.card=3} := ⟨g,hg,hgc⟩
  have hpath := (isPseudomanifold_iff.mp hK.isPseudomanifold).2 f' g'
  have hcross : ∃ F G : {s : Finset V // s∈K ∧ s.card=3},
      F.val∈A ∧ G.val∉A ∧ RidgeAdjacent 2 F.val G.val := by
    by_contra hno
    have hin : ∀ y : {s : Finset V // s∈K ∧ s.card=3},
        Relation.ReflTransGen (fun u v => RidgeAdjacent 2 u.val v.val) f' y → y.val∈A := by
      intro y hy
      induction hy with
      | refl => exact hf
      | @tail u v hp hadj ih =>
        by_contra hv
        exact hno ⟨u,v,ih,hv,hadj⟩
    exact hgn (hin g' hpath)
  obtain ⟨F,G,hF,hG,hFG⟩ := hcross
  let e := F.val∩G.val
  have hec : e.card=2 := (ridgeAdjacent_iff_card_inter.mp hFG).2
  have he : e∈K := (K.isRelLowerSet_faces F.property.1).2 inter_subset_left (card_pos.mp (by omega))
  have hpair : K.incidentFacets 2 e={F.val,G.val} :=
    incident_pair_of_two hK hec (mem_incidentFacets_iff.mpr ⟨F.property.1,inter_subset_left,F.property.2⟩)
      (mem_incidentFacets_iff.mpr ⟨G.property.1,inter_subset_right,G.property.2⟩)
      (ridgeAdjacent_iff_card_inter.mp hFG).1
  have hh : A.filter (fun f => e⊆f)={F.val} := by
    ext t
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨ht,hs⟩
      have hinc : t∈K.incidentFacets 2 e := mem_incidentFacets_iff.mpr ⟨(hA t ht).1,hs,(hA t ht).2⟩
      rw [hpair] at hinc
      rcases Set.mem_insert_iff.mp hinc with h|h
      · exact h
      · exact (hG (h ▸ ht)).elim
    · rintro rfl
      exact ⟨hF,inter_subset_left⟩
  exact ⟨e,he,hec,by rw [hh,card_singleton]⟩

#print axioms sphere_induced_edges_bound
#print axioms selected_facet_boundary_edge

omit [Fintype V] in
/-- Exact incidence double count between selected triangles and the
sphere edges supported on their allowed vertex set. -/
theorem selected_triangle_edge_sum (K : PC V) (A : Finset (Finset V)) (W : Finset V)
    (hA : ∀ f∈A, f∈K ∧ f.card=3 ∧ f⊆W) :
    (∑ e∈edgesIn K W, (A.filter (fun f => e⊆f)).card)=3*A.card := by
  classical
  calc
    _ = ∑ e∈edgesIn K W, ∑ f∈A, if e⊆f then 1 else 0 := by
      apply sum_congr rfl
      intro e _
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ f∈A, ∑ e∈edgesIn K W, if e⊆f then 1 else 0 := Finset.sum_comm
    _ = ∑ f∈A, 3 := by
      apply sum_congr rfl
      intro f hf
      rw [← Finset.sum_filter,← Finset.card_eq_sum_ones]
      have he : (edgesIn K W).filter (fun e => e⊆f)=f.powersetCard 2 := by
        ext e
        simp only [mem_filter,mem_edgesIn,mem_powersetCard]
        constructor
        · rintro ⟨⟨_,hc,_⟩,hs⟩
          exact ⟨hs,hc⟩
        · rintro ⟨hs,hc⟩
          exact ⟨⟨hs.trans (hA f hf).2.2,hc,(K.isRelLowerSet_faces (hA f hf).1).2 hs
            (card_pos.mp (by omega))⟩,hs⟩
      rw [he,card_powersetCard,(hA f hf).2.1]
      decide
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype V] in
/-- Every selected sphere ridge has at most two selected incident
triangles (and exactly two in the full sphere). -/
theorem selected_edge_degree_le_two (K : PC V) (hS : K.IsCombinatorialSphere 2)
    (A : Finset (Finset V)) (hA : ∀ f∈A, f∈K ∧ f.card=3)
    (e : Finset V) (he : e∈K) (hc : e.card=2) : (A.filter (fun f => e⊆f)).card≤2 := by
  classical
  obtain ⟨f,g,hne,hpair⟩ := all_sphere_edges hS he hc
  have hs : A.filter (fun f => e⊆f)⊆{f,g} := by
    intro t ht
    obtain ⟨htA,hsub⟩ := mem_filter.mp ht
    have hm : t∈K.incidentFacets 2 e := mem_incidentFacets_iff.mpr ⟨(hA t htA).1,hsub,(hA t htA).2⟩
    rw [hpair] at hm
    simpa using hm
  exact (card_le_card hs).trans (by rw [card_pair hne])

/-- Sharp bound for any nonempty proper subset of actual triangular
sphere facets on an allowed vertex subset. The strict one-face deficit
is supplied by an actual boundary ridge, not a numerical hypothesis. -/
theorem proper_sphere_facet_bound (K : PC V) (hS : K.IsCombinatorialSphere 2)
    (hfull : ∀ v : V, ({v}:Finset V)∈K)
    (root : Finset V) (hr : root∈K) (hc : root.card=3)
    (A : Finset (Finset V)) (W : Finset V) (hW : 3≤W.card)
    (hA : ∀ f∈A, f∈K ∧ f.card=3 ∧ f⊆W)
    (hn : A.Nonempty) (hproper : ∃ f∈K, f.card=3 ∧ f∉A) :
    A.card+5≤2*W.card := by
  classical
  obtain ⟨e,he,hec,hd1⟩ := selected_facet_boundary_edge K hS A
    (fun f hf => ⟨(hA f hf).1,(hA f hf).2.1⟩) hn hproper
  obtain ⟨f,hf⟩ := card_pos.mp (show 0<(A.filter (fun f => e⊆f)).card by omega)
  obtain ⟨hfA,hfe⟩ := mem_filter.mp hf
  have heW : e∈edgesIn K W := mem_edgesIn.mpr ⟨hfe.trans (hA f hfA).2.2,hec,he⟩
  have hd : ∀ e∈edgesIn K W, (A.filter (fun f => e⊆f)).card≤2 := by
    intro e he
    obtain ⟨_,hc,hm⟩ := mem_edgesIn.mp he
    exact selected_edge_degree_le_two K hS A (fun f hf => ⟨(hA f hf).1,(hA f hf).2.1⟩) e hm hc
  have hb : ∑ t∈(edgesIn K W).erase e,(A.filter (fun f => t⊆f)).card≤
      2*((edgesIn K W).card-1) := by
    calc
      _ ≤ ∑ t∈(edgesIn K W).erase e,2 := sum_le_sum (fun t ht => hd t (mem_of_mem_erase ht))
      _ = _ := by simp [card_erase_of_mem heW,Nat.mul_comm]
  have hsum := selected_triangle_edge_sum K A W hA
  have hsplit := sum_erase_add (s:=edgesIn K W) (f:=fun t => (A.filter (fun f => t⊆f)).card) heW
  rw [hd1,hsum] at hsplit
  have hedge := sphere_induced_edges_bound K hS hfull root hr hc W hW
  have hp : 0<(edgesIn K W).card := card_pos.mpr ⟨e,heW⟩
  omega

#print axioms selected_triangle_edge_sum
#print axioms proper_sphere_facet_bound

def sphereTriangles (K : PC V) : Finset (Finset V) :=
  Finset.univ.filter (fun f => f∈K ∧ f.card=3)

omit [LinearOrder V] in theorem mem_sphereTriangles (K : PC V) (f : Finset V) :
    f∈sphereTriangles K ↔ f∈K ∧ f.card=3 := by
  simp [sphereTriangles]

theorem sphereTriangles_card (K : PC V) (hS : K.IsCombinatorialSphere 2)
    (hfull : ∀ v : V, ({v}:Finset V)∈K) :
    (sphereTriangles K).card+4=2*Fintype.card V := by
  have ht := sphere_isTriangulatedSurface K hS
  have he := ht.faceCount_two_eq
  rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq hS] at he
  have hF : K.faceCount 2=(sphereTriangles K).card := by
    rw [faceCount_def,← Set.ncard_coe_finset]
    congr 1
    ext f
    exact ((mem_sphereTriangles K f)).symm
  have hv : K.faceCount 0 = Fintype.card V := by
    rw [← Rigidity.ncard_vertices]
    have hV : Rigidity.vertices K=Set.univ := by ext v; simp [Rigidity.vertices,hfull]
    rw [hV,Set.ncard_univ,Nat.card_eq_fintype_card]
  rw [hF,hv] at he
  omega

/-- Strict rooted face balance for a triangular disk with a second
pole attached across its opposite boundary side. The selected disk
faces A lie on W; the indicator b records choosing the second-pole
triangle. W includes the two fixed old vertices. Equal balance occurs
only for the empty rooted selection or the full witness. -/
theorem triangular_disk_two_pole_balance (K : PC V) (hS : K.IsCombinatorialSphere 2)
    (hfull : ∀ v : V, ({v}:Finset V)∈K)
    (root : Finset V) (hr : root∈K) (hc : root.card=3)
    (A : Finset (Finset V)) (W : Finset V) (hW : 2≤W.card)
    (hA : ∀ f∈A, f∈K ∧ f.card=3 ∧ f⊆W)
    (hrA : root∉A) (b : Bool) (hb : b=true → root⊆W) :
    A.card+b.toNat≤2*(W.card-2) ∧
      (A.card+b.toNat=2*(W.card-2) →
        (W.card=2 ∧ A=∅ ∧ b=false) ∨ (W=Finset.univ ∧ A=(sphereTriangles K).erase root ∧ b=true)) := by
  classical
  have hcard := sphereTriangles_card K hS hfull
  cases b
  · by_cases hzero : A=∅
    · subst A
      simp only [card_empty,Bool.toNat_false,zero_add,zero_le,true_and]
      intro hz
      left
      have h : W.card=2 := by omega
      simp [h]
    · obtain ⟨f,hf⟩ := nonempty_iff_ne_empty.mpr hzero
      have hh := card_le_card (hA f hf).2.2
      have hW' : 3≤W.card := by rw [(hA f hf).2.1] at hh; omega
      have hp := proper_sphere_facet_bound K hS hfull root hr hc A W hW' hA
        ⟨f,hf⟩ ⟨root,hr,hc,hrA⟩
      simp only [Bool.toNat_false,add_zero]
      exact ⟨by omega,fun he => False.elim (by omega)⟩
  · have hrW := hb rfl
    have hh := card_le_card hrW
    rw [hc] at hh
    let A' := insert root A
    have hA' : ∀ f∈A', f∈K ∧ f.card=3 ∧ f⊆W := by
      intro f hf
      rcases mem_insert.mp hf with rfl|hf
      · exact ⟨hr,hc,hrW⟩
      · exact hA f hf
    have hAcard : A'.card=A.card+1 := card_insert_of_notMem hrA
    have hsubset : A'⊆sphereTriangles K := by
      intro f hf
      exact (mem_sphereTriangles K f).mpr ⟨(hA' f hf).1,(hA' f hf).2.1⟩
    by_cases hEq : A'=sphereTriangles K
    · have hWfull : W=Finset.univ := by
        apply eq_univ_of_forall
        intro v
        obtain ⟨f,hf,hs,hfc⟩ := hS.isPure.exists_coface (hfull v)
        have hm : f∈A' := hEq.symm ▸ (mem_sphereTriangles K f).mpr ⟨hf,hfc⟩
        exact (hA' f hm).2.2 (singleton_subset_iff.mp hs)
      have hAeq : A=(sphereTriangles K).erase root := by
        rw [← hEq]
        exact (erase_insert hrA).symm
      have hWcard : W.card=Fintype.card V := by rw [hWfull,card_univ]
      rw [hEq] at hAcard
      simp only [Bool.toNat_true]
      refine ⟨by omega,fun _ => Or.inr ?_⟩
      simp [hWfull,hAeq]
    · have hproper : ∃ f∈K, f.card=3 ∧ f∉A' := by
        by_contra hno
        push Not at hno
        have hs : sphereTriangles K⊆A' := fun f hf =>
          hno f ((mem_sphereTriangles K f).mp hf).1 ((mem_sphereTriangles K f).mp hf).2
        exact hEq (subset_antisymm hsubset hs)
      have hp := proper_sphere_facet_bound K hS hfull root hr hc A' W (by omega) hA'
        ⟨root,mem_insert_self _ _⟩ hproper
      simp only [Bool.toNat_true]
      exact ⟨by omega,fun he => False.elim (by omega)⟩

#print axioms triangular_disk_two_pole_balance
end
end RandomThresholds.PlanarEnumeration
