import RandomThresholds.PlanarEnumerationGraftCounts
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {V : Type} [LinearOrder V] [Finite V]

structure RealizesTree (T : BlockTree V) (S : PC V) : Prop where
  sphere : S.IsCombinatorialSphere 2
  root : treeRoot T∈S
  root3 : (treeRoot T).card=3
  vertices : ∀ v, v∈S.vertices ↔ v∈introducedWithRoot T
  facets : ∀ f,faceIndicator S f+2*treeExitCount f T=treeFacetCount f T
  edges : ∀ e,e.card=2 → (e∈S ↔ treeHasEdge e T)

structure RealizesForest (b : IrredBlock V) (ch : BlockForest V) (S : PC V) : Prop where
  sphere : S.IsCombinatorialSphere 2
  vertices : ∀ v,v∈S.vertices ↔ v∈b.sphere.vertices ∨ v∈forestIntroduced ch
  facets : ∀ f,faceIndicator S f+2*forestExitCount f ch=faceIndicator b.sphere f+forestFacetCount f ch
  edges : ∀ e,e.card=2 → (e∈S ↔ e∈b.sphere ∨ forestHasEdge e ch)

omit [Finite V] [LinearOrder V] in theorem faceIndicator_pos_iff (K : PC V) (f : Finset V) :
    0<faceIndicator K f ↔ f∈K ∧ f.card=3 := by
  classical
  unfold faceIndicator
  split_ifs <;> simp_all

theorem mem_block_ledger (b : IrredBlock V) (v : V) :
    v∈b.root.sort (·≤·) ++ b.introduced ↔ v∈b.sphere.vertices := by
  rw [List.mem_append,Finset.mem_sort,mem_introduced_iff]
  constructor
  · rintro (hr|⟨hv,_⟩)
    · exact mem_vertices_of_mem b.root_mem hr
    · exact hv
  · intro hv
    by_cases h : v∈b.root
    · exact Or.inl h
    · exact Or.inr ⟨hv,h⟩

mutual

/-- A labelled block tree with distinct introduced labels and no reused
separator has an actual geometric realization as a sphere. -/
theorem realize_tree (T : BlockTree V) (hv : ValidTree T)
    (hn : (introducedWithRoot T).Nodup)
    (hex : ∀ f,treeExitCount f T≤1) (hr : treeExitCount (treeRoot T) T=0) :
    ∃ S,RealizesTree T S := by
  cases T with
  | node b mark ch =>
    have hn' : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup := by
      simpa [introducedWithRoot,treeRoot,treeIntroduced,List.append_assoc] using hn
    obtain ⟨S,hS⟩ := realize_forest b ch hv hn' hex
    have hroot : b.root∈S := by
      have hh := hS.facets b.root
      change forestExitCount b.root ch=0 at hr
      rw [hr] at hh
      have hp : faceIndicator b.sphere b.root=1 := by simp [faceIndicator,b.root_mem,b.root_card]
      rw [hp] at hh
      exact ((faceIndicator_pos_iff S b.root).mp (by omega)).1
    refine ⟨S,⟨hS.sphere,hroot,b.root_card,?_,hS.facets,hS.edges⟩⟩
    intro v
    rw [hS.vertices]
    change _ ↔ v∈b.root.sort (·≤·) ++ (b.introduced ++ forestIntroduced ch)
    rw [← List.append_assoc,List.mem_append,mem_block_ledger]

theorem realize_forest (b : IrredBlock V) (ch : BlockForest V) (hv : ValidForest b ch)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    (hex : ∀ f,forestExitCount f ch≤1) :
    ∃ S,RealizesForest b ch S := by
  cases ch with
  | nil =>
    exact ⟨b.sphere,⟨b.sphere_isSphere,by intro v; simp [forestIntroduced],
      by intro f; simp [forestExitCount,forestFacetCount],by intro e _; simp [forestHasEdge]⟩⟩
  | cons x T ch =>
    change x∈b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b ch at hv
    obtain ⟨hx,hx3,_,hTx,hT,hch⟩ := hv
    have hn' : ((b.root.sort (·≤·) ++ b.introduced) ++ (treeIntroduced T ++ forestIntroduced ch)).Nodup := hn
    have hnL := List.nodup_append'.mp hn'
    have hnR := List.nodup_append'.mp hnL.2.1
    have hsep : ∀ v∈treeIntroduced T,v∉b.sphere.vertices := by
      intro v ht hb
      exact (List.disjoint_left.mp hnL.2.2 ((mem_block_ledger b v).mpr hb))
        (List.mem_append_left _ ht)
    have hnT : (introducedWithRoot T).Nodup := by
      unfold introducedWithRoot
      rw [hTx]
      apply List.nodup_append'.mpr
      refine ⟨Finset.sort_nodup _ _,hnR.1,?_⟩
      apply List.disjoint_left.mpr
      intro v hv hx'
      exact hsep v hx' (mem_vertices_of_mem hx (by simpa only [Finset.mem_sort] using hv))
    have hnch : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup := by
      apply List.nodup_append'.mpr
      refine ⟨hnL.1,hnR.2.1,?_⟩
      apply List.disjoint_left.mpr
      intro v hv hc
      exact (List.disjoint_left.mp hnL.2.2 hv) (List.mem_append_right _ hc)
    have hET (f : Finset V) : treeExitCount f T≤1 := by
      have hh := hex f
      change (if f=x then 1 else 0)+treeExitCount f T+forestExitCount f ch≤1 at hh
      omega
    have hEc (f : Finset V) : forestExitCount f ch≤1 := by
      have hh := hex f
      change (if f=x then 1 else 0)+treeExitCount f T+forestExitCount f ch≤1 at hh
      omega
    have he0 := hex x
    change (if x=x then 1 else 0)+treeExitCount x T+forestExitCount x ch≤1 at he0
    rw [ite_eq_left rfl] at he0
    have hrT0 : treeExitCount (treeRoot T) T=0 := by rw [hTx]; omega
    have hx0 : forestExitCount x ch=0 := by omega
    obtain ⟨A,hA⟩ := realize_forest b ch hch hnch hEc
    obtain ⟨B,hB⟩ := realize_tree T hT hnT hET hrT0
    have hAx : x∈A := by
      have hh := hA.facets x
      rw [hx0] at hh
      have hp : faceIndicator b.sphere x=1 := by simp [faceIndicator,hx,hx3]
      rw [hp] at hh
      exact ((faceIndicator_pos_iff A x).mp (by omega)).1
    have hBx : x∈B := hTx ▸ hB.root
    have hI : A.vertices∩B.vertices=↑x := by
      ext v
      rw [Set.mem_inter_iff,hA.vertices,hB.vertices,introducedWithRoot,hTx,List.mem_append,Finset.mem_sort]
      change (_ ∧ _) ↔ v∈x
      constructor
      · rintro ⟨ha,hb|hb⟩
        · exact hb
        · rcases ha with ha|ha
          · exact False.elim (hsep v hb ha)
          · exact False.elim ((List.disjoint_left.mp hnR.2.2 hb) ha)
      · intro hv
        exact ⟨Or.inl (mem_vertices_of_mem hx hv),Or.inl hv⟩
    let P : CappedPair x := ⟨A,B,hA.sphere,hB.sphere,intersection_of_vertex_overlap hI hAx hBx⟩
    let S := (graftTriangle hx3 P).sphere
    refine ⟨S,⟨(graftTriangle hx3 P).sphere_isSphere,?_,?_,?_⟩⟩
    · intro v
      rw [show S.vertices=A.vertices∪B.vertices from graft_vertices_union hx3 P,
        Set.mem_union,hA.vertices,hB.vertices,introducedWithRoot,hTx,List.mem_append,Finset.mem_sort,
        forestIntroduced,List.mem_append]
      constructor
      · rintro ((ha|ha)|(hx'|ht'))
        · exact Or.inl ha
        · exact Or.inr (Or.inr ha)
        · exact Or.inl (mem_vertices_of_mem hx hx')
        · exact Or.inr (Or.inl ht')
      · rintro (ha|ht'|hc')
        · exact Or.inl (Or.inl ha)
        · exact Or.inr (Or.inr ht')
        · exact Or.inl (Or.inr hc')
    · intro f
      have hAf := hA.facets f
      have hBf := hB.facets f
      have hg := graft_facet_count hx3 P f
      change faceIndicator S f+2*(if f=x then 1 else 0)=faceIndicator A f+faceIndicator B f at hg
      change faceIndicator S f+2*((if f=x then 1 else 0)+treeExitCount f T+forestExitCount f ch)=_
      rw [forestFacetCount]
      omega
    · intro e he
      rw [show e∈S ↔ e∈A∨e∈B from graft_edge_iff hx3 P he,hA.edges e he,hB.edges e he]
      change (_∨_) ↔ _∨(_∨_)
      tauto

end

/-- The actual geometric realization recovers any represented sphere,
because the triangle parity ledger determines every facet. -/
theorem represented_realization {S R : PC V} (hS : S.IsCombinatorialSphere 2)
    {r : Finset V} {T : BlockTree V} (h : Represents S r T) (hR : RealizesTree T R) :
    R=S := by
  have he : ∀ f, faceIndicator R f=faceIndicator S f := by
    intro f
    have hh := hR.facets f
    rw [h.exits,h.facets] at hh
    omega
  apply le_antisymm
  · intro f hf
    obtain ⟨g,hg,hsub,hc⟩ := hR.sphere.isPure.exists_coface hf
    have hpos := (faceIndicator_pos_iff R g).mpr ⟨hg,hc⟩
    rw [he] at hpos
    exact (S.isRelLowerSet_faces ((faceIndicator_pos_iff S g).mp hpos).1).2 hsub (R.isRelLowerSet_faces hf).1
  · intro f hf
    obtain ⟨g,hg,hsub,hc⟩ := hS.isPure.exists_coface hf
    have hpos := (faceIndicator_pos_iff S g).mpr ⟨hg,hc⟩
    rw [← he] at hpos
    exact (R.isRelLowerSet_faces ((faceIndicator_pos_iff R g).mp hpos).1).2 hsub (S.isRelLowerSet_faces hf).1

#print axioms realize_tree
#print axioms represented_realization
end RandomThresholds.PlanarEnumeration
