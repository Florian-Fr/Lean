import RandomThresholds.PlanarEnumerationBlockConnectivity
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {V : Type} [LinearOrder V] [Finite V]

def ForestClosedAway (b : IrredBlock V) (ch : BlockForest V) (t : Finset V) (W : Set V) : Prop :=
  ∀ a∈W, ∀ c, a∉t → c∉t → (({a,c}:Finset V)∈b.sphere ∨ forestHasEdge {a,c} ch) → c∈W

theorem forest_branch_separator (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    {v : V} (hV : v∈forestIntroduced ch) :
    ∃ (t : Finset V) (W : Set V), t∈b.sphere ∧ t.card=3 ∧ t≠b.root ∧
      v∉W ∧ v∉t ∧ (∀ a∉W,a∈forestIntroduced ch) ∧
      (∀ a∈b.sphere.vertices,a∈W) ∧ ForestClosedAway b ch t W := by
  cases ch with
  | nil => exact False.elim (List.not_mem_nil hV)
  | cons x T ch =>
    change x∈b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b ch at hv
    obtain ⟨hx,hx3,hxr,hTx,hT,hch⟩ := hv
    have hn' : ((b.root.sort (·≤·) ++ b.introduced) ++ (treeIntroduced T ++ forestIntroduced ch)).Nodup := hn
    have hnL := List.nodup_append'.mp hn'
    have hnR := List.nodup_append'.mp hnL.2.1
    have hsep : ∀ a∈treeIntroduced T,a∉b.sphere.vertices := by
      intro a ha hb
      exact (List.disjoint_left.mp hnL.2.2 ((mem_block_ledger b a).mpr hb)) (List.mem_append_left _ ha)
    have hnch : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup := by
      apply List.nodup_append'.mpr
      refine ⟨hnL.1,hnR.2.1,?_⟩
      apply List.disjoint_left.mpr
      intro a ha hc
      exact (List.disjoint_left.mp hnL.2.2 ha) (List.mem_append_right _ hc)
    change v∈treeIntroduced T ++ forestIntroduced ch at hV
    rw [List.mem_append] at hV
    rcases hV with hV|hV
    · let W : Set V := {a | a∉treeIntroduced T}
      refine ⟨x,W,hx,hx3,hxr,fun h => h hV,fun ht => hsep v hV (mem_vertices_of_mem hx ht),?_,?_,?_⟩
      · intro a ha
        have ha' : a∈treeIntroduced T := by simpa [W] using ha
        exact List.mem_append_left _ ha'
      · intro a ha ht
        exact hsep a ht ha
      · intro a ha c hat hct he
        by_contra hc
        have hc' : c∈treeIntroduced T := by simpa [W] using hc
        change _∨(_∨_) at he
        rcases he with hb|hTedge|hcedge
        · exact hsep c hc' (mem_vertices_of_mem hb (by simp))
        · have hAv := (treeHasVertex_iff a T hT).mp (tree_edge_vertices T hTedge a (by simp))
          rw [hTx] at hAv
          exact (hAv.resolve_left hat) |> ha
        · have hcv := (forestHasVertex_split c b ch hch).1 (forest_edge_vertices ch hcedge c (by simp))
          rcases hcv with hcv|hcv
          · exact hsep c hc' hcv
          · exact (List.disjoint_left.mp hnR.2.2 hc') hcv
    · obtain ⟨t,W,ht,ht3,htr,hVW,hvt,hW,hbW,hcW⟩ := forest_branch_separator b ch hch hnch hV
      refine ⟨t,W,ht,ht3,htr,hVW,hvt,?_,hbW,?_⟩
      · intro a ha
        exact List.mem_append_right _ (hW a ha)
      · intro a ha c hat hct he
        change _∨(_∨_) at he
        rcases he with hb|hTe|hce
        · exact hcW a ha c hat hct (Or.inl hb)
        · by_contra hc
          have hcv := (treeHasVertex_iff c T hT).mp (tree_edge_vertices T hTe c (by simp))
          rw [hTx] at hcv
          rcases hcv with hcv|hcv
          · exact hc (hbW c (mem_vertices_of_mem hx hcv))
          · exact (List.disjoint_left.mp hnR.2.2 hcv) (hW c hc)
        · exact hcW a ha c hat hct (Or.inr hce)

theorem forest_no_new_root_edges (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    {e : Finset V} (he : e.Nonempty) (hve : ∀ a∈e, a∈b.sphere.vertices)
    (h : forestHasEdge e ch) : e∈b.sphere := by
  cases ch with
  | nil => exact False.elim h
  | cons x T ch =>
    change x∈b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b ch at hv
    obtain ⟨hx,_,_,hTx,hT,hch⟩ := hv
    have hn' : ((b.root.sort (·≤·) ++ b.introduced) ++ (treeIntroduced T ++ forestIntroduced ch)).Nodup := hn
    have hnL := List.nodup_append'.mp hn'
    have hnR := List.nodup_append'.mp hnL.2.1
    have hsep : ∀ a∈treeIntroduced T,a∉b.sphere.vertices := by
      intro a ha hb
      exact (List.disjoint_left.mp hnL.2.2 ((mem_block_ledger b a).mpr hb)) (List.mem_append_left _ ha)
    have hnch : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup := by
      apply List.nodup_append'.mpr
      refine ⟨hnL.1,hnR.2.1,?_⟩
      apply List.disjoint_left.mpr
      intro a ha hc
      exact (List.disjoint_left.mp hnL.2.2 ha) (List.mem_append_right _ hc)
    rcases h with ht|hc
    · apply (b.sphere.isRelLowerSet_faces hx).2 _ he
      intro a ha
      have hm := (treeHasVertex_iff a T hT).mp (tree_edge_vertices T ht a ha)
      rw [hTx] at hm
      exact hm.resolve_right (fun h => hsep a h (hve a ha))
    · exact forest_no_new_root_edges b ch hch hnch he hve hc

def rootInseparable (S : PC V) (r : Finset V) (v : V) : Prop :=
  v∈S.vertices ∧ ∀ u∈r, ∀ t : Finset V, t.card≤3 → u∉t → v∉t →
    ∀ W : Set V, ClosedAway S t W → u∈W → v∈W

/-- The root irreducible block is intrinsic: its vertices are precisely
those not separated from any root vertex by deleting at most three other
vertices in the full graph. -/
theorem rootBlock_vertex_characterization (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    {S : PC V} (hS : RealizesForest b ch S) (v : V) :
    v∈b.sphere.vertices ↔ rootInseparable S b.root v := by
  constructor
  · intro h
    refine ⟨(hS.vertices v).mpr (Or.inl h),?_⟩
    intro u hu t ht hut hvt W hW huW
    have hWb : ClosedAway b.sphere t W := by
      intro a ha c hat hct he
      by_cases hac : a=c
      · exact hac ▸ ha
      · exact hW a ha c hat hct ((hS.edges {a,c} (card_pair hac)).mpr (Or.inl he))
    exact irred_closedAway b (mem_vertices_of_mem b.root_mem hu) h ht hut hvt hWb huW
  · rintro ⟨hV,hh⟩
    by_contra hnV
    have hm := ((hS.vertices v).mp hV).resolve_left hnV
    obtain ⟨t,W,ht,ht3,htr,hvW,hvt,hW,hbW,hclose⟩ := forest_branch_separator b ch hv hn hm
    have hnot : ¬b.root⊆t := fun h => htr (eq_of_subset_of_card_le h (by rw [ht3,b.root_card])).symm
    obtain ⟨u,hu,hut⟩ := not_subset.mp hnot
    apply hvW
    apply hh u hu t (by omega) hut hvt W
    · intro a ha c hat hct he
      by_cases hac : a=c
      · exact hac ▸ ha
      · exact hclose a ha c hat hct ((hS.edges {a,c} (card_pair hac)).mp he)
    · exact hbW u (mem_vertices_of_mem b.root_mem hu)

theorem rootBlock_edge_characterization (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    {S : PC V} (hS : RealizesForest b ch S) {e : Finset V} (he : e.card=2)
    (hve : ∀ a∈e,a∈b.sphere.vertices) :
    e∈b.sphere ↔ e∈S := by
  rw [hS.edges e he]
  exact ⟨Or.inl,fun h => h.elim id (forest_no_new_root_edges b ch hv hn (card_pos.mp (by omega)) hve)⟩

theorem rootBlock_unique (b c : IrredBlock V) (ch dh : BlockForest V)
    (hb : ValidForest b ch) (hc : ValidForest c dh)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    (hm : ((c.root.sort (·≤·) ++ c.introduced) ++ forestIntroduced dh).Nodup)
    {S : PC V} (hS : RealizesForest b ch S) (hT : RealizesForest c dh S)
    (hr : b.root=c.root) : b.sphere=c.sphere := by
  have hV : b.sphere.vertices=c.sphere.vertices := by
    ext v
    rw [rootBlock_vertex_characterization b ch hb hn hS,rootBlock_vertex_characterization c dh hc hm hT,hr]
  have helper : ∀ (P Q : IrredBlock V) (p q : BlockForest V),
      ValidForest P p → ValidForest Q q →
      ((P.root.sort (·≤·) ++ P.introduced) ++ forestIntroduced p).Nodup →
      ((Q.root.sort (·≤·) ++ Q.introduced) ++ forestIntroduced q).Nodup →
      RealizesForest P p S → RealizesForest Q q S → P.sphere.vertices=Q.sphere.vertices → P.sphere≤Q.sphere := by
    intro P Q p q hp hq hpn hqn hPS hQS hV' f hf
    obtain ⟨g,hg,hsub,hgc⟩ := P.sphere_isSphere.isPure.exists_coface hf
    have htri : g∈Q.sphere := by
      apply irred_all_triangles Q g hgc
      intro a ha d hd
      have hPa := mem_vertices_of_mem hg ha
      have hPd := mem_vertices_of_mem hg hd
      by_cases had : a=d
      · subst d
        have hQa : a∈Q.sphere.vertices := hV' ▸ hPa
        change ({a}:Finset V)∈Q.sphere at hQa
        simpa using hQa
      · have he : ({a,d}:Finset V)∈P.sphere :=
          (P.sphere.isRelLowerSet_faces hg).2 (by simp [insert_subset,ha,hd]) (by simp)
        have hpe : ∀ v∈({a,d}:Finset V),v∈P.sphere.vertices := by
          intro v hv
          simp only [mem_insert,mem_singleton] at hv
          exact hv.elim (· ▸ hPa) (· ▸ hPd)
        have hqe : ∀ v∈({a,d}:Finset V),v∈Q.sphere.vertices := fun v hv => hV' ▸ hpe v hv
        exact (rootBlock_edge_characterization Q q hq hqn hQS (card_pair had) hqe).mpr
          ((rootBlock_edge_characterization P p hp hpn hPS (card_pair had) hpe).mp he)
    exact (Q.sphere.isRelLowerSet_faces htri).2 hsub (P.sphere.isRelLowerSet_faces hf).1
  exact le_antisymm (helper b c ch dh hb hc hn hm hS hT hV) (helper c b dh ch hc hb hm hn hT hS hV.symm)

#print axioms rootBlock_vertex_characterization
#print axioms rootBlock_unique
end RandomThresholds.PlanarEnumeration
