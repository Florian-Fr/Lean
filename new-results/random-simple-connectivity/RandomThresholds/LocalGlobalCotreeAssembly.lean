import RandomThresholds.LocalGlobalGraphParent

/-! Assembly of the finite primal/dual separator. The actual graph-tree
criterion, graph parents, subtree identities, mod-two primal fundamental
cuts, and weighted centroid proof are combined. The final hypotheses are
finite closed triangular incidence, Euler count, actual primal BFS edge
and face depths, and two endpoints for each side. No centroid or abstract
separator is assumed. -/

namespace RandomThresholds.LocalGlobal
open Finset

variable {F E V : Type*} [DecidableEq F] [DecidableEq E] [DecidableEq V]

namespace ParentTree

/-- Transport shortest-path parent data from the graph on a finite subtype
back to the original face labels. -/
noncomputable def ofConnectedGraph (S : Finset F) (G : SimpleGraph ↥S)
    (hG : G.Connected) (root : ↥S) : ParentTree F := by
  classical
  refine ⟨S,root.val,root.property,
    (fun f => if h : f ∈ S then G.dist ⟨f,h⟩ root else 0),
    (fun f => if h : f ∈ S then (GraphParent.parent hG root ⟨f,h⟩).val else root.val),
    ?_,?_,?_,?_⟩
  · intro v hv; simp [hv]
  · simp [root.property, GraphParent.parent_root]
  · simp [root.property,SimpleGraph.dist_self]
  · intro v hv hne
    have hne' : (⟨v,hv⟩ : ↥S) ≠ root := fun h => hne (congrArg Subtype.val h)
    simpa [hv,(GraphParent.parent hG root ⟨v,hv⟩).property] using
      (GraphParent.parent_spec hG root ⟨v,hv⟩ hne').2

theorem ofConnectedGraph_parent_of_mem (S : Finset F) (G : SimpleGraph ↥S)
    (hG : G.Connected) (root f : ↥S) :
    (ofConnectedGraph S G hG root).parent f.val = (GraphParent.parent hG root f).val := by
  classical simp [ofConnectedGraph,f.property]

theorem ofConnectedGraph_adj_parent (S : Finset F) (G : SimpleGraph ↥S)
    (hG : G.Connected) (root f : ↥S) (hne : f ≠ root) :
    G.Adj f ⟨(ofConnectedGraph S G hG root).parent f.val,
      (ofConnectedGraph S G hG root).parent_mem f.val f.property⟩ := by
  have h := (GraphParent.parent_spec hG root f hne).1
  have he : (⟨(ofConnectedGraph S G hG root).parent f.val,
      (ofConnectedGraph S G hG root).parent_mem f.val f.property⟩ : ↥S) = GraphParent.parent hG root f :=
    Subtype.ext (ofConnectedGraph_parent_of_mem S G hG root f)
  rwa [he]

theorem ofTree_adj_parent (S : Finset F) (G : SimpleGraph ↥S)
    (hG : G.IsTree) (root f g : ↥S) (h : G.Adj f g) :
    (ofConnectedGraph S G hG.connected root).parent f.val = g.val ∨
    (ofConnectedGraph S G hG.connected root).parent g.val = f.val := by
  rw [ofConnectedGraph_parent_of_mem,ofConnectedGraph_parent_of_mem]
  exact (GraphParent.adj_is_parent_of_tree hG root h).elim
    (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))

end ParentTree

namespace TriangleIncidence
variable (D : TriangleIncidence F E)

/-- At most three distinct neighboring triangles across actual sides,
since a side belongs to at most two triangles. -/
theorem neighbor_faces_card_le_three {f : F} (hf : f ∈ D.faces) (N : Finset F)
    (hN : N ⊆ D.faces) (hnf : f ∉ N)
    (hAdj : ∀ g ∈ N, ∃ e ∈ D.edges, e ∈ D.sides f ∧ e ∈ D.sides g) : N.card ≤ 3 := by
  classical
  let map : ↥N → E := fun g => (hAdj g.val g.property).choose
  have hm : ∀ g : ↥N, map g ∈ D.sides f ∧ map g ∈ D.sides g.val ∧ map g ∈ D.edges := by
    intro g
    exact ⟨(hAdj g.val g.property).choose_spec.2.1,(hAdj g.val g.property).choose_spec.2.2,
      (hAdj g.val g.property).choose_spec.1⟩
  have hinj : Function.Injective map := by
    intro g h he
    by_contra hne
    have hgh : g.val ≠ h.val := fun hh => hne (Subtype.ext hh)
    have hfg : f ≠ g.val := fun hh => hnf (hh ▸ g.property)
    have hfh : f ≠ h.val := fun hh => hnf (hh ▸ h.property)
    have hs : ({f,g.val,h.val} : Finset F) ⊆ D.faces.filter (fun z => map g ∈ D.sides z) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hf,(hm g).1⟩
      · exact mem_filter.mpr ⟨hN g.property,(hm g).2.1⟩
      · exact mem_filter.mpr ⟨hN h.property,he.symm ▸ (hm h).2.1⟩
    have hcard := card_le_card hs
    have h3 : ({f,g.val,h.val} : Finset F).card = 3 := by
      rw [card_insert_of_notMem (by simp [hfg,hfh]),card_pair hgh]
    rw [h3] at hcard
    have hmax := D.degree_le_two (map g) (hm g).2.2
    omega
  have hs : (univ : Finset ↥N).image map ⊆ D.sides f := by
    intro e he
    obtain ⟨g,_,rfl⟩ := mem_image.mp he
    exact (hm g).1
  rw [← D.sides_card f hf, ← Fintype.card_coe N, ← card_univ]
  rw [← card_image_of_injective _ hinj]
  exact card_le_card hs

/-- Exact construction of a rooted cotree cut system from a primal root
tree and the actual complementary dual graph. Euler count and the
simplicial uniqueness of a shared edge give the dual-tree property.
Every cotree parent edge has its actual primal edge label. -/
noncomputable def rootedCotreeCuts_of_tree (d : D.DepthData) (ends : E → Finset V)
    (T : PrimalTree ends) (R : T.RootSystem)
    (hDepth : ∀ e ∈ T.edges, d.edgeDepth e = T.depth (T.childVertex e))
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (hfaces : ∀ f ∈ D.faces, EvenEdges ends (D.sides f))
    (hunique : ∀ f ∈ D.faces, ∀ g ∈ D.faces, f ≠ g →
      ∀ e e' : E, e ∈ D.sides f → e ∈ D.sides g → e' ∈ D.sides f → e' ∈ D.sides g → e = e')
    (hends : ∀ e ∈ D.edges, ∃ a ∈ R.vertices, ∃ b ∈ R.vertices, a ≠ b ∧ ends e = {a,b})
    (hTree : (D.dualGraph T.edges).IsTree) (root : ↥D.faces) : D.RootedCotreeCuts d := by
  classical
  let G := D.dualGraph T.edges
  let P := ParentTree.ofConnectedGraph D.faces G hTree.connected root
  have hnodes : P.nodes = D.faces := rfl
  have hroot : P.root = root.val := rfl
  have parent_adj : ∀ f ∈ D.faces, f ≠ P.root →
      D.ComplementAdj T.edges f (P.parent f) := by
    intro f hf hn
    let a : ↥D.faces := ⟨f,hf⟩
    have hne : a ≠ root := fun he => hn (congrArg Subtype.val he)
    exact (ParentTree.ofConnectedGraph_adj_parent D.faces G hTree.connected root a hne).2
  have parent_either : ∀ f ∈ D.faces, ∀ g ∈ D.faces, f ≠ g →
      D.ComplementAdj T.edges f g → P.parent f = g ∨ P.parent g = f := by
    intro f hf g hg hne ha
    exact ParentTree.ofTree_adj_parent D.faces G hTree root ⟨f,hf⟩ ⟨g,hg⟩
      ⟨fun h => hne (congrArg Subtype.val h),ha⟩
  have hcut : ∀ f ∈ D.faces, f ≠ P.root → Nonempty (D.FundamentalCut d (P.subtree f)) := by
    intro f hf hne
    have hpa := parent_adj f hf hne
    obtain ⟨_,hpF,e,he,hfe,hpe⟩ := hpa
    have hfsub : f ∈ P.subtree f := P.mem_subtree.mpr ⟨hf,0,by omega,rfl⟩
    have hpout := P.parent_not_mem_own_subtree hf hne
    have hS : P.subtree f ⊆ D.faces := P.subtree_subset _
    have heB : e ∈ D.boundary (P.subtree f) := mem_filter.mpr
      ⟨(mem_sdiff.mp he).1,D.degree_one_of_split_pair hS (mem_sdiff.mp he).1 hfsub hpF hfe hpe hpout⟩
    have hsupport : D.boundary (P.subtree f) ⊆ insert e T.edges := by
      intro z hz
      by_cases hzt : z ∈ T.edges
      · exact mem_insert_of_mem hzt
      · obtain ⟨hzE,hzdeg⟩ := mem_filter.mp hz
        have hSpos : ((P.subtree f).filter fun a => z ∈ D.sides a).Nonempty :=
          card_pos.mp (by change 0 < D.degree (P.subtree f) z; omega)
        have hCdeg : D.degree (D.faces \ P.subtree f) z = 1 := by
          have hsum := D.degree_union (S := P.subtree f) (T := D.faces \ P.subtree f) disjoint_sdiff z
          rw [union_sdiff_of_subset hS,hclosed z hzE,hzdeg] at hsum
          omega
        have hCpos : ((D.faces \ P.subtree f).filter fun a => z ∈ D.sides a).Nonempty :=
          card_pos.mp (by change 0 < D.degree (D.faces \ P.subtree f) z; omega)
        obtain ⟨a,ha⟩ := hSpos
        obtain ⟨b,hb⟩ := hCpos
        obtain ⟨haS,haz⟩ := mem_filter.mp ha
        obtain ⟨hbS,hbz⟩ := mem_filter.mp hb
        have hbn := (mem_sdiff.mp hbS).2
        have hab : a ≠ b := fun he => hbn (he ▸ haS)
        have hAdj : D.ComplementAdj T.edges a b :=
          ⟨hS haS,(mem_sdiff.mp hbS).1,z,mem_sdiff.mpr ⟨hzE,hzt⟩,haz,hbz⟩
        have hfnep : f ≠ P.parent f := fun hh => by have := P.level_step f hf hne; rw [← hh] at this; omega
        rcases parent_either a (hS haS) b (mem_sdiff.mp hbS).1 hab hAdj with h | h
        · have han : a ≠ P.root := fun he => hab ((he ▸ P.parent_root).symm.trans h)
          have haf := P.parent_crosses_subtree (hS haS) han (Or.inl ⟨haS,h ▸ hbn⟩)
          have hbp : b = P.parent f := h.symm.trans (congrArg P.parent haf)
          have hfz : z ∈ D.sides f := haf ▸ haz
          have hpz : z ∈ D.sides (P.parent f) := hbp ▸ hbz
          exact mem_insert.mpr (Or.inl (hunique f hf _ hpF hfnep z e hfz hpz hfe hpe))
        · have hbn' : b ≠ P.root := fun he => hab.symm ((he ▸ P.parent_root).symm.trans h)
          have hbf := P.parent_crosses_subtree (mem_sdiff.mp hbS).1 hbn' (Or.inr ⟨hbn,h ▸ haS⟩)
          have hap : a = P.parent f := h.symm.trans (congrArg P.parent hbf)
          have hfz : z ∈ D.sides f := hbf ▸ hbz
          have hpz : z ∈ D.sides (P.parent f) := hap ▸ haz
          exact mem_insert.mpr (Or.inl (hunique f hf _ hpF hfnep z e hfz hpz hfe hpe))
    obtain ⟨a,ha,b,hb,hab,heends⟩ := hends e (mem_sdiff.mp he).1
    exact ⟨fundamentalCut_of_treeSupport d ends T R hDepth hfaces hS (mem_sdiff.mp he).2 hsupport heB ha hb hab heends⟩
  refine ⟨P.root,P.root_mem,P.level,P.level_root,P.subtree,?_,P.root_subtree,
    P.children,?_,?_,?_,?_,?_,?_,?_⟩
  · intro f hf; exact P.subtree_subset f
  · intro f hf; exact P.children_subset f
  · intro f hf g hg; have := P.child_level hg; omega
  · intro f hf; exact P.subtree_children hf
  · intro f hf g hg; exact P.child_subtree_subset hg
  · intro f hf g hg h hh hne; exact P.disjoint_child_subtrees hg hh hne
  · intro f hf
    by_cases he : f = P.root
    · have hN := D.neighbor_faces_card_le_three hf (P.children f) (P.children_subset f)
        (fun hh => by have := P.child_level hh; omega) (by
          intro g hg
          obtain ⟨hgF,hgne,hgp⟩ := P.mem_children.mp hg
          obtain ⟨_,_,e,he,hge,hpe⟩ := parent_adj g hgF hgne
          exact ⟨e,(mem_sdiff.mp he).1,hgp ▸ hpe,hge⟩)
      simpa [he] using hN
    · have hpn : P.parent f ≠ f := by
        intro h; have := P.level_step f hf he; rw [h] at this; omega
      have hpc : P.parent f ∉ P.children f := by
        intro h; have := P.child_level h; have := P.level_step f hf he; omega
      let N := insert (P.parent f) (P.children f)
      have hN : N ⊆ D.faces := insert_subset_iff.mpr ⟨P.parent_mem f hf,P.children_subset f⟩
      have hnf : f ∉ N := by
        simp only [N,mem_insert,not_or]
        exact ⟨hpn.symm,fun h => by have := P.child_level h; omega⟩
      have hNcard := D.neighbor_faces_card_le_three hf N hN hnf (by
        intro g hg
        rcases mem_insert.mp hg with rfl | hg
        · obtain ⟨_,_,e,he,hfe,hpe⟩ := parent_adj f hf he
          exact ⟨e,(mem_sdiff.mp he).1,hfe,hpe⟩
        · obtain ⟨hgF,hgne,hgp⟩ := P.mem_children.mp hg
          obtain ⟨_,_,e,he,hge,hpe⟩ := parent_adj g hgF hgne
          exact ⟨e,(mem_sdiff.mp he).1,hgp ▸ hpe,hge⟩)
      change (insert (P.parent f) (P.children f)).card ≤ 3 at hNcard
      rw [card_insert_of_notMem hpc] at hNcard
      simpa [he] using hNcard
  · intro f hf hn; exact Classical.choice (hcut f hf hn)

end TriangleIncidence
end RandomThresholds.LocalGlobal
