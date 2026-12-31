import RandomThresholds.LocalGlobalCotreeAssembly
import RandomThresholds.LocalGlobalDrawnDisk

/-! Construct the primal BFS system, endpoint parity, and face-depth data
for an actual finite abstract simplicial complex. The final separator
endpoint requires the usual combinatorial sphere conditions (closed
degree-two incidence, dual and primal connectivity, Euler count), but no
primal or dual tree, separator, centroid, or fundamental cut is assumed.
The derivation of those combinatorial conditions from a topological disk
capped along its boundary is the remaining geometric bridge. -/

namespace RandomThresholds.LocalGlobal

open Finset TopComb

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- Actual primal one-skeleton (with no loops). -/
def simplexGraph : SimpleGraph (Fin n) where
  Adj v w := v ≠ w ∧ ({v,w}:Finset (Fin n)) ∈ K
  symm := ⟨by intro v w h; exact ⟨h.1.symm, by simpa [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem simplexGraph_adj_of_face {f : Finset (Fin n)} (hf : f ∈ K)
    {v w : Fin n} (hv : v ∈ f) (hw : w ∈ f) (hne : v ≠ w) :
    (simplexGraph K).Adj v w := by
  refine ⟨hne,(K.isRelLowerSet_faces hf).2 ?_ (by simp)⟩
  rw [insert_subset_iff,singleton_subset_iff]
  exact ⟨hv,hw⟩

/-- Pair of actual labels constituting a chosen BFS parent edge. -/
noncomputable def parentPair (hG : (simplexGraph K).Connected) (root v : Fin n) : Finset (Fin n) :=
  {GraphParent.parent hG root v,v}

theorem parentPair_injOn (hG : (simplexGraph K).Connected) (root : Fin n) :
    Set.InjOn (parentPair K hG root) {v | v ≠ root} := by
  intro v hv w hw heq
  have h₁ := (GraphParent.parent_spec hG root v hv).2
  have h₂ := (GraphParent.parent_spec hG root w hw).2
  by_contra hne
  have hmem : v ∈ parentPair K hG root w := heq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hmem' : w ∈ parentPair K hG root v := heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [parentPair,mem_insert,mem_singleton] at hmem hmem'
  have h := hmem.resolve_right hne
  have h' := hmem'.resolve_right (Ne.symm hne)
  rw [← h] at h₂
  rw [← h'] at h₁
  omega

theorem parentPair_mem_sizeFaces (hG : (simplexGraph K).Connected) (root v : Fin n) (hne : v ≠ root) :
    parentPair K hG root v ∈ sizeFaces K 2 := by
  have ha := (GraphParent.parent_spec hG root v hne).1
  have ha' : v ≠ GraphParent.parent hG root v ∧ ({v,GraphParent.parent hG root v}:Finset (Fin n)) ∈ K := ha
  exact (mem_sizeFaces K _).mpr ⟨by simpa [parentPair,Finset.pair_comm] using ha'.2,
    card_pair ha'.1.symm⟩

/-- Actual primal tree edges, one for each vertex other than the root. -/
noncomputable def bfsTreeEdges (hG : (simplexGraph K).Connected) (root : Fin n) : Finset (Finset (Fin n)) :=
  (univ.erase root).image (parentPair K hG root)

noncomputable def childOf (hG : (simplexGraph K).Connected) (root : Fin n) (e : Finset (Fin n)) : Fin n := by
  classical
  exact if h : ∃ v ∈ (univ : Finset (Fin n)).erase root, parentPair K hG root v = e
    then h.choose else root

theorem childOf_spec (hG : (simplexGraph K).Connected) (root : Fin n) {e : Finset (Fin n)}
    (he : e ∈ bfsTreeEdges K hG root) : childOf K hG root e ≠ root ∧
    parentPair K hG root (childOf K hG root e) = e := by
  classical
  have h := mem_image.mp he
  have hs := h.choose_spec
  simp only [childOf,h]
  exact ⟨ne_of_mem_erase hs.1,hs.2⟩

/-- A primal tree obtained from actual shortest-path parents on the
one-skeleton. -/
noncomputable def simplexPrimalTree (hG : (simplexGraph K).Connected) (root : Fin n) :
    PrimalTree (fun e : Finset (Fin n) => e) where
  edges := bfsTreeEdges K hG root
  parentVertex e := GraphParent.parent hG root (childOf K hG root e)
  childVertex := childOf K hG root
  depth v := (simplexGraph K).dist v root
  endpoints := fun e he => (childOf_spec K hG root he).2.symm
  child_deeper := fun e he => (GraphParent.parent_spec hG root _ (childOf_spec K hG root he).1).2
  unique_child := by
    intro e he f hf h
    rw [← (childOf_spec K hG root he).2,← (childOf_spec K hG root hf).2,h]

theorem simplexPrimalTree_edges_subset (hG : (simplexGraph K).Connected) (root : Fin n) :
    (simplexPrimalTree K hG root).edges ⊆ sizeFaces K 2 := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  exact parentPair_mem_sizeFaces K hG root v (ne_of_mem_erase hv)

theorem simplexPrimalTree_card (hG : (simplexGraph K).Connected) (root : Fin n) :
    (simplexPrimalTree K hG root).edges.card + 1 = n := by
  change ((univ.erase root).image (parentPair K hG root)).card + 1 = n
  rw [card_image_of_injOn (fun v hv w hw he => parentPair_injOn K hG root (ne_of_mem_erase hv) (ne_of_mem_erase hw) he)]
  simpa using card_erase_add_one (mem_univ root : root ∈ (univ : Finset (Fin n)))

noncomputable def simplexRootSystem (hG : (simplexGraph K).Connected) (root : Fin n) :
    (simplexPrimalTree K hG root).RootSystem where
  vertices := univ
  root := root
  root_mem := mem_univ _
  depth_root := SimpleGraph.dist_self
  parent_exists := by
    intro v hv hne
    let e := parentPair K hG root v
    have he : e ∈ bfsTreeEdges K hG root := mem_image.mpr ⟨v,mem_erase.mpr ⟨hne,mem_univ _⟩,rfl⟩
    have hc := childOf_spec K hG root he
    exact ⟨e,he,parentPair_injOn K hG root hc.1 hne hc.2,mem_univ _⟩

variable {K}

/-- Two distinct domain triangles have at most one shared side. -/
theorem simplex_shared_side_unique {K : AbstractSimplicialComplex (Fin n)}
    {hdeg : ∀ e ∈ sizeFaces K 2, ((sizeFaces K 3).filter fun f => e ∈ f.powersetCard 2).card ≤ 2}
    {f g : Finset (Fin n)} (hf : f ∈ (simplexIncidence K hdeg).faces)
    (hg : g ∈ (simplexIncidence K hdeg).faces) (hfg : f ≠ g)
    {e e' : Finset (Fin n)} (hef : e ∈ (simplexIncidence K hdeg).sides f)
    (heg : e ∈ (simplexIncidence K hdeg).sides g) (he'f : e' ∈ (simplexIncidence K hdeg).sides f)
    (he'g : e' ∈ (simplexIncidence K hdeg).sides g) : e = e' := by
  have hfcard := (mem_sizeFaces K _).mp hf |>.2
  have hgcard := (mem_sizeFaces K _).mp hg |>.2
  obtain ⟨hef,hecard⟩ := mem_powersetCard.mp hef
  obtain ⟨heg,_⟩ := mem_powersetCard.mp heg
  obtain ⟨he'f,he'card⟩ := mem_powersetCard.mp he'f
  obtain ⟨he'g,_⟩ := mem_powersetCard.mp he'g
  have hI : (f ∩ g).card ≤ 2 := by
    by_contra! hlt
    have h₁ := card_le_card (inter_subset_left (s₁:=f) (s₂:=g))
    have h₂ := card_le_card (inter_subset_right (s₁:=f) (s₂:=g))
    have heqf := eq_of_subset_of_card_le (inter_subset_left (s₁:=f) (s₂:=g)) (by omega)
    have heqg := eq_of_subset_of_card_le (inter_subset_right (s₁:=f) (s₂:=g)) (by omega)
    exact hfg (heqf.symm.trans heqg)
  have heq := eq_of_subset_of_card_le (subset_inter hef heg) (by omega)
  have he'q := eq_of_subset_of_card_le (subset_inter he'f he'g) (by omega)
  exact heq.trans he'q.symm

/-- Every simplicial triangular face has even incidence at each vertex. -/
theorem simplex_triangle_even {f : Finset (Fin n)} (hf : f.card = 3) :
    EvenEdges (fun e : Finset (Fin n) => e) (f.powersetCard 2) := by
  classical
  intro v
  unfold parity
  rw [sum_boole]
  by_cases hv : v ∈ f
  · have heq : (f.powersetCard 2).filter (fun e => v ∈ e) = (f.erase v).image (fun w => {v,w}) := by
      ext e
      constructor
      · intro he
        obtain ⟨he,hev⟩ := mem_filter.mp he
        obtain ⟨hes,hecard⟩ := mem_powersetCard.mp he
        obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hecard
        simp only [mem_insert,mem_singleton] at hev
        rcases hev with rfl | rfl
        · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨hxy.symm,hes (by simp)⟩,rfl⟩
        · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨hxy,hes (by simp)⟩,by rw [Finset.pair_comm]⟩
      · intro he
        obtain ⟨w,hw,rfl⟩ := mem_image.mp he
        obtain ⟨hwn,hwf⟩ := mem_erase.mp hw
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hwf⟩,
          card_pair hwn.symm⟩,mem_insert_self _ _⟩
    have hinj : Set.InjOn (fun w : Fin n => ({v,w}:Finset (Fin n))) (f.erase v) := by
      intro x hx y hy h
      have heq : ({v,x}:Finset (Fin n)) = {v,y} := h
      have hmem : x ∈ ({v,y}:Finset (Fin n)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      exact (mem_insert.mp hmem).resolve_left (ne_of_mem_erase hx) |> mem_singleton.mp
    rw [heq,card_image_of_injOn hinj,card_erase_of_mem hv,hf]
    decide
  · have heq : (f.powersetCard 2).filter (fun e => v ∈ e) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hv ((mem_powersetCard.mp (mem_filter.mp he).1).1 (mem_filter.mp he).2)
    simp [heq]

/-- The maximum of the BFS vertex distances on any actual edge or face. -/
noncomputable def simplexDepthData (K : AbstractSimplicialComplex (Fin n))
    {hdeg : ∀ e ∈ sizeFaces K 2, ((sizeFaces K 3).filter fun f => e ∈ f.powersetCard 2).card ≤ 2}
    (hG : (simplexGraph K).Connected) (root : Fin n) : (simplexIncidence K hdeg).DepthData where
  faceDepth f := f.sup (fun v => (simplexGraph K).dist v root)
  edgeDepth e := e.sup (fun v => (simplexGraph K).dist v root)
  incident := by
    intro f hf e he
    obtain ⟨hes,hecard⟩ := mem_powersetCard.mp he
    have hfK := (mem_sizeFaces K f).mp hf |>.1
    obtain ⟨x,hx⟩ : e.Nonempty := card_pos.mp (by omega)
    refine ⟨Finset.sup_mono hes,Finset.sup_le_iff.mpr ?_⟩
    intro v hv
    have hle : (simplexGraph K).dist x root ≤ e.sup (fun v => (simplexGraph K).dist v root) := Finset.le_sup (f:=fun v => (simplexGraph K).dist v root) hx
    by_cases hvx : v = x
    · subst v; omega
    · have ha := simplexGraph_adj_of_face K hfK hv (hes hx) hvx
      have ht : (simplexGraph K).dist v root ≤ (simplexGraph K).dist v x + (simplexGraph K).dist x root := hG.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at ht
      omega

theorem simplexDepthData_tree_depth (K : AbstractSimplicialComplex (Fin n))
    {hdeg : ∀ e ∈ sizeFaces K 2, ((sizeFaces K 3).filter fun f => e ∈ f.powersetCard 2).card ≤ 2}
    (hG : (simplexGraph K).Connected) (root : Fin n) :
    ∀ e ∈ (simplexPrimalTree K hG root).edges,
      (simplexDepthData K (hdeg:=hdeg) hG root).edgeDepth e =
        (simplexPrimalTree K hG root).depth ((simplexPrimalTree K hG root).childVertex e) := by
  intro e he
  let T := simplexPrimalTree K hG root
  change e.sup T.depth = T.depth (T.childVertex e)
  conv_lhs => rw [T.endpoints e he,Finset.sup_insert,Finset.sup_singleton]
  change max (T.depth (T.parentVertex e)) (T.depth (T.childVertex e)) = T.depth (T.childVertex e)
  exact max_eq_right (by have h := T.child_deeper e he; omega)

/-- Actual finite simplicial separator and recursive split tree with no
assumed tree or cut certificate. The combinatorial sphere conditions are
closed triangular incidence, connected primal and dual graphs, Euler
count and a nonempty face set. They hold for a triangulated sphere; the
topological derivation and disk cap are separate geometric work. -/
theorem simplex_exists_balanced_tree (K : AbstractSimplicialComplex (Fin n))
    (hdeg : ∀ e ∈ sizeFaces K 2, ((sizeFaces K 3).filter fun f => e ∈ f.powersetCard 2).card ≤ 2)
    (hclosed : ∀ e ∈ (simplexIncidence K hdeg).edges, (simplexIncidence K hdeg).degree (sizeFaces K 3) e = 2)
    (hG : (simplexGraph K).Connected) (hconn : (simplexIncidence K hdeg).DualConnected (sizeFaces K 3))
    (hne : (sizeFaces K 3).Nonempty) (hEuler : n + (sizeFaces K 3).card = (sizeFaces K 2).card + 2)
    (root : Fin n) (m : ℕ) (hm : 72900 ≤ m) :
    ∀ S ⊆ sizeFaces K 3, ∃ t : FaceSplitTree (simplexIncidence K hdeg) S, FaceSplitTree.Balanced m 135 t := by
  let D := simplexIncidence K hdeg
  let T := simplexPrimalTree K hG root
  let R := simplexRootSystem K hG root
  let d := simplexDepthData K (hdeg:=hdeg) hG root
  have hfaces : ∀ f ∈ D.faces, EvenEdges (fun e : Finset (Fin n) => e) (D.sides f) :=
    fun f hf => simplex_triangle_even ((mem_sizeFaces K f).mp hf).2
  have hunique : ∀ f ∈ D.faces, ∀ g ∈ D.faces, f ≠ g →
      ∀ e e' : Finset (Fin n), e ∈ D.sides f → e ∈ D.sides g → e' ∈ D.sides f → e' ∈ D.sides g → e = e' :=
    fun f hf g hg hfg e e' => simplex_shared_side_unique hf hg hfg
  have hends : ∀ e ∈ D.edges, ∃ a ∈ R.vertices, ∃ b ∈ R.vertices, a ≠ b ∧ e = {a,b} := by
    intro e he
    obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp ((mem_sizeFaces K e).mp he).2
    exact ⟨a,mem_univ _,b,mem_univ _,hab,heq⟩
  have hcount : (D.edges \ T.edges).card + 1 = D.faces.card := by
    have hsub : T.edges ⊆ D.edges := simplexPrimalTree_edges_subset K hG root
    have hcard := simplexPrimalTree_card K hG root
    rw [card_sdiff_of_subset hsub]
    have hle := card_le_card hsub
    change T.edges.card + 1 = n at hcard
    change T.edges.card ≤ (sizeFaces K 2).card at hle
    change (sizeFaces K 2).card - T.edges.card + 1 = (sizeFaces K 3).card
    omega
  have hTree := D.dualGraph_isTree (fun e => e) T hclosed hconn hne hfaces hunique hcount
  let C := D.rootedCotreeCuts_of_tree d (fun e => e) T R (simplexDepthData_tree_depth K hG root)
    hclosed hfaces hunique hends hTree ⟨hne.choose,hne.choose_spec⟩
  exact D.exists_balanced_tree_of_centroidCuts d (fun H hH => C.exists_centroidCutData d hclosed hH) m hm

end RandomThresholds.LocalGlobal
