import RandomThresholds.RootedWitnessBalance
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Set TopComb
noncomputable section

namespace RandomThresholds.WitnessForest

variable {V : Type*} [Finite V]

/-- A witness block with two state endpoints, interior vertices of nonstate
    types and no tested edge between state vertices.  All tested edges are
    carried by the block's vertices. -/
structure Block (S : Set V) where
  roots : Set V
  interior : Set V
  graph : SimpleGraph V
  root_card : roots.ncard = 2
  root_type : roots ⊆ S
  interior_type : Disjoint interior S
  interior_connected : (graph.induce interior).Connected
  edge_support : ∀ {u v}, graph.Adj u v → u ∈ roots ∪ interior ∧ v ∈ roots ∪ interior
  no_root_edge : ∀ {u v}, graph.Adj u v → u ∈ interior ∨ v ∈ interior
  root_neighbor : ∀ r ∈ roots, ∃ i ∈ interior, graph.Adj r i

def Block.vertices {S : Set V} (B : Block S) : Set V :=
  B.roots ∪ B.interior

omit [Finite V] in
/-- A connected interior subgraph of a witness contained in a disjoint
    interior block union belongs wholly to one old block.  Both endpoints and
    every tested edge lie in that same old block.  No independence of the
    old block graphs is presumed; they may share state endpoints. -/
theorem contained_witness_one_block {S : Set V} {J : Type*}
    (B : J → Block S) (W : Block S)
    (hdis : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (hinside : ∀ x ∈ W.interior, ∃ j, x ∈ (B j).interior)
    (hedges : ∀ u v, W.graph.Adj u v → ∃ j, (B j).graph.Adj u v) :
    ∃ j, W.interior ⊆ (B j).interior ∧ W.roots ⊆ (B j).roots ∧ W.graph ≤ (B j).graph := by
  classical
  obtain ⟨⟨x,hx⟩⟩ := W.interior_connected.nonempty
  obtain ⟨j,hxj⟩ := hinside x hx
  have hblock {u v : V} (hu : u ∈ (B j).interior) (hv : v ∈ W.interior)
      (h : W.graph.Adj u v) : v ∈ (B j).interior := by
    obtain ⟨k,hk⟩ := hedges u v h
    have huS : u ∉ S := fun hs => disjoint_left.mp (B j).interior_type hu hs
    have hvS : v ∉ S := fun hs => disjoint_left.mp W.interior_type hv hs
    have huk : u ∈ (B k).interior := ((B k).edge_support hk).1.resolve_left
      fun hr => huS ((B k).root_type hr)
    have hvk : v ∈ (B k).interior := ((B k).edge_support hk).2.resolve_left
      fun hr => hvS ((B k).root_type hr)
    by_cases hkj : k=j
    · exact hkj ▸ hvk
    · exact False.elim (disjoint_left.mp (hdis hkj) huk hu)
  have hsub : W.interior ⊆ (B j).interior :=
    (connected_induce_iff.mp W.interior_connected).2 x hx (B j).interior hxj
      (fun u _ hu v hv h => hblock hu hv h)
  have hroot : W.roots ⊆ (B j).roots := by
    intro r hr
    obtain ⟨i,hi,hri⟩ := W.root_neighbor r hr
    obtain ⟨k,hk⟩ := hedges r i hri
    have hiS : i ∉ S := fun hs => disjoint_left.mp W.interior_type hi hs
    have hik : i ∈ (B k).interior := ((B k).edge_support hk).2.resolve_left
      fun h => hiS ((B k).root_type h)
    have hkj : k=j := by
      by_contra hn
      exact disjoint_left.mp (hdis hn) hik (hsub hi)
    subst k
    exact ((B j).edge_support hk).1.resolve_right
      fun h => disjoint_left.mp (B j).interior_type h (W.root_type hr)
  refine ⟨j,hsub,hroot,?_⟩
  intro u v h
  obtain ⟨k,hk⟩ := hedges u v h
  rcases W.no_root_edge h with hu | hv
  · have huS : u ∉ S := fun hs => disjoint_left.mp W.interior_type hu hs
    have huk : u ∈ (B k).interior := ((B k).edge_support hk).1.resolve_left
      fun hr => huS ((B k).root_type hr)
    have hkj : k=j := by
      by_contra hn
      exact disjoint_left.mp (hdis hn) huk (hsub hu)
    exact hkj ▸ hk
  · have hvS : v ∉ S := fun hs => disjoint_left.mp W.interior_type hv hs
    have hvk : v ∈ (B k).interior := ((B k).edge_support hk).2.resolve_left
      fun hr => hvS ((B k).root_type hr)
    have hkj : k=j := by
      by_contra hn
      exact disjoint_left.mp (hdis hn) hvk (hsub hv)
    exact hkj ▸ hk

/-- A rooted weight is the sum of the vertex weights other than the fixed
    first endpoint.  The weights are those of the ambient exposed types. -/
def weight (wt : V → ℕ) (r : V) (W : Set V) : ℕ :=
  ∑ x ∈ (toFinite (W \ {r})).toFinset, wt x

/-- Strict balance sufficient for overlap counting.  Here all graph edges
    have endpoints in the selected vertex set and the overlap is a subgraph
    on the actual old labels; an equality case is an entire old witness or
    a single root with no edge. -/
def StrictBalance {S : Set V} (wt : V → ℕ) (B : Block S) : Prop :=
  ∀ r ∈ B.roots, ∀ W : Set V, r ∈ W → W ⊆ B.vertices →
    ∀ E : Set (Sym2 V), E ⊆ B.graph.edgeSet →
      (∀ e ∈ E, ∀ v ∈ e, v ∈ W) →
      E.ncard ≤ weight wt r W ∧
        (E.ncard = weight wt r W → (W = B.vertices ∧ E = B.graph.edgeSet) ∨ (W = {r} ∧ E=∅))

def Balanced {S : Set V} (wt : V → ℕ) (B : Block S) : Prop :=
  ∀ r ∈ B.roots, B.graph.edgeSet.ncard = weight wt r B.vertices

/-- Entire balanced repetition inside a previously disjoint-block union
    really is a repeat of one old witness.  In particular a new balanced
    witness cannot traverse several old witness blocks through shared state
    endpoints. -/
theorem repeated_witness {S : Set V} {J : Type*} (wt : V → ℕ)
    (B : J → Block S) (W : Block S)
    (hdis : Pairwise (Function.onFun Disjoint fun j => (B j).interior))
    (hstrict : ∀ j, StrictBalance wt (B j)) (hbalanced : Balanced wt W)
    (hinside : ∀ x ∈ W.interior, ∃ j, x ∈ (B j).interior)
    (hedges : ∀ u v, W.graph.Adj u v → ∃ j, (B j).graph.Adj u v) :
    ∃ j, W.vertices = (B j).vertices ∧ W.graph = (B j).graph := by
  classical
  obtain ⟨j,hI,hR,hG⟩ := contained_witness_one_block B W hdis hinside hedges
  obtain ⟨r,hr⟩ : W.roots.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [W.root_card]; decide)
  have hr' : r ∈ (B j).roots := hR hr
  have hV : W.vertices ⊆ (B j).vertices := union_subset_union hR hI
  have hE : W.graph.edgeSet ⊆ (B j).graph.edgeSet := SimpleGraph.edgeSet_mono hG
  have hends : ∀ e ∈ W.graph.edgeSet, ∀ v ∈ e, v ∈ W.vertices := by
    rintro ⟨u,v⟩ he x hx
    have h := W.edge_support (show W.graph.Adj u v from he)
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact h.1
    · exact h.2
  have heq := (hstrict j r hr' W.vertices (Or.inl hr) hV W.graph.edgeSet hE hends).2
    (hbalanced r hr)
  refine ⟨j,?_⟩
  rcases heq with h | ⟨hvr,hzero⟩
  · exact ⟨h.1, SimpleGraph.edgeSet_injective h.2⟩
  · obtain ⟨⟨x,hx⟩⟩ := W.interior_connected.nonempty
    have hxV : x ∈ W.vertices := Or.inr hx
    have hxR : x = r := by rw [hvr] at hxV; exact hxV
    exact False.elim (disjoint_left.mp W.interior_type (hxR ▸ hx) (W.root_type hr))


section Exponents

open Finset

def vertexMass (wt : V → ℕ) (U : Set V) : ℕ :=
  ∑ x ∈ (toFinite U).toFinset, wt x

theorem vertexMass_disjoint (wt : V → ℕ) (U W : Set V) (h : Disjoint U W) :
    vertexMass wt (U ∪ W) = vertexMass wt U + vertexMass wt W := by
  classical
  unfold vertexMass
  rw [Set.Finite.toFinset_union (toFinite U) (toFinite W)]
  apply Finset.sum_union
  exact Finset.disjoint_left.mpr fun x hx hy =>
    Set.disjoint_left.mp h (by simpa using hx) (by simpa using hy)

theorem vertexMass_sdiff_add (wt : V → ℕ) (U W : Set V) :
    vertexMass wt (U \ W) + vertexMass wt (U ∩ W) = vertexMass wt U := by
  have hd : Disjoint (U \ W) (U ∩ W) := Set.disjoint_left.mpr fun x hx hy => hx.2 hy.2
  rw [← vertexMass_disjoint wt _ _ hd]
  congr 1
  ext x
  constructor
  · rintro (hx|hx) <;> exact hx.1
  · intro hx
    by_cases h : x ∈ W
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl ⟨hx,h⟩

/-- The actual integer power of the scale parameter in the leading
    factorial moment: one vertex contributes its conditioning-type weight,
    each distinct unexposed edge test costs one power. -/
def exponent (wt : V → ℕ) (R L : Set V) (E : Set (Sym2 V)) : ℤ :=
  (vertexMass wt (L \ R) : ℤ) - (E.ncard : ℤ)

theorem new_vertex_mass (wt : V → ℕ) (R L W : Set V) (hR : R ⊆ L) :
    vertexMass wt ((L ∪ W) \ R) = vertexMass wt (L \ R) + vertexMass wt (W \ L) := by
  have he : (L ∪ W) \ R = (L \ R) ∪ (W \ L) := by
    ext x
    constructor
    · rintro ⟨hx,hr⟩
      rcases hx with hx|hx
      · exact Or.inl ⟨hx,hr⟩
      · by_cases hl : x ∈ L
        · exact Or.inl ⟨hl,hr⟩
        · exact Or.inr ⟨hx,hl⟩
    · rintro (hx|hx)
      · exact ⟨Or.inl hx.1,hx.2⟩
      · exact ⟨Or.inr hx.1,fun hr => hx.2 (hR hr)⟩
  rw [he]
  exact vertexMass_disjoint wt (L \ R) (W \ L) (Set.disjoint_left.mpr fun x hx hy => hy.2 hx.1)

theorem overlap_weight_split (wt : V → ℕ) (r : V) (L W : Set V) (hr : r ∈ L) :
    weight wt r W = vertexMass wt (W \ L) + weight wt r (W ∩ L) := by
  unfold weight
  have h := vertexMass_sdiff_add wt (W \ {r}) L
  have hs : (W \ {r}) \ L = W \ L := by
    ext x
    constructor
    · rintro ⟨⟨hx,_⟩,hl⟩
      exact ⟨hx,hl⟩
    · rintro ⟨hx,hl⟩
      exact ⟨⟨hx,fun h => hl (show x ∈ L from h ▸ hr)⟩,hl⟩
  have hi : (W \ {r}) ∩ L = (W ∩ L) \ {r} := by ext x; simp only [Set.mem_inter_iff,Set.mem_sdiff]; tauto
  rw [hs,hi] at h
  exact h.symm

/-- Each added balanced witness through an already present root cannot
    increase the scaled moment exponent.  Equality means either the entire
    witness is already present or it meets the old union only at its root.
    This counts overlaps against the entire old union, not just a single
    preceding block. -/
theorem leading_overlap_step {S : Set V} (wt : V → ℕ) (B : Block S)
    (hstrict : StrictBalance wt B) (hbalanced : Balanced wt B)
    (r : V) (hr : r ∈ B.roots)
    (R L : Set V) (E : Set (Sym2 V))
    (hR : R ⊆ L) (hrL : r ∈ L)
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ L) :
    exponent wt R (L ∪ B.vertices) (E ∪ B.graph.edgeSet) ≤ exponent wt R L E ∧
      (exponent wt R (L ∪ B.vertices) (E ∪ B.graph.edgeSet) = exponent wt R L E →
        (B.vertices ⊆ L ∧ B.graph.edgeSet ⊆ E) ∨ (B.vertices ∩ L = {r} ∧ B.graph.edgeSet ∩ E = ∅)) := by
  classical
  have hI : r ∈ B.vertices ∩ L := ⟨Or.inl hr,hrL⟩
  have hsub : B.vertices ∩ L ⊆ B.vertices := inter_subset_left
  have hends : ∀ e ∈ B.graph.edgeSet ∩ E, ∀ v ∈ e, v ∈ B.vertices ∩ L := by
    rintro ⟨u,v⟩ he x hx
    have hp := B.edge_support (show B.graph.Adj u v from he.1)
    refine ⟨?_, hE _ he.2 x hx⟩
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl|rfl
    · exact hp.1
    · exact hp.2
  have hb := hstrict r hr (B.vertices ∩ L) hI hsub
    (B.graph.edgeSet ∩ E) inter_subset_left hends
  have hbal := hbalanced r hr
  have hmass := new_vertex_mass wt R L B.vertices hR
  have hsplit := overlap_weight_split wt r L B.vertices hrL
  have hecard := Set.ncard_union_add_ncard_inter E B.graph.edgeSet
  rw [Set.inter_comm E B.graph.edgeSet] at hecard
  unfold exponent
  rw [hmass]
  constructor
  · omega
  · intro heq
    have hsame : (B.graph.edgeSet ∩ E).ncard = weight wt r (B.vertices ∩ L) := by omega
    rcases hb.2 hsame with ⟨hv,he⟩ | h
    · exact Or.inl ⟨Set.inter_eq_left.mp hv, Set.inter_eq_left.mp he⟩
    · exact Or.inr h

end Exponents

section StateForest

omit [Finite V] in
/-- A fresh state endpoint outside all old labels cannot have any existing
    incident forest edges.  Attaching it at an old root preserves acyclicity. -/
theorem fresh_endpoint_forest (F : SimpleGraph V) (hF : F.IsAcyclic)
    (L : Set V) (hL : ∀ u v, F.Adj u v → u ∈ L ∧ v ∈ L)
    (r w : V) (hr : r ∈ L) (hw : w ∉ L) :
    (F ⊔ SimpleGraph.edge r w).IsAcyclic := by
  apply SimpleGraph.IsAcyclic.sup_edge_of_not_reachable _ hF
  intro hreach
  obtain ⟨p⟩ := hreach
  have hh : ∀ {u v : V}, F.Walk u v → u ∈ L → v ∈ L := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih => exact fun _ => ih (hL a b hab).2
  exact hw (hh p hr)

omit [Finite V] in
/-- In a forest, the paths from a common root to a vertex they both visit
    have *exactly the same prefix*, not merely the same endpoint. -/
theorem common_vertex_same_prefix [DecidableEq V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) {r u v : V}
    (p : F.Walk r u) (q : F.Walk r v) (hp : p.IsPath) (hq : q.IsPath)
    (w : V) (hwp : w ∈ p.support) (hwq : w ∈ q.support) :
    p.takeUntil w hwp = q.takeUntil w hwq := by
  have h : (⟨p.takeUntil w hwp, hp.takeUntil hwp⟩ : F.Path r w) =
      (⟨q.takeUntil w hwq, hq.takeUntil hwq⟩ : F.Path r w) :=
    (hF.subsingleton_path r w).elim _ _
  exact congrArg Subtype.val h

/-- If a new balanced witness overlaps the old labels only at an initial
    root, its second root is truly fresh and its root edge can be added to
    the state forest. -/
theorem root_only_fresh_state {S : Set V} (B : Block S) (L : Set V)
    (r : V) (hr : r ∈ B.roots) (hrL : r ∈ L) (h : B.vertices ∩ L = {r}) :
    ∃ w ∈ B.roots, w ≠ r ∧ w ∉ L ∧ B.roots = {r,w} := by
  have hcard : 1 < B.roots.ncard := by rw [B.root_card]; decide
  obtain ⟨w,hw,hn⟩ := Set.exists_ne_of_one_lt_ncard hcard r
  have hsub : ({r,w} : Set V) ⊆ B.roots := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hr
    · exact hw
  have heq : ({r,w} : Set V) = B.roots := Set.eq_of_subset_of_ncard_le hsub
    (by rw [B.root_card, Set.ncard_pair hn.symm])
  refine ⟨w,hw,hn,?_,heq.symm⟩
  intro hwL
  have hmem : w ∈ B.vertices ∩ L := ⟨Or.inl hw,hwL⟩
  rw [h] at hmem
  exact hn hmem

end StateForest
end RandomThresholds.WitnessForest
