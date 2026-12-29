module

public import TopComb.FlagObstructions.Independence

/-!
# Independent domination, adding vertices to a clique and twin vertices

Applications of the link and shedding criteria from R. Woodroofe,
*Vertex decomposable graphs and obstructions to shellability*, arXiv:0810.0311, §§5–6.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex
open TopComb.ShellabilityObstructions TopComb.IndCx

namespace TopComb.FlagObstructions

variable {V : Type} {G : SimpleGraph V} {A : Finset V} {x y v : V}

/-- The independent domination number `i(G)` of arXiv:0810.0311, §5.2, for the induced
graph on `A`. Its value for the empty graph is zero. -/
noncomputable def minMaximalSize (G : SimpleGraph V) (A : Finset V) : ℕ :=
  sInf {n : ℕ | ∃ s, Maximal (· ∈ indPre G A) s ∧ #s = n}

variable [DecidableEq V] {R : Type*} [CommRing R]

/-- Corollary 19 of arXiv:0810.0311. A sequentially Cohen–Macaulay independence complex
has vanishing reduced homology in dimensions below the independent domination number
minus one. -/
theorem Sequential.independent_domination (h : Sequential R (indPre G A)) :
    IsAcyclicBelow R (indPre G A) (minMaximalSize G A) := by
  let K := indPre G A
  let n := minMaximalSize G A
  have hface (s : Finset V) (hs : s ∈ K) (hc : #s ≤ n) : s ∈ layer K n := by
    have hf := finite_faces_indPre (H := G) A
    obtain ⟨t,hst,ht⟩ := hf.exists_le_maximal (show s ∈ (indPre G A).faces from hs)
    have hnt : n ≤ #t := Nat.sInf_le ⟨t,ht,rfl⟩
    obtain ⟨u,hsu,hut,hu⟩ := exists_subsuperset_card_eq hst hc hnt
    exact ⟨face_nonempty hs,u,mem_of_subset ht.1 hut ((face_nonempty hs).mono hsu),hu,hsu⟩
  by_cases hn : n = 0
  · change IsAcyclicBelow R K n
    rw [hn]
    exact isAcyclicBelow_zero
  apply (isAcyclicBelow_congr (L := layer K n) (fun s hs =>
    ⟨fun e => hface s e hs,fun e => layer_le K n e⟩)).mpr
  have hx : ∃ s ∈ layer K n, #s = n := by
    have hex : {m : ℕ | ∃ t, Maximal (· ∈ K) t ∧ #t = m}.Nonempty := by
      by_contra hem
      exact hn (by unfold n minMaximalSize; rw [Set.not_nonempty_iff_eq_empty.mp hem]; simp)
    obtain ⟨t,ht,hc⟩ := Nat.sInf_mem hex
    exact ⟨t,hface t ht.1 hc.le,hc⟩
  obtain ⟨s,hs,hc⟩ := hx
  exact (h n).isAcyclicBelowDim s hs |>.mono hc.ge

/-- Properties inherited by the graph obtained by removing a closed neighborhood,
as used in Propositions 22 and 23 of arXiv:0810.0311. -/
theorem inherit_remaining (hv : v ∈ A) :
    (IsNonpureShellable (indPre G A) → IsNonpureShellable (indPre G (remaining G A v))) ∧
    (Sequential R (indPre G A) → Sequential R (indPre G (remaining G A v))) := by
  rw [← link_vertex G hv]
  exact ⟨fun h => h.link_singleton v,fun h => h.link_vertex v⟩

omit [DecidableEq V] in
/-- A neighbor of a simplicial vertex is shedding, including the clique-starring
construction in Corollary 7(1) and Proposition 22 of arXiv:0810.0311. -/
theorem sheds_of_clique (hv : v ∈ A) (hy : y ∈ A) (h : G.Adj v y)
    (hc : G.IsClique {u | u ∈ A ∧ G.Adj v u}) : Sheds G A y :=
  sheds_of_neighborhood hv h.symm fun _ hz e => or_iff_not_imp_left.mpr fun hn =>
    hc ⟨hy,h⟩ ⟨hz,e⟩ (Ne.symm hn)

omit [DecidableEq V] in
/-- Proposition 23 of arXiv:0810.0311. The two disjoint sets of neighbors in the original
clique have complete cross adjacency. -/
theorem sheds_of_split_clique (hx : x ∈ A) (hy : y ∈ A) (hxv : G.Adj v x)
    (hyv : G.Adj v y)
    (hc : ∀ a ∈ remaining G A v, G.Adj x a → ∀ b ∈ remaining G A v, G.Adj y b → G.Adj a b) :
    Sheds G A v := by
  intro s hs hi
  by_cases h : ∀ a ∈ s, ¬ G.Adj x a
  · exact ⟨x,hx,hxv,h⟩
  push Not at h
  obtain ⟨a,ha,e⟩ := h
  exact ⟨y,hy,hyv,fun b hb f => hi a ha b hb (hc _ (hs ha) e _ (hs hb) f)⟩

omit [DecidableEq V] in
/-- Proposition 24 of arXiv:0810.0311, with true twins specified by agreement away from
their common edge. -/
theorem sheds_twins (hx : x ∈ A) (hy : y ∈ A) (h : G.Adj x y)
    (he : ∀ z ∈ A, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) :
    Sheds G A x ∧ Sheds G A y := by
  refine ⟨sheds_of_neighborhood hy h ?_,sheds_of_neighborhood hx h.symm ?_⟩
  · exact fun z hz e => or_iff_not_imp_left.mpr fun hn => (he z hz hn e.ne').mpr e
  · exact fun z hz e => or_iff_not_imp_left.mpr fun hn => (he z hz e.ne' hn).mp e

/-- Corollary 7(2) of arXiv:0810.0311. -/
theorem chordal_conclusions (R : Type*) [CommRing R] (h : MonomialIdeals.IsChordal G)
    (A : Finset V) : Decomposable G A ∧ IsNonpureShellable (indPre G A) ∧
      Sequential R (indPre G A) :=
  Allowed.conclusions R (fun n hn f _ => (h n hn).false f |>.elim)

/-- Proposition 22 of arXiv:0810.0311. A vertex `v` is added to a clique `K`. Removing
the closed neighborhood of `v` leaves the original graph with `K` deleted. -/
theorem star_clique (R : Type*) [CommRing R] {K : Finset V} (hv : v ∉ A)
    (hvK : K ⊆ A) (hc : G.IsClique (K : Set V))
    (he : ∀ z ∈ A, G.Adj v z ↔ z ∈ K) :
    (∀ z ∈ K, Sheds G (insert v A) z) ∧
    (IsNonpureShellable (indPre G (insert v A)) → IsNonpureShellable (indPre G (A \ K))) ∧
    (Sequential R (indPre G (insert v A)) → Sequential R (indPre G (A \ K))) := by
  have hm (x) (hx : x ∈ insert v A) (h : G.Adj v x) : x ∈ K :=
    (he x ((mem_insert.mp hx).resolve_left h.ne')).mp h
  have hh : remaining G (insert v A) v = A \ K := by
    ext x
    rw [mem_remaining,mem_sdiff]
    exact ⟨fun h => ⟨(mem_insert.mp h.1).resolve_left h.2.1,
      fun e => h.2.symm.2 ((he _ (hvK e)).mpr e)⟩,fun h =>
      ⟨mem_insert_of_mem h.1,fun e => hv (e ▸ h.1),fun e => h.2 ((he _ h.1).mp e.symm)⟩⟩
  rw [← hh]
  refine ⟨fun z hz => sheds_of_clique (mem_insert_self _ _) (mem_insert_of_mem (hvK hz))
    ((he _ (hvK hz)).mpr hz) ?_,inherit_remaining (mem_insert_self _ _)⟩
  intro x hx y hy hne
  exact hc (hm _ hx.1 hx.2) (hm _ hy.1 hy.2) hne

/-- Proposition 23 of arXiv:0810.0311. The middle vertex `v` has just the neighbors `x,y`.
Their neighbors in the original graph form disjoint parts of one clique. -/
theorem split_clique (R : Type*) [CommRing R] {K L : Finset V}
    (hv : v ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hxv : G.Adj v x) (hyv : G.Adj v y)
    (hv' : ∀ z ∈ A, G.Adj v z → z = x ∨ z = y) (hd : Disjoint K L)
    (hc : G.IsClique (↑(K ∪ L) : Set V))
    (hx' : ∀ z ∈ A, z ≠ v → G.Adj x z → z ∈ K)
    (hy' : ∀ z ∈ A, z ≠ v → G.Adj y z → z ∈ L) :
    Sheds G A v ∧
    (IsNonpureShellable (indPre G A) → IsNonpureShellable (indPre G (A \ {x,y,v}))) ∧
    (Sequential R (indPre G A) → Sequential R (indPre G (A \ {x,y,v}))) := by
  have he : remaining G A v = A \ {x,y,v} := by
    ext z
    rw [mem_remaining,mem_sdiff,mem_insert,mem_insert,mem_singleton]
    refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,fun e => h.2 (.inr (.inr e)),
      fun e => h.2 ((hv' z h.1 e.symm).imp id Or.inl)⟩⟩
    rintro (rfl|rfl|e)
    · exact h.2.symm.2 hxv
    · exact h.2.symm.2 hyv
    exact h.2.1 e
  rw [← he]
  refine ⟨sheds_of_split_clique hx hy hxv hyv ?_,inherit_remaining hv⟩
  intro a ha e b hb f
  obtain ⟨ha,hav,-⟩ := mem_remaining.mp ha
  obtain ⟨hb,hbv,-⟩ := mem_remaining.mp hb
  have hak := hx' a ha hav e
  have hbl := hy' b hb hbv f
  exact hc (mem_union_left _ hak) (mem_union_right _ hbl)
    (fun eq => disjoint_left.mp hd hak (eq.symm ▸ hbl))

end TopComb.FlagObstructions
