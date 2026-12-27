module

public import TopComb.Shelling.SimplicialCells
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Shellings of points and of graphs

* `TopComb.CellShelling.isShelling_of_covBy_bot`: a complex whose maximal cells are points is
  shellable, and every order of the points is a shelling.
* `TopComb.CellShelling.graphFaces G`: the faces of a graph as a simplicial complex: the empty set,
  the vertices and the edges.
* `TopComb.CellShelling.isShelling_graphFaces_iff`: an order of the edges of a graph without
  isolated vertices is a shelling if and only if every edge except the first one meets a preceding
  edge.
* `TopComb.CellShelling.isShelling_graphFaces_iff_prefix`: equivalently, the edges of every initial
  part form a connected graph.
* `TopComb.CellShelling.isShellable_graphFaces_iff_connected`: **a graph with an edge and without
  isolated vertices is shellable if and only if it is connected** (G. M. Ziegler, *Lectures on
  Polytopes*, Example 8.2(i)).

Definition `TopComb.CellShelling.IsShelling` does not ask for a pure complex, so isolated vertices
must be excluded: an edge together with an isolated vertex has a shelling in this sense.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 8.1.
-/

@[expose] public section

open Set

namespace TopComb.CellShelling

/-- A condition on all splittings of a list that is extended by one element. -/
theorem forall_append_singleton_iff {α : Type*} {l : List α} {b : α} {p : List α → α → Prop} :
    (∀ u a w, l ++ [b] = u ++ a :: w → p u a) ↔ (∀ u a w, l = u ++ a :: w → p u a) ∧ p l b := by
  constructor
  · exact fun h => ⟨fun u a w he => h u a (w ++ [b]) (by simp [he]), h l b [] rfl⟩
  · rintro ⟨h1, h2⟩ u a w he
    rcases List.eq_nil_or_concat w with rfl | ⟨w, c, rfl⟩
    · obtain ⟨rfl, h⟩ := List.append_inj' he rfl
      obtain rfl : b = a := by simpa using h
      exact h2
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at he
      exact h1 u a w (List.append_inj' he rfl).1

/-- **Points.** If the maximal cells of a complex are points, then every order of them is a
shelling. -/
theorem isShelling_of_covBy_bot {P : Type*} [PartialOrder P] [OrderBot P] {K : Set P} {l : List P}
    (hnd : l.Nodup) (hmem : ∀ a, a ∈ l ↔ Maximal (· ∈ K) a) (hl : ∀ a ∈ l, ⊥ ⋖ a) :
    IsShelling K l := by
  have hIio : ∀ a ∈ l, Iio a = {⊥} := fun a ha => Subset.antisymm
    (fun c hc => ((hl a ha).eq_or_eq bot_le (le_of_lt hc)).resolve_right (ne_of_lt hc))
    (singleton_subset_iff.2 (hl a ha).lt)
  have hbot : IsShelling ({⊥} : Set P) [⊥] := by
    refine .intro (fun _ => []) (List.nodup_singleton _) (fun a => ?_) (fun a ha => ?_) ?_
    · rw [List.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨rfl, fun _ _ _ => bot_le.trans' (by simp_all)⟩, fun h => h.1⟩
    · obtain rfl : a = ⊥ := ha.1
      rw [Iio_bot]
      exact .intro (fun _ => []) List.nodup_nil (by simp [Maximal]) (by simp [Maximal]) (by simp)
    · intro u a w he
      obtain rfl : a = ⊥ := by
        have : a ∈ [(⊥ : P)] := he ▸ by simp
        simpa using this
      exact ⟨[], [], rfl, by simp⟩
  refine .intro (fun _ => [⊥]) hnd hmem (fun a ha => ?_) fun u a w he => ?_
  · rwa [hIio a ((hmem a).2 ha)]
  · rw [hIio a (by simp [he])]
    rcases u with _ | ⟨b, u⟩
    · exact ⟨[], [⊥], rfl, by simp⟩
    · refine ⟨[⊥], [], rfl, ?_⟩
      ext c
      simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, List.mem_singleton,
        exists_eq_left, le_bot_iff, and_iff_left_iff_imp]
      rintro rfl
      exact ⟨b, by simp, bot_le⟩

variable {W : Type*} {G : SimpleGraph W} {l : List (Finset W)}

/-- The faces of a graph as a simplicial complex: the empty set, the vertices and the edges. -/
def graphFaces (G : SimpleGraph W) : Set (Finset W) := {τ | τ.card ≤ 2 ∧ G.IsClique (τ : Set W)}

theorem isLowerSet_graphFaces : IsLowerSet (graphFaces G) := fun _ _ h ⟨h1, h2⟩ =>
  ⟨(Finset.card_le_card h).trans h1, h2.subset (Finset.coe_subset.2 h)⟩

variable [DecidableEq W]

/-- In a graph without isolated vertices the maximal faces are the edges. -/
theorem maximal_graphFaces_iff [Nonempty W] (hG : ∀ v, ∃ w, G.Adj v w) {a : Finset W} :
    Maximal (· ∈ graphFaces G) a ↔ ∃ v w, G.Adj v w ∧ a = {v, w} := by
  have hpair : ∀ {v w}, G.Adj v w → ({v, w} : Finset W) ∈ graphFaces G := fun {v w} h =>
    ⟨Finset.card_le_two, by simpa using fun _ => h⟩
  constructor
  · rintro ⟨⟨h2, hcl⟩, hmax⟩
    have key : ∀ v, a ⊆ {v} → False := fun v hv => by
      obtain ⟨w, hw⟩ := hG v
      have h1 := hmax (hpair hw) (hv.trans (by simp))
      have h3 := h1.trans hv
      have : w = v := by simpa using h3 (by simp : w ∈ ({v, w} : Finset W))
      exact hw.ne this.symm
    obtain h0 | h1 | h2 : a.card = 0 ∨ a.card = 1 ∨ a.card = 2 := by omega
    · rw [Finset.card_eq_zero] at h0
      exact (key (Classical.arbitrary W) (h0 ▸ Finset.empty_subset _)).elim
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      exact (key v subset_rfl).elim
    · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 h2
      exact ⟨v, w, hcl (by simp) (by simp) hvw, rfl⟩
  · rintro ⟨v, w, h, rfl⟩
    refine ⟨hpair h, fun b hb hle => ?_⟩
    exact (Finset.eq_of_subset_of_card_le hle (by rw [Finset.card_pair h.ne]; exact hb.1)).ge

/-- **Shellings of graphs.** An order of the edges of a graph without isolated vertices is a
shelling if and only if every edge except the first one meets a preceding edge. -/
theorem isShelling_graphFaces_iff [Nonempty W] (hG : ∀ v, ∃ w, G.Adj v w) :
    IsShelling (graphFaces G) l ↔ l.Nodup ∧ (∀ a, a ∈ l ↔ ∃ v w, G.Adj v w ∧ a = {v, w}) ∧
      ∀ u a w, l = u ++ a :: w → u ≠ [] → ∃ x ∈ a, ∃ b ∈ u, x ∈ b := by
  rw [isShelling_iff_forall_exists finite_Iic_finset fun a _ => hasCommonFacets_finset a]
  simp only [maximal_graphFaces_iff hG]
  refine and_congr_right fun hnd => and_congr_right fun hmem => forall_congr' fun u =>
    forall_congr' fun a => forall_congr' fun w => forall_congr' fun he => ?_
  obtain ⟨v, v', hvv, rfl⟩ := (hmem a).1 (by simp [he])
  have hcov : ∀ x ∈ ({v, v'} : Finset W), {x} ⋖ ({v, v'} : Finset W) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.covBy_iff_exists_insert.2 ⟨v', by simpa using hvv.ne', Finset.pair_comm _ _⟩
    · rw [Finset.mem_singleton.1 hx]
      exact Finset.covBy_iff_exists_insert.2 ⟨v, by simpa using hvv.ne, rfl⟩
  constructor
  · intro h hu
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hu
    obtain ⟨c, hc, -, b', hb', hcb⟩ := h b hb ∅ (Finset.empty_ssubset.2 (by simp))
      (Finset.empty_subset _)
    have h1 := Finset.covBy_iff_card_sdiff_eq_one.1 hc
    have h2 : c.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp [Finset.card_pair hvv.ne] at h1
    obtain ⟨x, hx⟩ := h2
    exact ⟨x, hc.le hx, b', hb', hcb hx⟩
  · intro h b hb y hya hyb
    rcases y.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨x, hx, b', hb', hxb⟩ := h (List.ne_nil_of_mem hb)
      exact ⟨{x}, hcov x hx, Finset.empty_subset _, b', hb', Finset.singleton_subset_iff.2 hxb⟩
    · have hx' := hcov x (hya.le hx)
      have h1 : ({x} : Finset W) = y :=
        ((hx'.eq_or_eq (Finset.singleton_subset_iff.2 hx) hya.le).resolve_right hya.ne).symm
      exact ⟨{x}, hx', h1.ge, b, hb, h1.le.trans hyb⟩

/-- The graph formed by the edges of a list. -/
def edgeListGraph (u : List (Finset W)) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ a ∈ u, x ∈ a ∧ y ∈ a
  symm := ⟨fun _ _ ⟨h, a, ha, hx, hy⟩ => ⟨h.symm, a, ha, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [DecidableEq W] in
theorem edgeListGraph_mono {u u' : List (Finset W)} (h : u ⊆ u') :
    edgeListGraph u ≤ edgeListGraph u' := fun _ _ ⟨hne, a, ha, hx⟩ => ⟨hne, a, h ha, hx⟩

omit [DecidableEq W] in
/-- A set of vertices that contains the neighbors of its elements contains everything that can be
reached from it. -/
theorem mem_of_reachable {H : SimpleGraph W} {S : Set W} (hS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S)
    {x y : W} (h : H.Reachable x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hS _ hx _ hadj)

omit [DecidableEq W] in
/-- Every edge of the list except the first one meets a preceding edge if and only if the edges of
every initial part form a connected graph. -/
theorem forall_exists_mem_iff_reachable (hne : ∀ a ∈ l, a.Nonempty) :
    (∀ u a w, l = u ++ a :: w → u ≠ [] → ∃ x ∈ a, ∃ b ∈ u, x ∈ b) ↔
      ∀ u w, l = u ++ w → ∀ x y, (∃ a ∈ u, x ∈ a) → (∃ b ∈ u, y ∈ b) →
        (edgeListGraph u).Reachable x y := by
  constructor
  · intro h u
    induction u using List.reverseRecOn with
    | nil => simp
    | append_singleton u a ih =>
      intro w he
      have hsub : edgeListGraph u ≤ edgeListGraph (u ++ [a]) :=
        edgeListGraph_mono (List.subset_append_left _ _)
      have ih' : ∀ x y, (∃ a ∈ u, x ∈ a) → (∃ b ∈ u, y ∈ b) →
          (edgeListGraph (u ++ [a])).Reachable x y :=
        fun x y hx hy => (ih (a :: w) (by simp [he]) x y hx hy).mono hsub
      have ha : ∀ x ∈ a, ∀ y ∈ a, (edgeListGraph (u ++ [a])).Reachable x y := fun x hx y hy => by
        by_cases hxy : x = y
        · rw [hxy]
        · exact SimpleGraph.Adj.reachable ⟨hxy, a, by simp, hx, hy⟩
      have key : ∀ x ∈ a, ∀ y, (∃ b ∈ u, y ∈ b) → (edgeListGraph (u ++ [a])).Reachable x y := by
        rintro x hx y ⟨b, hb, hy⟩
        obtain ⟨z, hz, c, hc, hzc⟩ := h u a w (by simp [he]) (List.ne_nil_of_mem hb)
        exact (ha x hx z hz).trans (ih' z y ⟨c, hc, hzc⟩ ⟨b, hb, hy⟩)
      rintro x y ⟨b, hb, hx⟩ ⟨c, hc, hy⟩
      rw [List.mem_append, List.mem_singleton] at hb hc
      rcases hb with hb | rfl <;> rcases hc with hc | rfl
      · exact ih' x y ⟨b, hb, hx⟩ ⟨c, hc, hy⟩
      · exact (key y hy x ⟨b, hb, hx⟩).symm
      · exact key x hx y ⟨c, hc, hy⟩
      · exact ha x hx y hy
  · intro h u a w he hu
    by_contra! hcon
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hu
    obtain ⟨x, hx⟩ := hne b (by simp [he, hb])
    obtain ⟨y, hy⟩ := hne a (by simp [he])
    have h1 := h (u ++ [a]) w (by simp [he]) x y ⟨b, by simp [hb], hx⟩ ⟨a, by simp, hy⟩
    obtain ⟨c, hc, hyc⟩ := mem_of_reachable (S := {z | ∃ c ∈ u, z ∈ c}) (fun z hz z' hzz => by
      obtain ⟨-, d, hd, hzd, hzd'⟩ := hzz
      rw [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact ⟨d, hd, hzd'⟩
      · obtain ⟨c, hc, hzc⟩ := hz
        exact (hcon z hzd c hc hzc).elim) h1 ⟨b, hb, hx⟩
    exact hcon y hy c hc hyc

/-- **Shellings of graphs, second form.** An order of the edges of a graph without isolated vertices
is a shelling if and only if the edges of every initial part form a connected graph. -/
theorem isShelling_graphFaces_iff_prefix [Nonempty W] (hG : ∀ v, ∃ w, G.Adj v w) :
    IsShelling (graphFaces G) l ↔ l.Nodup ∧ (∀ a, a ∈ l ↔ ∃ v w, G.Adj v w ∧ a = {v, w}) ∧
      ∀ u w, l = u ++ w → ∀ x y, (∃ a ∈ u, x ∈ a) → (∃ b ∈ u, y ∈ b) →
        (edgeListGraph u).Reachable x y := by
  rw [isShelling_graphFaces_iff hG]
  refine and_congr_right fun _ => and_congr_right fun hmem =>
    forall_exists_mem_iff_reachable fun a ha => ?_
  obtain ⟨v, w, -, rfl⟩ := (hmem a).1 ha
  exact Finset.insert_nonempty _ _

/-- In a connected graph every list of edges in which each edge except the first one meets a
preceding edge can be continued to such a list of all edges. In particular connected graphs are
extendably shellable. -/
theorem exists_append_edges [Finite W] (hG : G.Connected) (hnd : l.Nodup)
    (hl : ∀ a ∈ l, ∃ v w, G.Adj v w ∧ a = {v, w})
    (h : ∀ u a w, l = u ++ a :: w → u ≠ [] → ∃ x ∈ a, ∃ b ∈ u, x ∈ b) :
    ∃ l', (l ++ l').Nodup ∧ (∀ a, a ∈ l ++ l' ↔ ∃ v w, G.Adj v w ∧ a = {v, w}) ∧
      ∀ u a w, l ++ l' = u ++ a :: w → u ≠ [] → ∃ x ∈ a, ∃ b ∈ u, x ∈ b := by
  let S : Set (Finset W) := {a | ∃ v w, G.Adj v w ∧ a = {v, w}}
  have hS : S.Finite := toFinite S
  induction hn : (S \ {a | a ∈ l}).ncard using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hall : ∀ a ∈ S, a ∈ l
    · exact ⟨[], by simpa using hnd, fun a => by simpa using ⟨hl a, hall a⟩, by simpa using h⟩
    push Not at hall
    -- there is an edge outside of the list that meets an edge of the list, if there is one
    obtain ⟨a, ha, hal, hmeet⟩ : ∃ a ∈ S, a ∉ l ∧ (l ≠ [] → ∃ x ∈ a, ∃ b ∈ l, x ∈ b) := by
      obtain ⟨a, ha, hal⟩ := hall
      by_contra! hcon
      have hl0 := (hcon a ha hal).1
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l hl0
      obtain ⟨v, w, -, rfl⟩ := hl b hb
      have hall' : ∀ y, y ∈ {z | ∃ c ∈ l, z ∈ c} := fun y =>
        mem_of_reachable (fun z hz z' hzz => by
          by_contra hz'
          have h1 : ({z, z'} : Finset W) ∉ l := fun h1 => hz' ⟨_, h1, by simp⟩
          obtain ⟨c, hc, hzc⟩ := hz
          exact (hcon {z, z'} ⟨z, z', hzz, rfl⟩ h1).2 z (by simp) c hc hzc)
          (hG.preconnected v y) ⟨_, hb, by simp⟩
      obtain ⟨x, y, hxy, rfl⟩ := ha
      obtain ⟨c, hc, hxc⟩ := hall' x
      exact (hcon {x, y} ⟨x, y, hxy, rfl⟩ hal).2 x (by simp) c hc hxc
    have hlt : (S \ {b | b ∈ l ++ [a]}).ncard < n := by
      rw [← hn]
      refine ncard_lt_ncard ⟨fun b hb => ⟨hb.1, fun h' => hb.2 (List.mem_append_left _ h')⟩,
        fun h' => ?_⟩ (hS.subset sdiff_subset)
      exact (h' ⟨ha, hal⟩).2 (by simp)
    obtain ⟨l', h1, h2, h3⟩ := ih _ hlt (l := l ++ [a])
      (List.nodup_append.2 ⟨hnd, List.nodup_singleton a, by
        rintro b hb c hc rfl
        exact hal (List.mem_singleton.1 hc ▸ hb)⟩)
      (fun b hb => by
        rcases List.mem_append.1 hb with hb | hb
        · exact hl b hb
        · exact List.mem_singleton.1 hb ▸ ha)
      (forall_append_singleton_iff.2 ⟨h, hmeet⟩) rfl
    rw [List.append_assoc] at h1 h3
    exact ⟨[a] ++ l', h1, fun b => by rw [← List.append_assoc]; exact h2 b, h3⟩

/-- **Shellable graphs are the connected graphs** (G. M. Ziegler, *Lectures on Polytopes*, Example
8.2(i)), for finite graphs without isolated vertices. -/
theorem isShellable_graphFaces_iff_connected [Finite W] [Nonempty W] (hG : ∀ v, ∃ w, G.Adj v w) :
    IsShellable (graphFaces G) ↔ G.Connected := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨-, hmem, h⟩ := (isShelling_graphFaces_iff_prefix hG).1 hl
    have hle : edgeListGraph l ≤ G := by
      rintro x y ⟨hxy, a, ha, hx, hy⟩
      obtain ⟨v, w, hvw, rfl⟩ := (hmem a).1 ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [(hxy rfl).elim, hvw, hvw.symm, (hxy rfl).elim]
    have hx : ∀ x, ∃ a ∈ l, x ∈ a := fun x => by
      obtain ⟨y, hy⟩ := hG x
      exact ⟨{x, y}, (hmem _).2 ⟨x, y, hy, rfl⟩, by simp⟩
    exact (SimpleGraph.connected_iff _).2
      ⟨fun x y => (h l [] (by simp) x y (hx x) (hx y)).mono hle, inferInstance⟩
  · intro hc
    obtain ⟨l, h1, h2, h3⟩ := exists_append_edges (l := []) hc List.nodup_nil (by simp) (by simp)
    exact ⟨l, (isShelling_graphFaces_iff hG).2 ⟨h1, h2, h3⟩⟩

/-- **Pure and shellable graphs.** A finite graph with an edge is connected if and only if its
complex is shellable and pure of dimension one, that is, all maximal faces are edges. -/
theorem isShellable_and_pure_iff_connected [Finite W] (hG : ∃ v w, G.Adj v w) :
    (IsShellable (graphFaces G) ∧ ∀ a, Maximal (· ∈ graphFaces G) a → a.card = 2) ↔
      G.Connected := by
  have : Nonempty W := ⟨hG.choose⟩
  have key : (∀ a, Maximal (· ∈ graphFaces G) a → a.card = 2) ↔ ∀ v, ∃ w, G.Adj v w := by
    constructor
    · intro h v
      by_contra! hv
      have h1 := h {v} ⟨⟨by simp, by simp⟩, fun b hb hle x hx => by
        by_contra hxv
        rw [Finset.mem_singleton] at hxv
        exact hv x (hb.2 (hle (by simp)) hx (Ne.symm hxv))⟩
      simp at h1
    · intro h a ha
      obtain ⟨v, w, hvw, rfl⟩ := (maximal_graphFaces_iff h).1 ha
      exact Finset.card_pair hvw.ne
  rw [key]
  constructor
  · exact fun ⟨h1, h2⟩ => (isShellable_graphFaces_iff_connected h2).1 h1
  · intro h
    have h2 : ∀ v, ∃ w, G.Adj v w := fun v => by
      obtain ⟨x, y, hxy⟩ := hG
      have : Nontrivial W := ⟨x, y, hxy.ne⟩
      exact h.preconnected.exists_adj_of_nontrivial v
    exact ⟨(isShellable_graphFaces_iff_connected h2).2 h, h2⟩

end TopComb.CellShelling
