module

public import TopComb.Planar.Minors
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

/-!
# Minors by deletion and contraction of edges

* `TopComb.IsEdgeMinor H G`: the simple graph `H` is obtained from `G`, up to isomorphism, by a
  finite sequence of deletions and contractions of edges. After a contraction parallel edges are
  merged (`TopComb.contractEdge`).
* `TopComb.isMinorOf_iff_isEdgeMinor`: for a finite connected graph `G` and a graph `H` with at
  least one vertex this is the minor relation by branch sets, `TopComb.IsMinorOf H G`.

**Proof.** Let the branch sets be the fibres of a map from the set of all vertices of `G`
(`TopComb.IsMinorOf.exists_surjective`). If a fibre has two vertices, it contains an edge, and this
edge is contracted. If the map is bijective, `H` is isomorphic to a subgraph with all vertices, and
the remaining edges are deleted.
-/

open Set

namespace TopComb

universe u

/-- The simple graph `H` arises from `G`, up to isomorphism, by a finite sequence of **deletions and
contractions of edges**, where parallel edges are merged. -/
inductive IsEdgeMinor : ∀ {W V : Type u}, SimpleGraph W → SimpleGraph V → Prop
  /-- An isomorphic graph is obtained by the empty sequence. -/
  | of_iso {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) : IsEdgeMinor H G
  /-- The first operation deletes the edge `u v`. -/
  | deleteEdge {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V} {u v : V} (h : G.Adj u v)
      (hH : IsEdgeMinor H (G.deleteEdges {s(u, v)})) : IsEdgeMinor H G
  /-- The first operation contracts the edge `u v`. -/
  | contractEdge {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V} {u v : V} (h : G.Adj u v)
      (hH : IsEdgeMinor H (contractEdge G u v)) : IsEdgeMinor H G

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph obtained by deletions and contractions is a minor. -/
theorem IsEdgeMinor.isMinorOf (h : IsEdgeMinor H G) : IsMinorOf H G := by
  induction h with
  | of_iso e => exact isMinorOf_of_iso e
  | deleteEdge _ _ ih => exact ih.trans (isMinorOf_of_le (SimpleGraph.deleteEdges_le _))
  | contractEdge h _ ih => exact ih.trans (isMinorOf_contractEdge h)

/-- A graph isomorphic to a subgraph with the same vertices is obtained by deletions of edges. -/
theorem isEdgeMinor_of_le [Finite V] {G' : SimpleGraph V} (hle : G' ≤ G) (e : H ≃g G') :
    IsEdgeMinor H G := by
  induction hn : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases h : G' = G
    · exact h ▸ .of_iso e
    · obtain ⟨a, b, hab, hab'⟩ : ∃ a b, G.Adj a b ∧ ¬ G'.Adj a b := by
        by_contra! h'
        exact h (le_antisymm hle fun a b => h' a b)
      refine .deleteEdge hab (ih _ ?_ (fun c d hcd => ?_) rfl)
      · rw [← hn, SimpleGraph.edgeSet_deleteEdges]
        exact ncard_sdiff_singleton_lt_of_mem (G.mem_edgeSet.2 hab) (toFinite _)
      · refine SimpleGraph.deleteEdges_adj.2 ⟨hle hcd, fun h' => hab' ?_⟩
        rw [← G'.mem_edgeSet, ← mem_singleton_iff.1 h']
        exact G'.mem_edgeSet.2 hcd

/-- Contraction of the edge `u v` keeps a set connected that contains both ends or none. -/
theorem connected_induce_contractEdge {u v : V} (huv : G.Adj u v) {B : Set V}
    (hB : (G.induce B).Connected) (h : u ∈ B ↔ v ∈ B) :
    ((contractEdge G u v).induce (Subtype.val ⁻¹' B)).Connected := by
  obtain ⟨⟨z, hz⟩, hB⟩ := connected_induce_iff.1 hB
  refine connected_induce_iff.2 ⟨?_, fun x hx S hxS hS => ?_⟩
  · by_cases hzv : z = v
    · exact ⟨⟨u, huv.ne⟩, h.2 (hzv ▸ hz)⟩
    · exact ⟨⟨z, hzv⟩, hz⟩
  · let T : Set V := {y | (∃ hy : y ≠ v, (⟨y, hy⟩ : {x // x ≠ v}) ∈ S) ∨
      (y = v ∧ (⟨u, huv.ne⟩ : {x // x ≠ v}) ∈ S)}
    have hT : B ⊆ T := by
      refine hB x hx T (Or.inl ⟨x.2, hxS⟩) fun a ha haT b hb hab => ?_
      rcases haT with ⟨hav, haS⟩ | ⟨rfl, huS⟩
      · by_cases hbv : b = v
        · subst hbv
          refine Or.inr ⟨rfl, ?_⟩
          by_cases hau : a = u
          · subst hau
            exact haS
          · exact hS _ ha haS _ (h.2 hb) ⟨fun h => hau (congrArg Subtype.val h),
              Or.inr (Or.inr ⟨rfl, hab⟩)⟩
        · exact Or.inl ⟨hbv, hS _ ha haS _ hb
            ⟨fun h => hab.ne (congrArg Subtype.val h), Or.inl hab⟩⟩
      · refine Or.inl ⟨hab.ne', ?_⟩
        by_cases hbu : b = u
        · subst hbu
          exact huS
        · exact hS _ (h.2 ha) huS _ hb ⟨fun h => hbu (congrArg Subtype.val h).symm,
            Or.inr (Or.inl ⟨rfl, hab⟩)⟩
    intro y hy
    rcases hT hy with ⟨_, h⟩ | ⟨h, -⟩
    exacts [h, (y.2 h).elim]

/-- **Minors by operations.** A graph with at least one vertex is a minor of a finite connected
graph `G` if and only if it is obtained from `G` by deletions and contractions of edges. -/
theorem isMinorOf_iff_isEdgeMinor [Finite V] [Nonempty W] (hG : G.Connected) :
    IsMinorOf H G ↔ IsEdgeMinor H G := by
  refine ⟨fun h => ?_, IsEdgeMinor.isMinorOf⟩
  obtain ⟨φ, hφs, hφc, hφe⟩ := h.exists_surjective hG
  clear h
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    by_cases hφi : Function.Injective φ
    · let e : V ≃ W := Equiv.ofBijective φ ⟨hφi, hφs⟩
      refine isEdgeMinor_of_le (G' := H.comap e) (fun a b hab => ?_)
        (SimpleGraph.Iso.comap e H).symm
      obtain ⟨v, v', hv, hv', h⟩ := hφe _ _ hab
      rwa [← hφi hv, ← hφi hv']
    · obtain ⟨x, y, hxy, hne⟩ : ∃ x y, φ x = φ y ∧ x ≠ y := by
        simpa [Function.Injective] using hφi
      obtain ⟨v, hv, hxv⟩ : ∃ v, φ v = φ x ∧ G.Adj x v := by
        by_contra! h
        refine hne ((connected_induce_iff.1 (hφc (φ x))).2 x rfl {x} rfl ?_ hxy.symm).symm
        rintro u - rfl v hv huv
        exact (h v hv huv).elim
      have hcard : Nat.card {z // z ≠ v} < n := by
        rw [← hn]
        exact Finite.card_subtype_lt (x := v) (by simp)
      refine .contractEdge hxv (ih _ hcard (G := contractEdge G x v) ?_ (fun z => φ z.1) ?_
        (fun w => ?_) (fun w w' hw => ?_) rfl)
      · have h := connected_induce_contractEdge hxv (G.induceUnivIso.connected_iff.2 hG)
          (iff_of_true (mem_univ x) (mem_univ v))
        exact (contractEdge G x v).induceUnivIso.connected_iff.1 h
      · intro w
        obtain ⟨z, rfl⟩ := hφs w
        by_cases hz : z = v
        · exact ⟨⟨x, hxv.ne⟩, hv.symm.trans (congrArg φ hz.symm)⟩
        · exact ⟨⟨z, hz⟩, rfl⟩
      · exact connected_induce_contractEdge hxv (hφc w)
          ⟨fun h => hv.trans h, fun h => hv.symm.trans h⟩
      · obtain ⟨a, b, rfl, rfl, hab⟩ := hφe _ _ hw
        have hne : φ a ≠ φ b := hw.ne
        by_cases ha : a = v
        · subst ha
          have hb : b ≠ a := hab.ne'
          exact ⟨⟨x, hxv.ne⟩, ⟨b, hb⟩, hv.symm, rfl,
            fun h => hne (hv.trans (congrArg φ (congrArg Subtype.val h))),
            Or.inr (Or.inl ⟨rfl, hab⟩)⟩
        · by_cases hb : b = v
          · subst hb
            exact ⟨⟨a, ha⟩, ⟨x, hxv.ne⟩, rfl, hv.symm,
              fun h => hne ((congrArg φ (congrArg Subtype.val h)).trans hv.symm),
              Or.inr (Or.inr ⟨rfl, hab⟩)⟩
          · exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl, rfl, fun h => hab.ne (congrArg Subtype.val h), Or.inl hab⟩

end TopComb
