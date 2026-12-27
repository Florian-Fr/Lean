module

public import TopComb.Shelling.GraphShellings

/-!
# Connected sets and the removal of a vertex

Let `r` be a symmetric relation. A set `M` is *linked* if it is not the union of two nonempty parts
without a related pair; for the adjacency relation of a graph this means that the subgraph on `M` is
connected or empty.

* `TopComb.CellShelling.IsLinked r M`: the definition;
  `TopComb.CellShelling.isLinked_of_preconnected`: connected induced subgraphs.
* `TopComb.CellShelling.IsLinked.exists_remove`: **the removal of a vertex on the border.** Let the
  finite graph remain connected if any one vertex is deleted, let `M` be a connected set of vertices
  that does not contain all of them, and let `w ∈ M` be a vertex. If `M ≠ {w}`, then there is a
  vertex `v ∈ M`, `v ≠ w`, with a neighbour outside of `M` such that `M ∖ {v}` is connected.

**Proof.** If `M ∖ {v}` is not connected, then it has a part `C` without `w` that is not joined to
the rest of `M ∖ {v}`. Choose `v` and `C` such that `C` has as few elements as possible. Since the
graph without `v` is connected, some `a ∈ C` has a neighbour outside of `M`. If `M ∖ {a}` is not
connected, then a part without `w` is contained in `C ∖ {a}`, because `M ∖ C` is connected.
-/

@[expose] public section

open Set

namespace TopComb.CellShelling

variable {V : Type*} {r : V → V → Prop} {M : Set V}

/-- **Linked sets**: if `M` is the disjoint union of two nonempty parts, then some element of one
part is related to some element of the other part. -/
def IsLinked (r : V → V → Prop) (M : Set V) : Prop :=
  ∀ S ⊆ M, S.Nonempty → (M \ S).Nonempty → ∃ a ∈ S, ∃ b ∈ M \ S, r a b

/-- The vertices of a connected induced subgraph are linked. -/
theorem isLinked_of_preconnected {G : SimpleGraph V} (h : (G.induce M).Preconnected) :
    IsLinked G.Adj M := by
  rintro S hS ⟨a, ha⟩ ⟨b, hbM, hbS⟩
  by_contra! hcon
  exact hbS (mem_of_reachable (H := G.induce M) (S := {x | x.1 ∈ S})
    (fun x hx y hxy => by_contra fun hy => hcon x.1 hx y.1 ⟨y.2, hy⟩ hxy)
    (h ⟨a, hS ha⟩ ⟨b, hbM⟩) ha)

theorem IsLinked.mono_rel {r' : V → V → Prop} (h : IsLinked r M)
    (hr : ∀ a ∈ M, ∀ b ∈ M, r a b → r' a b) : IsLinked r' M := fun S hS h1 h2 => by
  obtain ⟨a, ha, b, hb, hab⟩ := h S hS h1 h2
  exact ⟨a, ha, b, hb, hr a (hS ha) b hb.1 hab⟩

/-- Adding a related element to a linked set. -/
theorem IsLinked.insert (hr : ∀ ⦃a b⦄, r a b → r b a) (h : IsLinked r M) {v : V}
    (hv : ∃ a ∈ M, r a v) :
    IsLinked r (insert v M) := by
  rintro S hS h1 h2
  obtain ⟨a, ha, hav⟩ := hv
  by_cases h3 : (S ∩ M).Nonempty
  · by_cases h4 : (M \ (S ∩ M)).Nonempty
    · obtain ⟨x, hx, y, hy, hxy⟩ := h _ inter_subset_right h3 h4
      exact ⟨x, hx.1, y, ⟨.inr hy.1, fun h => hy.2 ⟨h, hy.1⟩⟩, hxy⟩
    · have h5 : ∀ x ∈ M, x ∈ S := fun x hx => by_contra fun hxS => h4 ⟨x, hx, fun h => hxS h.1⟩
      obtain ⟨b, hb, hbS⟩ := h2
      rcases hb with rfl | hb
      · exact ⟨a, h5 a ha, b, ⟨.inl rfl, hbS⟩, hav⟩
      · exact (hbS (h5 b hb)).elim
  · obtain ⟨b, hb⟩ := h1
    have hbv : b = v := (hS hb).resolve_right fun h => h3 ⟨b, hb, h⟩
    subst hbv
    exact ⟨b, hb, a, ⟨.inr ha, fun h => h3 ⟨a, h, ha⟩⟩, hr hav⟩

theorem isLinked_singleton (v : V) : IsLinked r {v} := by
  rintro S hS ⟨a, ha⟩ ⟨b, hb, hbS⟩
  rw [mem_singleton_iff.1 hb, ← mem_singleton_iff.1 (hS ha)] at hbS
  exact (hbS ha).elim

/-- **The removal of an element on the border.** Let the complement of every element be linked, and
let `M` be a linked set, different from the whole set, that contains `w` and a further element. Then
there is an element `v ≠ w` of `M` that is related to an element outside of `M`, such that
`M ∖ {v}` is linked. -/
theorem IsLinked.exists_remove [Finite V] (hr : ∀ ⦃a b⦄, r a b → r b a) (h : ∀ v, IsLinked r {v}ᶜ)
    (hM : IsLinked r M) {w : V} (hw : w ∈ M) (hne : ∃ x ∈ M, x ≠ w) (hc : ∃ y, y ∉ M) :
    ∃ v ∈ M, v ≠ w ∧ (∃ y, y ∉ M ∧ r v y) ∧ IsLinked r (M \ {v}) := by
  by_contra! hcon
  -- a part without `w` that is not joined to the rest
  have hpart : ∀ v ∈ M, v ≠ w → (∃ y, y ∉ M ∧ r v y) → ∃ C ⊆ M \ {v}, C.Nonempty ∧ w ∉ C ∧
      ∀ a ∈ C, ∀ b ∈ (M \ {v}) \ C, ¬ r a b := by
    intro v hv hvw hvy
    have h1 := hcon v hv hvw hvy
    unfold IsLinked at h1
    push Not at h1
    obtain ⟨S, hS, h2, h3, h4⟩ := h1
    by_cases hwS : w ∈ S
    · refine ⟨(M \ {v}) \ S, sdiff_subset, h3, fun h => h.2 hwS, fun a ha b hb hab => ?_⟩
      have hbS : b ∈ S := by_contra fun h => hb.2 ⟨hb.1, h⟩
      exact h4 b hbS a ha (hr hab)
    · exact ⟨S, hS, h2, hwS, h4⟩
  have key : ∀ n : ℕ, ∀ v ∈ M, v ≠ w → (∃ y, y ∉ M ∧ r v y) → ∀ C ⊆ M \ {v}, C.Nonempty →
      w ∉ C → (∀ a ∈ C, ∀ b ∈ (M \ {v}) \ C, ¬ r a b) → C.ncard = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hvw _ C hC hCne hwC hCr hn
      -- an element of `C` with a neighbour outside of `M`
      obtain ⟨a, ha, b, ⟨hbv, hbC⟩, hab⟩ := h v C (fun x hx => (hC hx).2) hCne ⟨w, hvw.symm, hwC⟩
      have hbM : b ∉ M := fun hbM => hCr a ha b ⟨⟨hbM, hbv⟩, hbC⟩ hab
      have haw : a ≠ w := fun h => hwC (h ▸ ha)
      obtain ⟨C', hC', hCne', hwC', hCr'⟩ := hpart a (hC ha).1 haw ⟨b, hbM, hab⟩
      have hav : v ≠ a := fun h => (hC ha).2 h.symm
      -- the part `C'` is contained in `C`
      have hsub : C' ⊆ C := by
        by_contra hnot
        obtain ⟨x, hxC', hxC⟩ := not_subset.1 hnot
        -- the part of `M ∖ C` that does not contain `v`
        have hpiece : ∀ X ⊆ M \ C, X.Nonempty → v ∉ X →
            (∀ x ∈ X, ∀ y ∈ (M \ C) \ X, ¬ r x y) → False := by
          intro X hX hXne hvX hXr
          obtain ⟨x, hx, y, hy, hxy⟩ := hM X (fun x hx => (hX hx).1) hXne ⟨v, hv, hvX⟩
          by_cases hyC : y ∈ C
          · exact hCr y hyC x ⟨⟨(hX hx).1, fun h => hvX (h ▸ hx)⟩, (hX hx).2⟩ (hr hxy)
          · exact hXr x hx y ⟨⟨hy.1, hyC⟩, hy.2⟩ hxy
        have hr1 : ∀ x ∈ C', ∀ y ∈ M \ C, y ∉ C' → ¬ r x y := fun x hx y hy hyC' =>
          hCr' x hx y ⟨⟨hy.1, fun h => hy.2 (h ▸ ha)⟩, hyC'⟩
        by_cases hvC' : v ∈ C'
        · refine hpiece ((M \ C) \ C') sdiff_subset ⟨w, ⟨hw, hwC⟩, hwC'⟩ (fun h => h.2 hvC')
            fun x hx y hy hxy => ?_
          have hyC' : y ∈ C' := by_contra fun h => hy.2 ⟨hy.1, h⟩
          exact hr1 y hyC' x hx.1 hx.2 (hr hxy)
        · refine hpiece ((M \ C) ∩ C') inter_subset_left ⟨x, ⟨(hC' hxC').1, hxC⟩, hxC'⟩
            (fun h => hvC' h.2) fun x hx y hy hxy => ?_
          exact hr1 x hx.2 y hy.1 (fun h => hy.2 ⟨hy.1, h⟩) hxy
      refine ih C'.ncard ?_ a (hC ha).1 haw ⟨b, hbM, hab⟩ C' hC' hCne' hwC' hCr' rfl
      rw [← hn]
      exact ncard_lt_ncard ⟨hsub, fun h => (hC' (h ha)).2 rfl⟩ (toFinite C)
  -- the first element on the border
  obtain ⟨x, hx, hxw⟩ := hne
  obtain ⟨y, hy⟩ := hc
  obtain ⟨a, ha, b, ⟨hbw, hb⟩, hab⟩ := h w (M \ {w}) (fun x hx => hx.2) ⟨x, hx, hxw⟩
    ⟨y, fun h => hy (h ▸ hw), fun h => hy h.1⟩
  have hbM : b ∉ M := fun h => hb ⟨h, hbw⟩
  obtain ⟨C, hC, h1, h2, h3⟩ := hpart a ha.1 ha.2 ⟨b, hbM, hab⟩
  exact key _ a ha.1 ha.2 ⟨b, hbM, hab⟩ C hC h1 h2 h3 rfl

end TopComb.CellShelling
