module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Induction along a finite tree

A finite tree is built from any of its vertices by adding one vertex after the other, each of them
adjacent to exactly one of the earlier vertices (`TopComb.isTree_induction`).
-/

@[expose] public section

open SimpleGraph

namespace TopComb

variable {V : Type*} {T : SimpleGraph V}

/-- In an acyclic graph, a vertex outside a set `W` that is connected inside `W` to `r` is adjacent
to at most one vertex of `W`. -/
theorem eq_of_adj_of_adj (hT : T.IsAcyclic) {W : Set V} {r v a b : V}
    (hW : ∀ w ∈ W, ∃ p : T.Walk r w, ∀ x ∈ p.support, x ∈ W) (hv : v ∉ W) (ha : a ∈ W) (hb : b ∈ W)
    (hva : T.Adj v a) (hvb : T.Adj v b) : a = b := by
  classical
  by_contra hab
  obtain ⟨p, hp⟩ := hW a ha
  obtain ⟨q, hq⟩ := hW b hb
  have h₁ : ∀ x ∈ (p.reverse.append q).bypass.support, x ∈ W := fun x hx => by
    have h₂ := Walk.support_bypass_subset_support _ hx
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at h₂
    exact h₂.elim (hp x) (hq x)
  have h₃ : (Walk.cons hva.symm (Walk.cons hvb Walk.nil)).IsPath := by
    simp [hva.ne', hab, hvb.ne]
  have h₄ : (⟨_, h₃⟩ : T.Path a b) = ⟨_, Walk.bypass_isPath (p.reverse.append q)⟩ :=
    (hT.subsingleton_path a b).elim _ _
  have h₅ : Walk.cons hva.symm (Walk.cons hvb Walk.nil) = (p.reverse.append q).bypass :=
    congrArg Subtype.val h₄
  exact hv (h₁ v (h₅ ▸ by simp))

/-- **Induction along a finite tree**: a property of sets of vertices that holds for `{r}`, and
passes from `W` to `W ∪ {v}` if `v` is adjacent to exactly one vertex of `W`, holds for the set of
all vertices. -/
theorem isTree_induction [Finite V] (hT : T.IsTree) (r : V) {P : Set V → Prop} (h₀ : P {r})
    (h : ∀ (W : Set V) (v p : V), v ∉ W → p ∈ W → T.Adj p v → (∀ w ∈ W, T.Adj w v → w = p) →
      P W → P (insert v W)) : P Set.univ := by
  classical
  have key (n : ℕ) : ∀ W : Set V, r ∈ W → (∀ w ∈ W, ∃ p : T.Walk r w, ∀ x ∈ p.support, x ∈ W) →
      Wᶜ.ncard = n → P W → P Set.univ := by
    induction n with
    | zero =>
      intro W _ _ hn hP
      rwa [← Set.compl_empty_iff.1 ((Set.ncard_eq_zero (Set.toFinite _)).1 hn)]
    | succ n ih =>
      intro W hr hW hn hP
      obtain ⟨u, hu⟩ : Wᶜ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨q⟩ := hT.connected.preconnected r u
      obtain ⟨d, -, hd₁, hd₂⟩ := q.exists_boundary_dart W hr hu
      refine ih (insert d.snd W) (.inr hr) ?_ ?_ (h W d.snd d.fst hd₂ hd₁ d.adj (fun w hw hwv =>
        eq_of_adj_of_adj hT.isAcyclic hW hd₂ hw hd₁ hwv.symm d.adj.symm) hP)
      · rintro w (rfl | hw)
        · obtain ⟨p, hp⟩ := hW _ hd₁
          refine ⟨p.concat d.adj, fun x hx => ?_⟩
          rw [Walk.support_concat, List.mem_append,
            List.mem_singleton] at hx
          exact hx.elim (fun hx => .inr (hp x hx)) .inl
        · obtain ⟨p, hp⟩ := hW w hw
          exact ⟨p, fun x hx => .inr (hp x hx)⟩
      · have h₁ : (insert d.snd W)ᶜ = Wᶜ \ {d.snd} := by
          ext x
          simp [and_comm]
        rw [h₁, Set.ncard_sdiff_singleton_of_mem hd₂, hn, Nat.add_sub_cancel]
  refine key _ {r} rfl ?_ rfl h₀
  rintro w rfl
  exact ⟨Walk.nil, by simp⟩

end TopComb
