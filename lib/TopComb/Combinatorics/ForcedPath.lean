module

public import TopComb.Combinatorics.DoorPath
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Forced paths in graphs of maximal degree two

In a graph in which every vertex has at most two neighbours, a path that starts in a vertex `a₀`
with exactly one neighbour is forced in every step, and it ends in another vertex with exactly one
neighbour (`TopComb.exists_isForcedPath`). This is `TopComb.exists_isDoorPath` for graphs.
-/

@[expose] public section

namespace TopComb

variable {A : Type*}

/-- The path `room 0, …, room M` in the graph `G` starts in `a₀` and repeats no vertex; the only
neighbours of `room k` are `room (k + 1)`, for `k < M`, and `room (k - 1)`, for `k > 0`. So every
step is forced, and the path cannot be continued. -/
structure IsForcedPath (G : SimpleGraph A) (a₀ : A) (M : ℕ) (room : ℕ → A) : Prop where
  start : room 0 = a₀
  injOn : ∀ j ≤ M, ∀ k ≤ M, room j = room k → j = k
  adj_iff : ∀ k ≤ M, ∀ a, G.Adj (room k) a ↔
    (k < M ∧ a = room (k + 1)) ∨ (0 < k ∧ a = room (k - 1))

/-- **Forced paths.** If only finitely many vertices have neighbours, every vertex has at most two
neighbours and `a₀` has exactly one, then there is a forced path of length `M > 0` that starts in
`a₀`. It ends in a vertex with exactly one neighbour. -/
theorem exists_isForcedPath {G : SimpleGraph A} {a₀ : A} (hfin : {a | ∃ b, G.Adj a b}.Finite)
    (hdeg : ∀ a b, G.Adj a b → ∃ b', ∀ x, G.Adj a x ↔ x = b ∨ x = b')
    (hstart : ∃ b, ∀ x, G.Adj a₀ x ↔ x = b) :
    ∃ (M : ℕ) (room : ℕ → A), 0 < M ∧ IsForcedPath G a₀ M room := by
  have hR : ∀ a a' : A, G.Adj a a' → ∀ x, (s(a, a') ∈ G.edgeSet ∧ x ∈ s(a, a')) ↔ x = a ∨ x = a' :=
    fun a a' h x => by simp [h]
  have hsym : ∀ {e : Sym2 A} {a : A}, e ∈ G.edgeSet ∧ a ∈ e → ∃ a', e = s(a, a') ∧ G.Adj a a' := by
    rintro e a ⟨he, a', rfl⟩
    exact ⟨a', rfl, he⟩
  obtain ⟨M, room, door, hM, h⟩ := exists_isDoorPath
    (R := fun (e : Sym2 A) a => e ∈ G.edgeSet ∧ a ∈ e) (a₀ := a₀)
    (hfin.subset fun a ⟨e, he⟩ => (hsym he).imp fun _ h => h.2)
    (fun e a he => by
      obtain ⟨a', rfl, h⟩ := hsym he
      exact ⟨a', h.ne', hR a a' h⟩)
    (fun e a he => by
      obtain ⟨b, rfl, h⟩ := hsym he
      obtain ⟨b', hb'⟩ := hdeg a b h
      refine ⟨s(a, b'), fun x => ⟨fun hx => ?_, ?_⟩⟩
      · obtain ⟨c, rfl, hc⟩ := hsym hx
        rcases (hb' c).1 hc with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact he
        · exact (hR a b' ((hb' b').2 (Or.inr rfl)) a).2 (Or.inl rfl))
    (by
      obtain ⟨b, hb⟩ := hstart
      refine ⟨s(a₀, b), fun x => ⟨fun hx => ?_, ?_⟩⟩
      · obtain ⟨c, rfl, hc⟩ := hsym hx
        rw [(hb c).1 hc]
      · rintro rfl
        exact (hR a₀ b ((hb b).2 rfl) a₀).2 (Or.inl rfl))
  have hdoor : ∀ k < M, door k = s(room k, room (k + 1)) := by
    intro k hk
    obtain ⟨a', ha', hadj⟩ := hsym ((h.door_iff k hk (room k)).2 (Or.inl rfl))
    have h1 := (h.door_iff k hk (room (k + 1))).2 (Or.inr rfl)
    rw [ha', hR _ _ hadj] at h1
    rcases h1 with h1 | h1
    · have := h.injOn _ hk _ hk.le h1
      omega
    · rw [ha', h1]
  have key : ∀ k ≤ M, ∀ e : Sym2 A, (e ∈ G.edgeSet ∧ room k ∈ e) ↔
      (k < M ∧ e = door k) ∨ (0 < k ∧ e = door (k - 1)) := by
    intro k hk e
    rcases hk.lt_or_eq with hk' | rfl
    · rw [h.room_iff k hk' e]
      simp [hk']
    · rw [h.last_iff e]
      simp
  refine ⟨M, room, hM, h.start, h.injOn, fun k hk a => ?_⟩
  have h1 : G.Adj (room k) a ↔ (s(room k, a) ∈ G.edgeSet ∧ room k ∈ s(room k, a)) := by simp
  rw [h1, key k hk]
  refine or_congr (and_congr_right fun hk' => ?_) (and_congr_right fun hk' => ?_)
  · rw [hdoor k hk', Sym2.congr_right]
  · rw [hdoor (k - 1) (by omega), Nat.sub_add_cancel hk', Sym2.eq_swap, Sym2.congr_left]

end TopComb
