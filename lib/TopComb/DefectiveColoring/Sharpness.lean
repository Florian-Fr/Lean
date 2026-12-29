module

public import TopComb.DefectiveColoring.CompleteMinors
public import Mathlib.Data.Fin.SuccPred

/-! # Graphs without a complete minor that need many sets of bounded degree

For all `s` and all `t ≥ 1` there is a finite simple graph of which `K_{t+1}` is not a minor, such
that for every partition of the vertices into `t - 1` sets some vertex has more than `s` neighbours
in its own set (`exists_graph_forall_coloring`). So the number of sets in
`TopComb.DefectiveColoring.exists_coloring_ncard_le` is best possible, for any bound on the degrees.

The graphs are constructed recursively: `coneOfCopies s H` consists of `s + 1` disjoint copies of
the graph `H` and one additional vertex that is adjacent to all other vertices.

## References

* K. Edwards, D. Y. Kang, J. Kim, S. Oum, P. Seymour, *A relative of Hadwiger's conjecture*,
  SIAM J. Discrete Math. 29 (2015), 2385–2388, arXiv:1407.5236.
-/

@[expose] public section

open Set

namespace TopComb

namespace DefectiveColoring

variable {V : Type*} {H : SimpleGraph V} {s t : ℕ}

/-- The graph that consists of `s + 1` disjoint copies of `H` and one vertex `none` that is adjacent
to all other vertices. -/
def coneOfCopies (s : ℕ) (H : SimpleGraph V) : SimpleGraph (Option (Fin (s + 1) × V)) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some p, some q => p.1 = q.1 ∧ H.Adj p.2 q.2
  symm := ⟨by
    rintro (_ | p) (_ | q) h
    · exact h
    · trivial
    · trivial
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | p) h
    · exact h
    · exact H.irrefl h.2⟩

theorem coneOfCopies_adj_some {p q : Fin (s + 1) × V} :
    (coneOfCopies s H).Adj (some p) (some q) ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

theorem coneOfCopies_adj_none (p : Fin (s + 1) × V) : (coneOfCopies s H).Adj none (some p) :=
  trivial

/-- If `K_{t+2}` is a minor of `coneOfCopies s H`, then `K_{t+1}` is a minor of `H`. -/
theorem isMinorOf_of_coneOfCopies
    (h : IsMinorOf (⊤ : SimpleGraph (Fin (t + 2))) (coneOfCopies s H)) :
    IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) H := by
  classical
  obtain ⟨B, hB, hd, he⟩ := h
  -- at most one branch set contains the additional vertex
  obtain ⟨k, hk⟩ : ∃ k, ∀ j, j ≠ k → none ∉ B j := by
    by_cases h : ∃ k, none ∈ B k
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun j hj hj' => disjoint_left.mp (hd hj) hj' hk⟩
    · exact ⟨0, fun j _ hj => h ⟨j, hj⟩⟩
  let C : Fin (t + 1) → Set (Option (Fin (s + 1) × V)) := fun j => B (k.succAbove j)
  have hCn (j) : none ∉ C j := hk _ (Fin.succAbove_ne k j)
  have hCe (i j) (hij : i ≠ j) : ∃ x ∈ C i, ∃ y ∈ C j, (coneOfCopies s H).Adj x y :=
    he _ _ fun h => hij (Fin.succAbove_right_injective h)
  -- a branch set lies in one copy
  have hcopy (j) {i : Fin (s + 1)} {x : V} (hx : some (i, x) ∈ C j) :
      ∀ p ∈ C j, ∃ y, p = some (i, y) := by
    refine (connected_induce_iff.mp (hB (k.succAbove j))).2 _ hx {p | ∃ y, p = some (i, y)}
      ⟨x, rfl⟩ ?_
    rintro _ - ⟨y, rfl⟩ (_ | ⟨i', z⟩) hz h
    · exact absurd hz (hCn j)
    · obtain ⟨rfl, -⟩ := coneOfCopies_adj_some.mp h
      exact ⟨z, rfl⟩
  obtain ⟨p, hp⟩ := (connected_induce_iff.mp (hB (k.succAbove 0))).1
  obtain ⟨i, x, rfl⟩ : ∃ i x, p = some (i, x) := by
    rcases p with _ | ⟨i, x⟩
    · exact absurd hp (hCn 0)
    · exact ⟨i, x, rfl⟩
  have hall (j) : ∀ p ∈ C j, ∃ y, p = some (i, y) := by
    by_cases hj : j = 0
    · subst hj
      exact hcopy 0 hp
    · obtain ⟨q, hq, q', hq', h⟩ := hCe 0 j (Ne.symm hj)
      obtain ⟨y, rfl⟩ := hcopy 0 hp q hq
      rcases q' with _ | ⟨i', z⟩
      · exact absurd hq' (hCn j)
      · obtain ⟨rfl, -⟩ := coneOfCopies_adj_some.mp h
        exact hcopy j hq'
  have hall' : ∀ p ∈ ⋃ j, C j, ∃ y, p = some (i, y) := fun p hp => by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    exact hall j p hj
  let φ : Option (Fin (s + 1) × V) → V := fun p => p.elim x Prod.snd
  refine isMinorOf_of_injOn (B := C) (fun j => hB _)
    (fun i j hij => hd fun h => hij (Fin.succAbove_right_injective h)) hCe φ
    (fun p hp q hq hpq => ?_) fun p hp q hq hpq => ?_
  · obtain ⟨y, rfl⟩ := hall' p hp
    obtain ⟨z, rfl⟩ := hall' q hq
    have h : y = z := hpq
    rw [h]
  · obtain ⟨y, rfl⟩ := hall' p hp
    obtain ⟨z, rfl⟩ := hall' q hq
    exact (coneOfCopies_adj_some.mp hpq).2

/-- If for every partition of the vertices of `H` into `t` sets some vertex has more than `s`
neighbours in its own set, then `coneOfCopies s H` has this property for `t + 1` sets. -/
theorem exists_lt_ncard_coneOfCopies [Finite V]
    (h : ∀ c : V → Fin t, ∃ v, s < {w | H.Adj v w ∧ c w = c v}.ncard)
    (c : Option (Fin (s + 1) × V) → Fin (t + 1)) :
    ∃ v, s < {w | (coneOfCopies s H).Adj v w ∧ c w = c v}.ncard := by
  by_cases hc : ∀ i : Fin (s + 1), ∃ x : V, c (some (i, x)) = c none
  · choose f hf using hc
    refine ⟨none, ?_⟩
    have h1 : (range fun i : Fin (s + 1) => some (i, f i)).ncard = s + 1 := by
      rw [← image_univ, ncard_image_of_injective _ fun i j hij => ?_, ncard_univ, Nat.card_fin]
      exact congrArg Prod.fst (Option.some_injective _ hij)
    refine Nat.lt_of_succ_le (h1.symm.le.trans (ncard_le_ncard ?_ (toFinite _)))
    rintro _ ⟨i, rfl⟩
    exact ⟨coneOfCopies_adj_none _, hf i⟩
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    choose d hd using fun x => Fin.exists_succAbove_eq (hi x)
    obtain ⟨v, hv⟩ := h d
    refine ⟨some (i, v), hv.trans_le ?_⟩
    rw [← ncard_image_of_injective _ (f := fun x : V => some (i, x)) fun x y hxy =>
      congrArg Prod.snd (Option.some_injective _ hxy)]
    refine ncard_le_ncard ?_ (toFinite _)
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨rfl, h1⟩, by rw [← hd, ← hd, h2]⟩

/-- **The number of sets is best possible.** For all `s` and all `t ≥ 1` there is a finite simple
graph `G` such that `K_{t+1}` is not a minor of `G`, and such that for every partition of the
vertices into `t - 1` sets, given by a map `c`, some vertex has more than `s` neighbours in its own
set. Theorem 1.3 of arXiv:1407.5236 (K. Edwards, D. Y. Kang, J. Kim, S. Oum, P. Seymour). -/
theorem exists_graph_forall_coloring (s : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      ¬ IsMinorOf (⊤ : SimpleGraph (Fin (t + 1))) G ∧
        ∀ c : V → Fin (t - 1), ∃ v, s < {w | G.Adj v w ∧ c w = c v}.ncard := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel]
  clear ht
  induction t with
  | zero =>
    refine ⟨Unit, inferInstance, ⊥, ?_, fun c => (c ()).elim0⟩
    rintro ⟨B, -, -, he⟩
    obtain ⟨_, _, _, _, h⟩ := he 0 1 (by decide : (0 : Fin 2) ≠ 1)
    exact h
  | succ t ih =>
    obtain ⟨V, _, G, h1, h2⟩ := ih
    exact ⟨_, inferInstance, coneOfCopies s G, fun h => h1 (isMinorOf_of_coneOfCopies h),
      exists_lt_ncard_coneOfCopies h2⟩

end DefectiveColoring

end TopComb
