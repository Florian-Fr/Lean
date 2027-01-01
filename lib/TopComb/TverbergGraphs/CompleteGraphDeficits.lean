module

public import TopComb.TverbergGraphs.Deficits

/-!
# The deficits of a complete graph with isolated vertices

Let `e` be an injective map from `{0, …, ℓ - 1}` to a finite set `V`, and let `K` be the graph on
`V` in which two different vertices are adjacent if and only if both are in the image of `e`. So `K`
consists of a complete graph with `ℓ` vertices and isolated vertices. For `ℓ ≥ 1` and `b ≥ 1` the
deficits of arXiv:2611.41670 are `ε_b(K) = ℓ - ν(ℓ, b)` and `ε_{b,m}(K) = min {ℓ - ν(ℓ, b), (ℓ - 1)
max {0, 2ℓ - 2 - m} + max {0, 2ℓ - 1 - m}}`.

* `TopComb.TverbergGraphs.graphDeficit_completeGraph_map`: the number `ε_b(K)`;
* `TopComb.TverbergGraphs.graphDeficitOfCard_completeGraph_map`: the number `ε_{b,m}(K)`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Chessboard TopComb.MonomialIdeals
open scoped Classical

namespace TopComb.TverbergGraphs

variable {V : Type*} {ℓ : ℕ} (e : Fin ℓ ↪ V)

/-- The complete graph on the image of `e`, together with isolated vertices. -/
abbrev completeGraphMap : SimpleGraph V := (⊤ : SimpleGraph (Fin ℓ)).map e

variable {e}

theorem completeGraphMap_adj {x y : V} :
    (completeGraphMap e).Adj x y ↔ x ≠ y ∧ x ∈ Set.range e ∧ y ∈ Set.range e := by
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨i, j, hij, rfl, rfl⟩
    exact ⟨e.injective.ne hij.ne, ⟨i, rfl⟩, j, rfl⟩
  · rintro ⟨hne, ⟨i, rfl⟩, j, rfl⟩
    exact ⟨i, j, fun h => hne (congrArg e h), rfl, rfl⟩

theorem mem_range_of_reachable {x y : V} (h : (completeGraphMap e).Reachable x y) (hne : x ≠ y) :
    x ∈ Set.range e ∧ y ∈ Set.range e := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have h1 : x = y ∨ x ∈ Set.range e ∧ y ∈ Set.range e := by
    clear hne
    induction h with
    | refl => exact .inl rfl
    | tail _ hbc ih =>
      obtain ⟨-, hb, hc⟩ := completeGraphMap_adj.1 hbc
      exact ih.elim (fun h => .inr ⟨h ▸ hb, hc⟩) fun h => .inr ⟨h.1, hc⟩
  exact h1.resolve_left hne

/-- A complete graph with isolated vertices is chordal. -/
theorem isChordal_completeGraphMap : IsChordal (completeGraphMap e) := fun n hn => ⟨fun f => by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 + 3 := ⟨n - 4, by omega⟩
  have hr (i : Fin (a + 1 + 3)) : f i ∈ Set.range e :=
    (completeGraphMap_adj.1 (f.map_adj_iff.2 (cycleGraph_adj_iff.2 (.inl rfl)))).2.1
  have h : SimpleGraph.cycleGraph (a + 1 + 3) = ⊤ := by
    ext i j
    rw [← f.map_adj_iff, completeGraphMap_adj, SimpleGraph.top_adj, f.injective.ne_iff]
    exact and_iff_left ⟨hr i, hr j⟩
  have := SimpleGraph.cycleGraph_eq_top_iff.1 h
  omega⟩

theorem isCompleteComponent_completeGraphMap (C : (completeGraphMap e).ConnectedComponent) :
    IsCompleteComponent (completeGraphMap e) C := by
  refine SimpleGraph.ext (funext fun x => funext fun y => propext ⟨fun h => h.ne, fun h => ?_⟩)
  have hne : x.1 ≠ y.1 := fun h' => h (Subtype.ext h')
  exact completeGraphMap_adj.2 ⟨hne, mem_range_of_reachable
    (SimpleGraph.ConnectedComponent.exact (x.2.trans y.2.symm)) hne⟩

/-- The component of a vertex in the image of `e` is the image of `e`. -/
theorem supp_completeGraphMap (i : Fin ℓ) :
    ((completeGraphMap e).connectedComponentMk (e i)).supp = Set.range e := by
  ext x
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h
    by_cases hx : x = e i
    · exact ⟨i, hx.symm⟩
    · exact (mem_range_of_reachable h hx).1
  · intro h
    by_cases hx : x = e i
    · exact hx ▸ .rfl
    · exact (completeGraphMap_adj.2 ⟨hx, h, i, rfl⟩).reachable

/-- The other components have one vertex. -/
theorem ncard_supp_eq_one (i : Fin ℓ) {C : (completeGraphMap e).ConnectedComponent}
    (hC : C ≠ (completeGraphMap e).connectedComponentMk (e i)) : C.supp.ncard = 1 := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | _ v =>
  refine Set.ncard_eq_one.2 ⟨v, Set.ext fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hx
    have h1 := mem_range_of_reachable (SimpleGraph.ConnectedComponent.exact h) hx
    rw [← supp_completeGraphMap i] at h1
    exact hC h1.2
  · exact h ▸ rfl

theorem connBound_one {b : ℕ} (hb : 1 ≤ b) : connBound 1 b = 1 := by
  simp only [connBound]
  omega

variable [Fintype V]

theorem componentDeficit_completeGraphMap (b : ℕ) (C : (completeGraphMap e).ConnectedComponent) :
    componentDeficit (completeGraphMap e) b C = C.supp.ncard - connBound C.supp.ncard b :=
  ite_eq_left (isCompleteComponent_completeGraphMap C)

omit [Fintype V] in
theorem ncard_range : (Set.range e).ncard = ℓ := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ e.injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The deficit `ε_b` of a complete graph** with `ℓ ≥ 1` vertices and isolated vertices is `ℓ -
ν(ℓ, b)`. -/
theorem graphDeficit_completeGraph_map (hℓ : 1 ≤ ℓ) {b : ℕ} (hb : 1 ≤ b) :
    graphDeficit (completeGraphMap e) b = ℓ - connBound ℓ b := by
  let i : Fin ℓ := ⟨0, hℓ⟩
  rw [graphDeficit, sum_eq_single ((completeGraphMap e).connectedComponentMk (e i))
    (fun C _ hC => ?_) (fun h => absurd (mem_univ _) h), componentDeficit_completeGraphMap,
    supp_completeGraphMap, ncard_range]
  rw [componentDeficit_completeGraphMap, ncard_supp_eq_one i hC, connBound_one hb, Nat.sub_self]

omit [Fintype V] in
theorem ncard_neighborSet_completeGraphMap (i : Fin ℓ) :
    ((completeGraphMap e).neighborSet (e i)).ncard = ℓ - 1 := by
  have h : (completeGraphMap e).neighborSet (e i) = Set.range e \ {e i} := by
    ext x
    rw [SimpleGraph.mem_neighborSet, completeGraphMap_adj]
    exact ⟨fun h => ⟨h.2.2, h.1.symm⟩, fun h => ⟨Ne.symm h.2, ⟨i, rfl⟩, h.1⟩⟩
  rw [h, Set.ncard_sdiff_singleton_of_mem (Set.mem_range_self i), ncard_range]

omit [Fintype V] in
theorem ncard_neighborSet_completeGraphMap_le (v : V) :
    ((completeGraphMap e).neighborSet v).ncard ≤ ℓ - 1 := by
  by_cases hv : v ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hv
    exact (ncard_neighborSet_completeGraphMap i).le
  · rw [show (completeGraphMap e).neighborSet v = ∅ from Set.eq_empty_iff_forall_notMem.2
      fun x hx => hv (completeGraphMap_adj.1 hx).2.1, Set.ncard_empty]
    exact Nat.zero_le _

/-- The numbers `ε_m(C, u)` for the complete graph `C` with `ℓ` vertices. -/
theorem rootedDeficit_completeGraphMap (m : ℕ) (i j : Fin ℓ) :
    rootedDeficit (completeGraphMap e) m ((completeGraphMap e).connectedComponentMk (e i)) (e j) =
      (ℓ - 1) * (2 * ℓ - 2 - m) + (2 * ℓ - 1 - m) := by
  have hℓ : 1 ≤ ℓ := by have := i.2; omega
  have h1 : ({w | w ∈ ((completeGraphMap e).connectedComponentMk (e i)).supp} : Finset V) =
      univ.map e := by
    ext w
    simp [supp_completeGraphMap]
  rw [rootedDeficit, h1, sum_map, ← add_sum_erase _ _ (mem_univ j), add_comm]
  congr 1
  · rw [sum_congr rfl fun k hk => ?_, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [ncard_neighborSet_completeGraphMap, ite_eq_right]
    · omega
    · rw [not_or]
      exact ⟨fun h => ne_of_mem_erase hk (e.injective h),
        not_onLongInducedCycle_of_isChordal isChordal_completeGraphMap _⟩
  · rw [ncard_neighborSet_completeGraphMap, ite_eq_left (.inl rfl)]
    omega

/-- **The deficit `ε_{b,m}` of a complete graph** with `ℓ ≥ 1` vertices and isolated vertices. -/
theorem graphDeficitOfCard_completeGraph_map (hℓ : 1 ≤ ℓ) {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    graphDeficitOfCard (completeGraphMap e) b m =
      min (ℓ - connBound ℓ b) ((ℓ - 1) * (2 * ℓ - 2 - m) + (2 * ℓ - 1 - m)) := by
  let i : Fin ℓ := ⟨0, hℓ⟩
  rw [graphDeficitOfCard, sum_eq_single ((completeGraphMap e).connectedComponentMk (e i))
    (fun C _ hC => ?_) (fun h => absurd (mem_univ _) h), componentDeficitOfCard,
    ite_eq_left (isCompleteComponent_completeGraphMap _), supp_completeGraphMap, ncard_range]
  · congr 1
    have : Nonempty (Set.range e) := ⟨⟨e i, i, rfl⟩⟩
    refine (iInf_congr fun u => ?_).trans (ciInf_const (ι := Set.range e))
    obtain ⟨_, j, rfl⟩ := u
    exact rootedDeficit_completeGraphMap m i j
  · rw [componentDeficitOfCard, ite_eq_left (isCompleteComponent_completeGraphMap _),
      ncard_supp_eq_one i hC, connBound_one hb]
    simp

end TopComb.TverbergGraphs
