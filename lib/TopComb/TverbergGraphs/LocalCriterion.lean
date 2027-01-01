module

public import TopComb.TverbergGraphs.Criterion
public import TopComb.TverbergGraphs.Squids

/-!
# The local criterion for Tverberg graphs

Let `r ≥ 2`, `d ≥ 1` and `n ≥ (d + 1)(r - 1)`, let `b(r)` be the largest prime power that divides
`r`, and let `H` be a graph on the vertices of `Δ_n`. If `|N²(v)| + 2|N(v)| < b(r)` for every vertex
`v`, then `H` is a Tverberg graph for affine maps `Δ_n → ℝ^d`, and for continuous maps if `r` is a
prime power (Theorem 1.7 of arXiv:2611.41670). For a prime power `r` this is the criterion of
A. Engström, arXiv:1002.3447, see also `TopComb.tverbergCx_engstrom`.

* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_local`,
  `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_local`: **Theorem 1.7 of
  arXiv:2611.41670**;
* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_degree_le`: graphs of maximum degree at most
  `Δ` with `Δ(Δ + 1) < b(r)`;
* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_map`: the criterion for a graph on some of the
  vertices of `Δ_n`, together with isolated vertices;
* `TopComb.TverbergGraphs.isTverbergGraph_completeBipartiteGraph`,
  `TopComb.TverbergGraphs.isTverbergGraph_cubeGraph`,
  `TopComb.TverbergGraphs.isTverbergGraph_petersenGraph`: the graph `K_{3,3}` for `b(r) ≥ 9`, the
  graph of the `3`-cube for `b(r) ≥ 10` and the Petersen graph for `b(r) ≥ 13`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TverbergGraphs

open TverbergCounts

variable {n d r : ℕ} {H : SimpleGraph (Fin (n + 1))}

/-- A graph with `|N²(v)| + 2|N(v)| < b` for all `v` and a number `b ≤ r` has degrees at most
`r - 1`. -/
private theorem ncard_neighborSet_le {b : ℕ} (hb : b ≤ r)
    (h : ∀ v, (secondNeighborSet H v).ncard + 2 * (H.neighborSet v).ncard < b)
    (v : Fin (n + 1)) : (H.neighborSet v).ncard ≤ r - 1 := by
  have := h v
  omega

/-- **Theorem 1.7 of arXiv:2611.41670 for affine maps.** Let `r ≥ 2`, `d ≥ 1` and
`n ≥ N = (d + 1)(r - 1)`, and let `H` be a graph on the vertices of `Δ_n` with
`|N²(v)| + 2|N(v)| < b(r)` for every vertex `v`, where `b(r)` is the largest prime power that
divides `r`. Then `H` is a Tverberg graph for the affine maps `Δ_n → ℝ^d`. -/
theorem isTverbergGraph_affineMaps_of_local (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : (d + 1) * (r - 1) ≤ n)
    (h : ∀ v, (secondNeighborSet H v).ncard + 2 * (H.neighborSet v).ncard < largestPrimePower r) :
    IsTverbergGraph r (affineMaps n d) H := by
  obtain ⟨hb, hbr⟩ := largestPrimePower_spec hr
  have hle := Nat.le_of_dvd (by omega) hbr
  obtain ⟨p, α, hp, -, hpα⟩ := (isPrimePow_nat_iff _).1 hb
  have : Fact p.Prime := ⟨hp⟩
  have hconn {L : Fin (n + 1) → Finset (Fin r)} (hL : ∀ v, largestPrimePower r ≤ #(L v)) :
      IsAcyclicBelow (ZMod p) (listColoringComplex H L) ((d + 1) * (r - 1) + 1) := by
    refine (isAcyclicBelow_listColoringComplex_of_local fun v => (h v).trans_le (hL v)).mono ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  refine isTverbergGraph_affineMaps_of_isAcyclicBelow (p := p) (α := α) hd hr (hpα ▸ hbr)
    (ncard_neighborSet_le hle h) (hconn fun v => by simpa) fun ι _ π hπ L hne hL => ?_
  refine (hconn fun v => ?_).mono (Nat.le_succ _)
  obtain ⟨c, hc⟩ := hne v
  rw [← hpα, ← hπ c]
  exact card_le_card fun c' hc' => hL v c c' (mem_filter.1 hc').2.symm hc

/-- **Theorem 1.7 of arXiv:2611.41670 for continuous maps.** Let `r` be a prime power, `d ≥ 1` and
`n ≥ N = (d + 1)(r - 1)`, and let `H` be a graph on the vertices of `Δ_n` with
`|N²(v)| + 2|N(v)| < b(r) = r` for every vertex `v`. Then `H` is a Tverberg graph for the continuous
maps `Δ_n → ℝ^d`. -/
theorem isTverbergGraph_continuousMaps_of_local (hr : IsPrimePow r) (hd : 1 ≤ d)
    (hn : (d + 1) * (r - 1) ≤ n)
    (h : ∀ v, (secondNeighborSet H v).ncard + 2 * (H.neighborSet v).ncard < largestPrimePower r) :
    IsTverbergGraph r (continuousMaps n d) H := by
  have hr2 : 2 ≤ r := hr.two_le
  have hle := Nat.le_of_dvd (by omega) (largestPrimePower_spec hr2).2
  obtain ⟨p, α, hp, -, hpα⟩ := (isPrimePow_nat_iff _).1 hr
  have : Fact p.Prime := ⟨hp⟩
  refine isTverbergGraph_continuousMaps_of_isAcyclicBelow (p := p) (α := α) hd hr2 hpα.symm
    (ncard_neighborSet_le hle h) ?_
  refine (isAcyclicBelow_listColoringComplex_of_local fun v => (h v).trans_le ?_).mono ?_
  · simpa
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

/-- For a prime power `r` the largest prime power that divides `r` is `r`. -/
theorem largestPrimePower_eq_self (hr : IsPrimePow r) : largestPrimePower r = r :=
  le_antisymm (Nat.le_of_dvd hr.pos (largestPrimePower_spec hr.two_le).2)
    (le_largestPrimePower hr.ne_zero hr dvd_rfl)

/-! ### Graphs of bounded degree -/

/-- In a graph of maximum degree at most `Δ` there are at most `Δ(Δ - 1)` vertices at distance two
from a vertex. -/
theorem ncard_secondNeighborSet_le {Y : Type*} [Finite Y] {F : SimpleGraph Y} {Δ : ℕ}
    (h : ∀ v, (F.neighborSet v).ncard ≤ Δ) (v : Y) :
    (secondNeighborSet F v).ncard ≤ Δ * (Δ - 1) := by
  classical
  have := Fintype.ofFinite Y
  have h1 : secondNeighborSet F v ⊆
      ((F.neighborSet v).toFinset.biUnion fun w => (F.neighborSet w).toFinset.erase v : Finset Y) :=
    fun u hu => by
      obtain ⟨huv, -, w, hvw, hwu⟩ := mem_secondNeighborSet.1 hu
      exact mem_coe.2 (mem_biUnion.2 ⟨w, Set.mem_toFinset.2 hvw,
        mem_erase.2 ⟨huv, Set.mem_toFinset.2 hwu⟩⟩)
  have h2 (w : Y) : #(F.neighborSet w).toFinset ≤ Δ := by
    rw [← Set.ncard_eq_toFinset_card']
    exact h w
  refine (Set.ncard_le_ncard h1 (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_biUnion_le_card_mul _ _ (Δ - 1) fun w hw => ?_).trans
    (Nat.mul_le_mul_right _ (h2 v))
  rw [card_erase_of_mem (Set.mem_toFinset.2 (F.adj_symm (Set.mem_toFinset.1 hw)))]
  exact Nat.sub_le_sub_right (h2 w) 1

/-- **Graphs of bounded degree.** Let `r ≥ 2`, `d ≥ 1` and `n ≥ (d + 1)(r - 1)`. Every graph `H` on
the vertices of `Δ_n` of maximum degree at most `Δ` with `Δ(Δ + 1) < b(r)` is a Tverberg graph for
the affine maps `Δ_n → ℝ^d` (Section 1 of arXiv:2611.41670, after Theorem 1.7). -/
theorem isTverbergGraph_affineMaps_of_degree_le {Δ : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hn : (d + 1) * (r - 1) ≤ n) (h : ∀ v, (H.neighborSet v).ncard ≤ Δ)
    (hΔ : Δ * (Δ + 1) < largestPrimePower r) : IsTverbergGraph r (affineMaps n d) H := by
  refine isTverbergGraph_affineMaps_of_local hr hd hn fun v => lt_of_le_of_lt ?_ hΔ
  have h1 := ncard_secondNeighborSet_le h v
  have h2 := h v
  have h3 : Δ * (Δ - 1) + 2 * Δ = Δ * (Δ + 1) := by
    cases Δ
    · rfl
    · simp only [Nat.add_sub_cancel]
      ring
  omega

/-! ### Graphs on some of the vertices -/

/-- **The local criterion for a graph on some of the vertices.** Let `K` be a finite graph with
`|N²(v)| + 2|N(v)| < b(r)` for every vertex `v`, and let `e` be an embedding of its vertices in the
vertices of `Δ_n`, `n ≥ (d + 1)(r - 1)`. The image of `K`, together with the remaining vertices as
isolated vertices, is a Tverberg graph for the affine maps `Δ_n → ℝ^d`. -/
theorem isTverbergGraph_affineMaps_map {V : Type*} {K : SimpleGraph V}
    (e : V ↪ Fin (n + 1)) (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : (d + 1) * (r - 1) ≤ n)
    (h : ∀ v, (secondNeighborSet K v).ncard + 2 * (K.neighborSet v).ncard < largestPrimePower r) :
    IsTverbergGraph r (affineMaps n d) (K.map e) := by
  refine isTverbergGraph_affineMaps_of_local hr hd hn fun x => ?_
  have : Finite V := Finite.of_injective e e.injective
  by_cases hx : x ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hx
    refine lt_of_le_of_lt (Nat.add_le_add ?_ (Nat.mul_le_mul_left 2 ?_)) (h v)
    · rw [← Set.ncard_image_of_injective _ e.injective]
      refine Set.ncard_le_ncard (fun u hu => ?_) (Set.toFinite _)
      obtain ⟨huv, hadj, w, h1, h2⟩ := mem_secondNeighborSet.1 hu
      obtain ⟨v₁, w, h1', hv, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h1
      obtain ⟨w₁, u, h2', hw, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h2
      obtain rfl := e.injective hv
      obtain rfl := e.injective hw
      exact ⟨u, mem_secondNeighborSet.2 ⟨fun h => huv (congrArg e h),
        fun h => hadj ((SimpleGraph.map_adj _ _ _ _).2 ⟨_, _, h, rfl, rfl⟩), _, h1', h2'⟩, rfl⟩
    · rw [← Set.ncard_image_of_injective _ e.injective]
      refine Set.ncard_le_ncard (fun u hu => ?_) (Set.toFinite _)
      obtain ⟨v₁, u, h1, hv, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hu
      obtain rfl := e.injective hv
      exact ⟨u, h1, rfl⟩
  · have h0 (y : Fin (n + 1)) : ¬(K.map e).Adj x y := fun hy => by
      obtain ⟨v, -, -, hv, -⟩ := (SimpleGraph.map_adj _ _ _ _).1 hy
      exact hx ⟨v, hv⟩
    have h1 : (K.map e).neighborSet x = ∅ := Set.eq_empty_of_forall_notMem h0
    have h2 : secondNeighborSet (K.map e) x = ∅ := Set.eq_empty_of_forall_notMem fun u hu => by
      obtain ⟨-, -, w, hw, -⟩ := mem_secondNeighborSet.1 hu
      exact h0 w hw
    rw [h1, h2, Set.ncard_empty]
    exact (largestPrimePower_spec hr).1.pos

/-- The numbers in the local criterion for a graph with decidable adjacency. -/
private theorem ncard_add_eq {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V)
    [DecidableRel K.Adj] (v : V) :
    (secondNeighborSet K v).ncard + 2 * (K.neighborSet v).ncard =
      #{u | u ≠ v ∧ ¬K.Adj v u ∧ ∃ w, K.Adj v w ∧ K.Adj w u} + 2 * #{u | K.Adj v u} := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
  congr 3
  · ext u
    simp [mem_secondNeighborSet]
  · ext u
    simp

/-- **The graph `K_{3,3}`** on six vertices of `Δ_n` is a Tverberg graph for the affine maps
`Δ_n → ℝ^d`, `n ≥ (d + 1)(r - 1)`, if `b(r) ≥ 9` (Section 1 of arXiv:2611.41670, after
Theorem 1.7). -/
theorem isTverbergGraph_completeBipartiteGraph (e : Fin 3 ⊕ Fin 3 ↪ Fin (n + 1)) (hr : 2 ≤ r)
    (hd : 1 ≤ d) (hn : (d + 1) * (r - 1) ≤ n) (hb : 9 ≤ largestPrimePower r) :
    IsTverbergGraph r (affineMaps n d) ((completeBipartiteGraph (Fin 3) (Fin 3)).map e) := by
  refine isTverbergGraph_affineMaps_map e hr hd hn fun v => lt_of_lt_of_le ?_ hb
  have : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := fun a b =>
    inferInstanceAs (Decidable (a.isLeft ∧ b.isRight ∨ a.isRight ∧ b.isLeft))
  rw [ncard_add_eq]
  revert v
  simp only [completeBipartiteGraph_adj]
  decide +kernel

/-- The graph of the `3`-cube: two vertices are adjacent if they differ in one coordinate. -/
def cubeGraph : SimpleGraph (Fin 3 → Bool) where
  Adj x y := #{i | x i ≠ y i} = 1
  symm := ⟨fun x y h => by simpa only [ne_comm] using h⟩
  loopless := ⟨fun x h => by simp at h⟩

instance : DecidableRel cubeGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (#{i | x i ≠ y i} = 1))

/-- **The graph of the `3`-cube** on eight vertices of `Δ_n` is a Tverberg graph for the affine maps
`Δ_n → ℝ^d`, `n ≥ (d + 1)(r - 1)`, if `b(r) ≥ 10` (Section 1 of arXiv:2611.41670, after
Theorem 1.7). -/
theorem isTverbergGraph_cubeGraph (e : (Fin 3 → Bool) ↪ Fin (n + 1)) (hr : 2 ≤ r)
    (hd : 1 ≤ d) (hn : (d + 1) * (r - 1) ≤ n) (hb : 10 ≤ largestPrimePower r) :
    IsTverbergGraph r (affineMaps n d) (cubeGraph.map e) := by
  refine isTverbergGraph_affineMaps_map e hr hd hn fun v => lt_of_lt_of_le ?_ hb
  rw [ncard_add_eq]
  revert v
  decide +kernel

/-- The Petersen graph: the vertices are the subsets of `{0, …, 4}` with two elements, and two
vertices are adjacent if they are disjoint. -/
def petersenGraph : SimpleGraph {s : Finset (Fin 5) // #s = 2} where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have := s.2
    rw [(disjoint_self_iff_empty _).1 h] at this
    simp at this⟩

instance : DecidableRel petersenGraph.Adj := fun s t =>
  inferInstanceAs (Decidable (Disjoint s.1 t.1))

/-- **The Petersen graph** on ten vertices of `Δ_n` is a Tverberg graph for the affine maps
`Δ_n → ℝ^d`, `n ≥ (d + 1)(r - 1)`, if `b(r) ≥ 13` (Section 1 of arXiv:2611.41670, after
Theorem 1.7). -/
theorem isTverbergGraph_petersenGraph (e : {s : Finset (Fin 5) // #s = 2} ↪ Fin (n + 1))
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : (d + 1) * (r - 1) ≤ n) (hb : 13 ≤ largestPrimePower r) :
    IsTverbergGraph r (affineMaps n d) (petersenGraph.map e) := by
  refine isTverbergGraph_affineMaps_map e hr hd hn fun v => lt_of_lt_of_le ?_ hb
  rw [ncard_add_eq]
  revert v
  decide +kernel

end TopComb.TverbergGraphs
