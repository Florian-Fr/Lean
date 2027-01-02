module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.InformationTheory.Hamming
public import TopComb.Hamiltonicity.AlternatingCycles
public import TopComb.Hamiltonicity.MatchingCompletion

/-!
# Hamilton cycles through perfect matchings of cubes

Let `Q 1, …, Q m` be vertex-disjoint cubes of positive dimensions with at least four vertices in
total, and let `M` be a perfect matching of the complete graph on all vertices. If the edges of the
cubes and of `M` form a connected graph, then there is a perfect matching `M'` by edges of the cubes
such that `M ∪ M'` is the set of the edges of a Hamilton cycle. This is a theorem of P. Gregor. For
one cube every `M` has this property, which is a theorem of J. Fink.

## Main results

* `TopComb.Hamiltonicity.isSplittable_Icc`: intervals of positive length in the lattice of finite
  sets are splittable in the cover graph.
* `TopComb.Hamiltonicity.cubesGraph`: the disjoint union of cubes.
* `TopComb.Hamiltonicity.exists_isHamiltonianCycle_cubes`: **Gregor's theorem.**

## References

* J. Fink, *Perfect matchings extend to Hamilton cycles in hypercubes*, J. Combin. Theory Ser. B 97
  (2007), 1074–1076.
* P. Gregor, *Perfect matchings extending on subcubes to Hamiltonian cycles of hypercubes*, Discrete
  Math. 309 (2009), 1711–1713.
-/

@[expose] public section

open Finset SimpleGraph

namespace TopComb.Hamiltonicity

/-- **Cubes are splittable.** Intervals `[R, F]`, `R ⊂ F`, of the lattice of finite sets are
splittable in the cover graph: two different sets in the interval are separated by an element `a`
that belongs to one of them, and the sets with and without `a` are intervals. -/
theorem isSplittable_Icc {α : Type*} [DecidableEq α] {R F : Finset α} (h : R ⊂ F) :
    IsSplittable (hasse (Finset α)) (Icc R F) := by
  induction hn : #(F \ R) using Nat.strong_induction_on generalizing R F with
  | _ n ih =>
  subst hn
  have hsub := h.1
  have hcard : #(F \ R) = #F - #R := card_sdiff_of_subset hsub
  have hlt := card_lt_card h
  by_cases h1 : #(F \ R) = 1
  · obtain ⟨a, ha⟩ := card_eq_one.1 h1
    have haR : a ∉ R := (mem_sdiff.1 (ha ▸ mem_singleton_self a)).2
    have hF : F = insert a R := by
      rw [← union_sdiff_of_subset hsub, ha, union_comm]
      rfl
    have hI : Icc R F = {R, F} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · simp [insert_subset_iff, hsub]
      · rw [card_Icc_finset hsub, ← hcard, h1, card_pair h.ne, pow_one]
    rw [hI]
    exact .edge (hasse_adj.2 (.inl (hF ▸ covBy_insert haR)))
  · refine .of_forall ?_ fun x hx y hy hxy => ?_
    · rw [card_Icc_finset hsub]
      exact (even_two).pow_of_ne_zero (by omega)
    rw [mem_Icc] at hx hy
    -- the two parts for an element `a`
    have key : ∀ a ∈ F, a ∉ R → IsSplittable (hasse (Finset α)) (Icc (insert a R) F) ∧
        IsSplittable (hasse (Finset α)) (Icc R (F.erase a)) ∧
          Icc R F \ Icc (insert a R) F = Icc R (F.erase a) ∧
            Icc R F \ Icc R (F.erase a) = Icc (insert a R) F := fun a haF haR => by
      have hc1 : #(F \ insert a R) < #(F \ R) := by
        rw [sdiff_insert]
        exact card_erase_lt_of_mem (mem_sdiff.2 ⟨haF, haR⟩)
      have hc2 : #(F.erase a \ R) < #(F \ R) := by
        rw [erase_sdiff_comm]
        exact card_erase_lt_of_mem (mem_sdiff.2 ⟨haF, haR⟩)
      have h2 : #(insert a R) = #R + 1 := card_insert_of_notMem haR
      have h3 : #(F.erase a) + 1 = #F := card_erase_add_one haF
      refine ⟨ih _ hc1 ((insert_subset haF hsub).ssubset_of_ne fun h => ?_) rfl,
        ih _ hc2 ((subset_erase.2 ⟨hsub, haR⟩).ssubset_of_ne fun h => ?_) rfl, ?_, ?_⟩
      · rw [h] at h2
        omega
      · rw [← h] at h3
        omega
      · ext z
        simp only [mem_sdiff, mem_Icc, insert_subset_iff, subset_erase]
        tauto
      · ext z
        simp only [mem_sdiff, mem_Icc, insert_subset_iff, subset_erase]
        tauto
    obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ x ↔ a ∈ y) := by
      by_contra! hno
      exact hxy (Finset.ext hno)
    have haF : a ∈ F := by
      by_contra haF
      exact ha (iff_of_false (fun h => haF (hx.2 h)) fun h => haF (hy.2 h))
    have haR : a ∉ R := fun haR => ha (iff_of_true (hx.1 haR) (hy.1 haR))
    obtain ⟨k1, k2, k3, k4⟩ := key a haF haR
    by_cases hax : a ∈ x
    · have hay : a ∉ y := fun h => ha (iff_of_true hax h)
      refine ⟨Icc (insert a R) F, Icc_subset_Icc (subset_insert a R) le_rfl, ?_, ?_, k1, k3 ▸ k2⟩
      · exact mem_Icc.2 ⟨insert_subset hax hx.1, hx.2⟩
      · exact fun h => hay ((mem_Icc.1 h).1 (mem_insert_self a R))
    · have hay : a ∈ y := by
        by_contra h
        exact ha (iff_of_false hax h)
      refine ⟨Icc R (F.erase a), Icc_subset_Icc le_rfl (erase_subset a F), ?_, ?_, k2, k4 ▸ k1⟩
      · exact mem_Icc.2 ⟨hx.1, subset_erase.2 ⟨hx.2, hax⟩⟩
      · exact fun h => (subset_erase.1 (mem_Icc.1 h).2).2 hay

/-- **The disjoint union of cubes** of dimensions `d i`. The vertices of the cube `i` are the
vectors of length `d i` with entries in `Bool`, and two vectors are adjacent if they differ in
exactly one coordinate. -/
def cubesGraph {ι : Type*} (d : ι → ℕ) : SimpleGraph (Σ i, Fin (d i) → Bool) where
  Adj x y := ∃ i, ∃ a b : Fin (d i) → Bool, x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧ hammingDist a b = 1
  symm := ⟨fun _ _ ⟨i, a, b, h1, h2, h⟩ => ⟨i, b, a, h2, h1, hammingDist_comm a b ▸ h⟩⟩
  loopless := ⟨fun _ ⟨i, a, b, h1, h2, h⟩ => by
    obtain rfl : a = b := by simpa using h1.symm.trans h2
    simp at h⟩

/-- The vertex set of a cube of positive dimension is splittable. -/
theorem isSplittable_cube {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {i : ι} (hi : 1 ≤ d i) :
    IsSplittable (cubesGraph d) (univ.map ⟨Sigma.mk (β := fun i => Fin (d i) → Bool) i,
      sigma_mk_injective⟩) := by
  classical
  let f : Finset (Fin (d i)) ↪ Σ i, Fin (d i) → Bool :=
    ⟨fun T => ⟨i, fun j => decide (j ∈ T)⟩, fun T T' h => by
      have h1 := sigma_mk_injective h
      ext j
      simpa using congrFun h1 j⟩
  have h := (isSplittable_Icc (R := (∅ : Finset (Fin (d i)))) (F := univ) (by
    rw [empty_ssubset, univ_nonempty_iff]
    exact ⟨⟨0, hi⟩⟩)).map (H := cubesGraph d) f fun T _ T' _ hT => by
      have key : ∀ T T' : Finset (Fin (d i)), T ⋖ T' → (cubesGraph d).Adj (f T) (f T') := by
        intro T T' h
        obtain ⟨a, ha, rfl⟩ := covBy_iff_exists_insert.1 h
        refine ⟨i, _, _, rfl, rfl, card_eq_one.2 ⟨a, ?_⟩⟩
        ext j
        by_cases hj : j = a
        · subst hj
          simp [ha]
        · simp [hj]
      exact (hasse_adj.1 hT).elim (key T T') fun h => (key T' T h).symm
  convert h using 1
  ext ⟨j, a⟩
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_Icc, f]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨univ.filter fun j => b j = true, ⟨empty_subset _, subset_univ _⟩, by
      rw [← hb]
      exact congrArg (Sigma.mk i) (funext fun j => by simp)⟩
  · rintro ⟨T, -, hT⟩
    exact ⟨_, hT⟩

/-- A perfect matching as an involution: the partner of every vertex. -/
theorem exists_partner {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ σ : V → V, Function.Involutive σ ∧ (∀ v, σ v ≠ v) ∧ ∀ v w, M.Adj v w ↔ w = σ v := by
  have h0 : ∀ v, ∃ w, M.Adj v w ∧ ∀ u, M.Adj v u → u = w := fun v => hM.1 (hM.2 v)
  choose σ hσ huniq using h0
  have h : ∀ v w, M.Adj v w ↔ w = σ v := fun v w => ⟨huniq v w, fun h => h ▸ hσ v⟩
  exact ⟨σ, fun v => (huniq _ _ (hσ v).symm).symm, fun v => (M.adj_sub (hσ v)).ne', h⟩

/-- **Gregor's theorem** (P. Gregor, 2009). Let `E` be a graph on `V` that is the disjoint union of
finitely many cubes of positive dimensions, with at least four vertices in total, and let `M` be a
perfect matching of the complete graph on `V`. If the edges of `E` and of `M` form a connected
graph, then there is a perfect matching `M'` of `E` such that `M ∪ M'` is the edge set of a Hamilton
cycle. -/
theorem exists_isHamiltonianCycle_cubes {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {d : ι → ℕ} (hd : ∀ i, 1 ≤ d i) {E : SimpleGraph V} (φ : cubesGraph d ≃g E)
    (hcard : 4 ≤ Fintype.card V) {M : (⊤ : SimpleGraph V).Subgraph} (hM : M.IsPerfectMatching)
    (hcon : (E ⊔ M.spanningCoe).Connected) :
    ∃ M' : E.Subgraph, M'.IsPerfectMatching ∧
      ∃ (v : V) (p : (M.spanningCoe ⊔ M'.spanningCoe).Walk v v), p.IsHamiltonianCycle ∧
        {e | e ∈ p.edges} = M.edgeSet ∪ M'.edgeSet := by
  classical
  obtain ⟨σ, hσ, hne, hMσ⟩ := exists_partner hM
  let c : ι → Finset (Σ i, Fin (d i) → Bool) := fun i =>
    univ.map ⟨Sigma.mk (β := fun i => Fin (d i) → Bool) i, sigma_mk_injective⟩
  have hc : ∀ i x, x ∈ c i ↔ x.1 = i := by
    rintro i ⟨j, a⟩
    simp only [c, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, hb⟩
      exact (congrArg Sigma.fst hb).symm
    · rintro rfl
      exact ⟨a, rfl⟩
  have hcφ : ∀ i v, v ∈ (c i).map φ.toEquiv.toEmbedding ↔ (φ.symm v).1 = i := fun i v => by
    rw [mem_map_equiv, hc]
    rfl
  obtain ⟨τ, hτ, hτE, -, hclosed⟩ := exists_matching_of_blocks (G := E)
    (B := fun i => (c i).map φ.toEquiv.toEmbedding)
    (fun i => (isSplittable_cube d (hd i)).map _ fun a _ b _ h => φ.map_adj_iff.2 h)
    (fun i j hij => disjoint_left.2 fun v hv hv' => hij (by
      rw [hcφ] at hv hv'
      exact hv.symm.trans hv'))
    (fun v => ⟨(φ.symm v).1, (hcφ _ _).2 rfl⟩) hσ hne fun C hC hB => by
      -- a closed set is a union of components of the graph
      have hadj : ∀ u v, (E ⊔ M.spanningCoe).Adj u v → u ∈ C → v ∈ C := by
        rintro u v (h | h) hu
        · obtain ⟨i, a, b, h1, h2, -⟩ := φ.symm.map_adj_iff.2 h
          have hu' : u ∈ (c i).map φ.toEquiv.toEmbedding := (hcφ _ _).2 (by rw [h1])
          have hv' : v ∈ (c i).map φ.toEquiv.toEmbedding := (hcφ _ _).2 (by rw [h2])
          rcases hB i with h | h
          · exact h hv'
          · exact absurd hu (disjoint_left.1 h hu')
        · rw [(hMσ u v).1 h]
          exact hC u hu
      refine C.eq_empty_or_nonempty.imp id fun ⟨u, hu⟩ => eq_univ_of_forall fun v => ?_
      obtain ⟨w⟩ := hcon.preconnected u v
      induction w with
      | nil => exact hu
      | cons h _ ih => exact ih (hadj _ _ h hu)
  have hτne : ∀ v, τ v ≠ v := fun v => (hτE v).ne'
  let M' : E.Subgraph :=
    { verts := Set.univ
      Adj := fun a b => b = τ a
      adj_sub := fun {a b} h => h ▸ hτE a
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun a b h => by rw [h]; exact (hτ a).symm⟩ }
  have hM' : M'.IsPerfectMatching := ⟨fun v _ => ⟨τ v, rfl, fun _ h => h⟩, fun v => Set.mem_univ v⟩
  have hV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p, hp, -, -, he⟩ := exists_isHamiltonianCycle (H := M.spanningCoe ⊔ M'.spanningCoe) hσ hτ
    (fun v => .inl ((hMσ v _).2 rfl)) (fun v => .inr rfl) hclosed (by omega) hV.some
  refine ⟨M', hM', _, p, hp, Set.ext fun e => ?_⟩
  rw [Set.mem_ofPred_eq, he]
  induction e with
  | h a b =>
    change _ ↔ M.Adj a b ∨ b = τ a
    rw [hMσ]
    constructor
    · rintro ⟨u, h | h⟩
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl rfl
        · exact .inl (hσ _).symm
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr rfl
        · exact .inr (hτ _).symm
    · rintro (rfl | rfl)
      · exact ⟨a, .inl rfl⟩
      · exact ⟨a, .inr rfl⟩

end TopComb.Hamiltonicity
