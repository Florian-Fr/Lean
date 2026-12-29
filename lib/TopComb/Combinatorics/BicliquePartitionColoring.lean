module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The chromatic number of a disjoint union of complete bipartite graphs

Let `f(k)` be the largest chromatic number of a graph whose edge set can be partitioned into at most
`k` complete bipartite graphs (`maxChromatic k`). N. Alon, M. Saks and P. Seymour asked whether
`f(k) = k + 1`; H. Huang and B. Sudakov showed that `f(k)` is larger for some `k`. This file
contains the upper bounds of J. Fox:

* `maxChromatic_succ_le`: `f(k + 1) ≤ f(k) + f(⌊k / 4⌋)`,
* `maxChromatic_le_two_rpow`: `f(k) ≤ 2 ^ ((log₂ (4 k)) ^ 2 / 4)` for `k ≥ 1`.

A family of complete bipartite graphs is given by its parts `A i` and `B i`. Empty parts are
allowed, so that a family indexed by `Fin k` describes at most `k` complete bipartite graphs. The
number `maxChromatic k` is defined with finite graphs. The supremum is attained
(`exists_chromaticNumber_eq_maxChromatic`), and the bound holds for all graphs, finite or not
(`IsBicliquePartition.colorable_maxChromatic`).

For the recursion let `H_1, …, H_{k + 1}` be the bipartite graphs, with parts `A_i` and `B_i`. If
`H_i` has an edge inside a part of `H_j`, then `H_j` has no edge inside a part of `H_i`
(`IsBicliquePartition.not_hasEdge_of_hasEdge`). By averaging, there is a `j` such that at most
`k / 2` of the graphs have an edge inside a part of `H_j`. No graph has edges inside both parts
(`IsBicliquePartition.not_hasEdge_both`), so some part of `H_j` contains edges of at most `k / 4` of
the graphs. This part and its complement are coloured with different colours.

## References

* J. Fox, *A note on the Alon-Saks-Seymour problem*, arXiv:2605.28915.
-/

@[expose] public section

namespace TopComb.BicliquePartition

open Finset

variable {V W ι κ : Type*}

/-- Adjacency in the complete bipartite graph with parts `A` and `B`. -/
def BicliqueAdj (A B : Set V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

theorem BicliqueAdj.symm {A B : Set V} {u v : V} (h : BicliqueAdj A B u v) :
    BicliqueAdj A B v u :=
  (Or.symm h).imp And.symm And.symm

/-- The edge set of the graph `G` is the disjoint union of the edge sets of the complete bipartite
graphs with parts `A i` and `B i`. Parts may be empty. -/
structure IsBicliquePartition (G : SimpleGraph V) (A B : ι → Set V) : Prop where
  /-- The two parts of each bipartite graph are disjoint. -/
  disjoint : ∀ i, Disjoint (A i) (B i)
  /-- The edges of `G` are the edges of the bipartite graphs. -/
  adj_iff : ∀ u v, G.Adj u v ↔ ∃ i, BicliqueAdj (A i) (B i) u v
  /-- No edge belongs to two of the bipartite graphs. -/
  unique : ∀ u v i j, BicliqueAdj (A i) (B i) u v → BicliqueAdj (A j) (B j) u v → i = j

/-- The edge set of `G` can be partitioned into at most `k` complete bipartite graphs. -/
def HasBicliquePartition (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ A B : Fin k → Set V, IsBicliquePartition G A B

/-- The largest chromatic number of a finite graph whose edge set can be partitioned into at most
`k` complete bipartite graphs. -/
noncomputable def maxChromatic (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
    HasBicliquePartition G k ∧ G.chromaticNumber = n}

/-- The complete bipartite graph with parts `A` and `B` has an edge with both ends in `S`. -/
def HasEdge (A B S : Set V) : Prop :=
  (A ∩ S).Nonempty ∧ (B ∩ S).Nonempty

namespace IsBicliquePartition

variable {G : SimpleGraph V} {A B : ι → Set V}

/-- Pulling back a partition into complete bipartite graphs along a map. -/
theorem comap (h : IsBicliquePartition G A B) (f : W → V) :
    IsBicliquePartition (G.comap f) (fun i ↦ f ⁻¹' A i) (fun i ↦ f ⁻¹' B i) where
  disjoint i := (h.disjoint i).preimage f
  adj_iff u v := h.adj_iff (f u) (f v)
  unique u v := h.unique (f u) (f v)

/-- Bipartite graphs without edges can be left out. -/
theorem restrict (h : IsBicliquePartition G A B) (e : κ → ι) (he : Function.Injective e)
    (hs : ∀ i, (A i).Nonempty → (B i).Nonempty → i ∈ Set.range e) :
    IsBicliquePartition G (A ∘ e) (B ∘ e) where
  disjoint i := h.disjoint (e i)
  adj_iff u v := by
    rw [h.adj_iff]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, rfl⟩ : i ∈ Set.range e := by
        rcases hi with hi | hi
        · exact hs i ⟨_, hi.1⟩ ⟨_, hi.2⟩
        · exact hs i ⟨_, hi.2⟩ ⟨_, hi.1⟩
      exact ⟨j, hi⟩
    · rintro ⟨j, hj⟩
      exact ⟨e j, hj⟩
  unique u v i j hi hj := he (h.unique u v _ _ hi hj)

/-- A partition into complete bipartite graphs indexed by a type with at most `k` elements. -/
theorem hasBicliquePartition [Fintype ι] (h : IsBicliquePartition G A B) {k : ℕ}
    (hk : Fintype.card ι ≤ k) : HasBicliquePartition G k := by
  classical
  let e : ι ↪ Fin k := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hk)
  have key : ∀ (C : ι → Set V) (a : Fin k) (x : V),
      x ∈ (⋃ (i : ι) (_ : e i = a), C i) ↔ ∃ i, e i = a ∧ x ∈ C i := by simp
  have adj : ∀ a u v, BicliqueAdj (⋃ (i : ι) (_ : e i = a), A i) (⋃ (i : ι) (_ : e i = a), B i) u v
      ↔ ∃ i, e i = a ∧ BicliqueAdj (A i) (B i) u v := by
    intro a u v
    unfold BicliqueAdj
    simp only [key]
    constructor
    · rintro (⟨⟨i, hi, hu⟩, j, hj, hv⟩ | ⟨⟨i, hi, hu⟩, j, hj, hv⟩) <;>
        obtain rfl := e.injective (hi.trans hj.symm)
      · exact ⟨i, hi, .inl ⟨hu, hv⟩⟩
      · exact ⟨i, hi, .inr ⟨hu, hv⟩⟩
    · rintro ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact .inl ⟨⟨i, hi, hu⟩, i, hi, hv⟩
      · exact .inr ⟨⟨i, hi, hu⟩, i, hi, hv⟩
  refine ⟨fun a ↦ ⋃ (i : ι) (_ : e i = a), A i, fun a ↦ ⋃ (i : ι) (_ : e i = a), B i, ?_, ?_, ?_⟩
  · intro a
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, hx⟩ := (key A a x).1 hx
    obtain ⟨j, hj, hx'⟩ := (key B a x).1 hx'
    obtain rfl := e.injective (hi.trans hj.symm)
    exact Set.disjoint_left.1 (h.disjoint i) hx hx'
  · intro u v
    simp only [adj, h.adj_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, i, rfl, hi⟩, fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  · intro u v a b ha hb
    obtain ⟨i, rfl, hi⟩ := (adj a u v).1 ha
    obtain ⟨j, rfl, hj⟩ := (adj b u v).1 hb
    rw [h.unique u v i j hi hj]

/-- Two vertices that lie in the same parts are not adjacent. -/
theorem not_adj_of_forall_iff (h : IsBicliquePartition G A B) {u v : V}
    (hA : ∀ i, u ∈ A i ↔ v ∈ A i) (hB : ∀ i, u ∈ B i ↔ v ∈ B i) : ¬G.Adj u v := by
  rw [h.adj_iff]
  rintro ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · exact Set.disjoint_left.1 (h.disjoint i) hu ((hB i).2 hv)
  · exact Set.disjoint_left.1 (h.disjoint i) ((hA i).2 hv) hu

/-- No complete bipartite graph of the partition has edges inside both parts of another one. -/
theorem not_hasEdge_both (h : IsBicliquePartition G A B) {i j : ι} (hij : i ≠ j)
    (ha : HasEdge (A i) (B i) (A j)) : ¬HasEdge (A i) (B i) (B j) := by
  obtain ⟨⟨a, ha, haj⟩, -⟩ := ha
  rintro ⟨-, b, hb, hbj⟩
  exact hij (h.unique a b i j (.inl ⟨ha, hb⟩) (.inl ⟨haj, hbj⟩))

/-- If one complete bipartite graph of the partition has an edge inside a part of another one, then
the second has no edge inside a part of the first. -/
theorem not_hasEdge_of_hasEdge (h : IsBicliquePartition G A B) {i j : ι} (hij : i ≠ j)
    (h₁ : HasEdge (A i) (B i) (A j) ∨ HasEdge (A i) (B i) (B j)) :
    ¬(HasEdge (A j) (B j) (A i) ∨ HasEdge (A j) (B j) (B i)) := by
  rintro h₂
  rcases h₁ with ⟨⟨a, ha, haj⟩, b, hb, hbj⟩ | ⟨⟨a, ha, haj⟩, b, hb, hbj⟩ <;>
    rcases h₂ with ⟨⟨c, hc, hci⟩, d, hd, hdi⟩ | ⟨⟨c, hc, hci⟩, d, hd, hdi⟩
  · exact hij (h.unique d b i j (.inl ⟨hdi, hb⟩) (.inr ⟨hd, hbj⟩))
  · exact hij (h.unique a d i j (.inl ⟨ha, hdi⟩) (.inl ⟨haj, hd⟩))
  · exact hij (h.unique c b i j (.inl ⟨hci, hb⟩) (.inl ⟨hc, hbj⟩))
  · exact hij (h.unique a c i j (.inl ⟨ha, hci⟩) (.inr ⟨haj, hc⟩))

end IsBicliquePartition

/-! ### The maximum -/

theorem bddAbove_chromaticNumber (k : ℕ) :
    BddAbove {n : ℕ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      HasBicliquePartition G k ∧ G.chromaticNumber = n} := by
  classical
  refine ⟨Fintype.card (Fin k → Prop × Prop), ?_⟩
  rintro n ⟨m, G, ⟨A, B, h⟩, hn⟩
  have c : G.Coloring (Fin k → Prop × Prop) :=
    .mk (fun v i ↦ (v ∈ A i, v ∈ B i)) fun {u v} huv heq ↦
      h.not_adj_of_forall_iff (fun i ↦ iff_of_eq (congrArg Prod.fst (congrFun heq i)))
        (fun i ↦ iff_of_eq (congrArg Prod.snd (congrFun heq i))) huv
  have := c.colorable.chromaticNumber_le
  rw [hn] at this
  exact_mod_cast this

/-- **The maximum bounds all graphs**: a graph, finite or not, whose edge set can be partitioned
into at most `k` complete bipartite graphs has a proper colouring with `maxChromatic k` colours. -/
theorem HasBicliquePartition.colorable_maxChromatic {G : SimpleGraph V} {k : ℕ}
    (h : HasBicliquePartition G k) : G.Colorable (maxChromatic k) := by
  classical
  obtain ⟨A, B, h⟩ := h
  let t : V → (Fin k → Prop × Prop) := fun v i ↦ (v ∈ A i, v ∈ B i)
  let e := Fintype.equivFin (Set.range t)
  let r : Fin (Fintype.card (Set.range t)) → V := fun a ↦ (e.symm a).2.choose
  have hr : ∀ a, t (r a) = e.symm a := fun a ↦ (e.symm a).2.choose_spec
  let s : V → Fin (Fintype.card (Set.range t)) := fun v ↦ e ⟨t v, v, rfl⟩
  have hs : ∀ v, t (r (s v)) = t v := fun v ↦ by rw [hr]; simp [s]
  have hA : ∀ v i, r (s v) ∈ A i ↔ v ∈ A i := fun v i ↦
    iff_of_eq (congrArg Prod.fst (congrFun (hs v) i))
  have hB : ∀ v i, r (s v) ∈ B i ↔ v ∈ B i := fun v i ↦
    iff_of_eq (congrArg Prod.snd (congrFun (hs v) i))
  let φ : G →g G.comap r := ⟨s, fun {u v} huv ↦ by
    obtain ⟨i, hi⟩ := (h.adj_iff u v).1 huv
    refine (h.adj_iff _ _).2 ⟨i, ?_⟩
    simpa only [BicliqueAdj, hA, hB] using hi⟩
  refine SimpleGraph.Colorable.of_hom φ ?_
  have hfin : (G.comap r).Colorable (Fintype.card (Fin (Fintype.card (Set.range t)))) :=
    (G.comap r).colorable_of_fintype
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (SimpleGraph.chromaticNumber_ne_top_iff_exists.2
    ⟨_, hfin⟩)
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, ← hn]
  exact_mod_cast le_csSup (bddAbove_chromaticNumber k) ⟨_, _, ⟨_, _, h.comap r⟩, hn.symm⟩

theorem IsBicliquePartition.colorable_maxChromatic [Fintype ι] {G : SimpleGraph V}
    {A B : ι → Set V} (h : IsBicliquePartition G A B) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    G.Colorable (maxChromatic k) :=
  (h.hasBicliquePartition hk).colorable_maxChromatic

theorem hasBicliquePartition_bot (k : ℕ) : HasBicliquePartition (⊥ : SimpleGraph V) k :=
  ⟨fun _ ↦ ∅, fun _ ↦ ∅, by simp, by simp [BicliqueAdj], by simp [BicliqueAdj]⟩

/-- **The maximum is attained** by a finite graph. -/
theorem exists_chromaticNumber_eq_maxChromatic (k : ℕ) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      HasBicliquePartition G k ∧ G.chromaticNumber = maxChromatic k := by
  refine Nat.sSup_mem (s := {n : ℕ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
    HasBicliquePartition G k ∧ G.chromaticNumber = n}) ?_ (bddAbove_chromaticNumber k)
  exact ⟨1, 1, ⊥, hasBicliquePartition_bot k, by simp [SimpleGraph.chromaticNumber_bot]⟩

theorem maxChromatic_le_iff {k n : ℕ} : maxChromatic k ≤ n ↔
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)), HasBicliquePartition G k → G.Colorable n := by
  constructor
  · intro h m G hG
    exact hG.colorable_maxChromatic.mono h
  · intro h
    obtain ⟨m, G, hG, hn⟩ := exists_chromaticNumber_eq_maxChromatic k
    have := (h m G hG).chromaticNumber_le
    rw [hn] at this
    exact_mod_cast this

/-- The maximum is monotone. -/
theorem maxChromatic_mono : Monotone maxChromatic := fun _ _ hkl ↦
  maxChromatic_le_iff.2 fun _ _ ⟨_, _, h⟩ ↦ h.colorable_maxChromatic (by simpa using hkl)

/-- The convention `f(0) = 1` holds for the definition. -/
theorem maxChromatic_zero : maxChromatic 0 = 1 := by
  refine le_antisymm (maxChromatic_le_iff.2 ?_) ?_
  · rintro m G ⟨A, B, h⟩
    refine ⟨.mk (fun _ ↦ 0) fun {u v} huv ↦ ?_⟩
    obtain ⟨i, -⟩ := (h.adj_iff u v).1 huv
    exact i.elim0
  · have h := (hasBicliquePartition_bot (V := Fin 1) 0).colorable_maxChromatic
    have := h.chromaticNumber_le
    rw [SimpleGraph.chromaticNumber_bot] at this
    exact_mod_cast this

/-- The edges of the complete graph on `k + 1` vertices can be partitioned into `k` stars. -/
theorem succ_le_maxChromatic (k : ℕ) : k + 1 ≤ maxChromatic k := by
  have h : IsBicliquePartition (⊤ : SimpleGraph (Fin (k + 1)))
      (fun i : Fin k ↦ {i.castSucc}) (fun i ↦ Set.Ioi i.castSucc) := by
    refine ⟨fun i ↦ by simp, fun u v ↦ ?_, fun u v i j ↦ ?_⟩
    · simp only [SimpleGraph.top_adj, BicliqueAdj, Set.mem_singleton_iff, Set.mem_Ioi]
      constructor
      · intro huv
        rcases lt_or_gt_of_ne huv with h | h
        · exact ⟨u.castLT (by omega), .inl ⟨rfl, h⟩⟩
        · exact ⟨v.castLT (by omega), .inr ⟨h, rfl⟩⟩
      · rintro ⟨i, ⟨rfl, h⟩ | ⟨h, rfl⟩⟩
        exacts [h.ne, h.ne']
    · simp only [BicliqueAdj, Set.mem_singleton_iff, Set.mem_Ioi]
      rintro (⟨rfl, h⟩ | ⟨h, rfl⟩) (⟨h', h''⟩ | ⟨h', h''⟩)
      · simpa using h'
      · subst h''; exact absurd h (not_lt.2 h'.le)
      · subst h'; exact absurd h (not_lt.2 h''.le)
      · simpa using h''
  have := (h.colorable_maxChromatic (k := k) (by simp)).chromaticNumber_le
  rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin] at this
  exact_mod_cast this

/-! ### The recursion -/

/-- A graph is coloured by colouring a set of vertices and its complement with different colours. -/
theorem colorable_add {G : SimpleGraph V} (S : Set V) {m n : ℕ}
    (hS : (G.comap ((↑) : S → V)).Colorable m)
    (hS' : (G.comap ((↑) : (Sᶜ : Set V) → V)).Colorable n) : G.Colorable (m + n) := by
  classical
  obtain ⟨c⟩ := hS
  obtain ⟨d⟩ := hS'
  let C : G.Coloring (Fin m ⊕ Fin n) :=
    .mk (fun v ↦ if h : v ∈ S then .inl (c ⟨v, h⟩) else .inr (d ⟨v, h⟩)) fun {u v} huv ↦ by
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, dite_true, dite_false,
        ne_eq, reduceCtorEq, not_false_eq_true, Sum.inl.injEq, Sum.inr.injEq]
      · exact c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv
      · exact d.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv
  simpa using C.colorable

/-- The part of a graph on a set `S` that contains edges of at most `n` of the complete bipartite
graphs. -/
theorem IsBicliquePartition.colorable_comap {G : SimpleGraph V} {A B : ι → Set V}
    (h : IsBicliquePartition G A B) (S : Set V) (s : Finset ι) {n : ℕ} (hs : #s ≤ n)
    (hS : ∀ i, HasEdge (A i) (B i) S → i ∈ s) :
    (G.comap ((↑) : S → V)).Colorable (maxChromatic n) := by
  refine ((h.comap ((↑) : S → V)).restrict ((↑) : s → ι) Subtype.val_injective ?_
    ).colorable_maxChromatic (by simpa using hs)
  rintro i ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨⟨i, hS i ⟨⟨a, ha, a.2⟩, b, hb, b.2⟩⟩, rfl⟩

/-- One of the complete bipartite graphs has a part that contains edges of at most a quarter of the
others. -/
theorem IsBicliquePartition.exists_part {G : SimpleGraph V} {k : ℕ} {A B : Fin (k + 1) → Set V}
    (h : IsBicliquePartition G A B) : ∃ (j : Fin (k + 1)) (S : Set V) (s : Finset (Fin (k + 1))),
      (S = A j ∨ S = B j) ∧ #s ≤ k / 4 ∧ ∀ i, HasEdge (A i) (B i) S → i ∈ s := by
  classical
  let a : Fin (k + 1) → Finset (Fin (k + 1)) := fun j ↦ {i | HasEdge (A i) (B i) (A j)}
  let b : Fin (k + 1) → Finset (Fin (k + 1)) := fun j ↦ {i | HasEdge (A i) (B i) (B j)}
  have haj : ∀ j, j ∉ a j := by
    intro j hj
    obtain ⟨-, x, hx, hx'⟩ := (mem_filter.1 hj).2
    exact Set.disjoint_left.1 (h.disjoint j) hx' hx
  have hbj : ∀ j, j ∉ b j := by
    intro j hj
    obtain ⟨⟨x, hx, hx'⟩, -⟩ := (mem_filter.1 hj).2
    exact Set.disjoint_left.1 (h.disjoint j) hx hx'
  have hab : ∀ j, #(a j) + #(b j) = #{i | i ∈ a j ∨ i ∈ b j} := by
    intro j
    rw [← card_union_of_disjoint]
    · congr 1; ext; simp
    · rw [Finset.disjoint_left]
      intro i hi hi'
      have hij : i ≠ j := by
        rintro rfl
        exact haj i hi
      exact h.not_hasEdge_both hij (mem_filter.1 hi).2 (mem_filter.1 hi').2
  -- the auxiliary directed graph has at most `k (k + 1) / 2` edges
  have hsum : 2 * ∑ j, (#(a j) + #(b j)) ≤ (k + 1) * k := by
    have h₁ : ∑ j, (#(a j) + #(b j)) =
        #{p : Fin (k + 1) × Fin (k + 1) | p.2 ∈ a p.1 ∨ p.2 ∈ b p.1} := by
      simp_rw [hab, card_filter, ← univ_product_univ, sum_product]
    have h₂ : #{p : Fin (k + 1) × Fin (k + 1) | p.2 ∈ a p.1 ∨ p.2 ∈ b p.1} =
        #{p : Fin (k + 1) × Fin (k + 1) | p.1 ∈ a p.2 ∨ p.1 ∈ b p.2} :=
      card_equiv (Equiv.prodComm _ _) (by simp)
    have h₃ : Disjoint ({p | p.2 ∈ a p.1 ∨ p.2 ∈ b p.1} : Finset (Fin (k + 1) × Fin (k + 1)))
        ({p | p.1 ∈ a p.2 ∨ p.1 ∈ b p.2} : Finset (Fin (k + 1) × Fin (k + 1))) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ hp hq
      simp only [mem_filter, mem_univ, true_and] at hp hq
      have hij : j ≠ i := by
        rintro rfl
        exact hp.elim (haj _) (hbj _)
      simp only [a, b, mem_filter, mem_univ, true_and] at hp hq
      exact h.not_hasEdge_of_hasEdge hij hp hq
    have h₄ : ({p | p.2 ∈ a p.1 ∨ p.2 ∈ b p.1} : Finset (Fin (k + 1) × Fin (k + 1))) ∪
        ({p | p.1 ∈ a p.2 ∨ p.1 ∈ b p.2} : Finset (Fin (k + 1) × Fin (k + 1))) ⊆ univ.offDiag := by
      intro ⟨i, j⟩ hp
      simp only [mem_union, mem_filter, mem_univ, true_and] at hp
      simp only [mem_offDiag, mem_univ, true_and]
      rintro rfl
      simp [haj, hbj] at hp
    have h₅ := card_le_card h₄
    rw [card_union_of_disjoint h₃, ← h₂, ← h₁, offDiag_card] at h₅
    simp only [card_univ, Fintype.card_fin] at h₅
    have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
      rw [Nat.mul_succ, Nat.add_sub_cancel]
    omega
  obtain ⟨j, hj⟩ : ∃ j, 2 * (#(a j) + #(b j)) ≤ k := by
    by_contra! hcon
    have : ∑ _j : Fin (k + 1), (k + 1) ≤ ∑ j, 2 * (#(a j) + #(b j)) :=
      sum_le_sum fun j _ ↦ hcon j
    rw [← mul_sum] at this
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  rcases le_total #(a j) #(b j) with hle | hle
  · exact ⟨j, A j, a j, .inl rfl, by omega, fun i hi ↦ by simpa [a] using hi⟩
  · exact ⟨j, B j, b j, .inr rfl, by omega, fun i hi ↦ by simpa [b] using hi⟩

/-- **The recursion**, Theorem 1 of J. Fox, *A note on the Alon-Saks-Seymour problem*,
arXiv:2605.28915: `f(k + 1) ≤ f(k) + f(⌊k / 4⌋)` for the largest chromatic number `f(k)` of a graph
whose edge set can be partitioned into at most `k` complete bipartite graphs. -/
theorem maxChromatic_succ_le (k : ℕ) :
    maxChromatic (k + 1) ≤ maxChromatic k + maxChromatic (k / 4) := by
  classical
  refine maxChromatic_le_iff.2 ?_
  rintro m G ⟨A, B, h⟩
  obtain ⟨j, S, s, hS, hs, hsS⟩ := h.exists_part
  rw [add_comm]
  refine colorable_add S (h.colorable_comap S s hs hsS)
    (h.colorable_comap Sᶜ (univ.erase j) (by simp) ?_)
  rintro i ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩
  rw [mem_erase]
  refine ⟨?_, mem_univ _⟩
  rintro rfl
  rcases hS with rfl | rfl
  exacts [hx' hx, hy' hy]

/-- Proposition 1 of J. Fox, *A note on the Alon-Saks-Seymour problem*, arXiv:2605.28915:
`f(k + 1) ≤ f(k) + f(⌊k / 2⌋)`. -/
theorem maxChromatic_succ_le_half (k : ℕ) :
    maxChromatic (k + 1) ≤ maxChromatic k + maxChromatic (k / 2) :=
  (maxChromatic_succ_le k).trans (Nat.add_le_add_left (maxChromatic_mono (by omega)) _)

/-! ### The explicit bound -/

/-- `f(k) ≤ k f(⌊k / 4⌋)` for `k ≥ 4`. -/
theorem maxChromatic_le_mul {k : ℕ} (hk : 4 ≤ k) :
    maxChromatic k ≤ k * maxChromatic (k / 4) := by
  have h : ∀ n, k / 4 + n ≤ k →
      maxChromatic (k / 4 + n) ≤ (n + 1) * maxChromatic (k / 4) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      calc maxChromatic (k / 4 + n + 1)
          ≤ maxChromatic (k / 4 + n) + maxChromatic ((k / 4 + n) / 4) := maxChromatic_succ_le _
        _ ≤ (n + 1) * maxChromatic (k / 4) + maxChromatic (k / 4) :=
          Nat.add_le_add (ih (by omega)) (maxChromatic_mono (Nat.div_le_div_right (by omega)))
        _ = (n + 1 + 1) * maxChromatic (k / 4) := by ring
  have h₁ := h (k - k / 4) (by omega)
  rw [Nat.add_sub_cancel' (Nat.div_le_self k 4)] at h₁
  exact h₁.trans (Nat.mul_le_mul_right _ (by omega))

/-- **The explicit bound**, Theorem 1 of J. Fox, *A note on the Alon-Saks-Seymour problem*,
arXiv:2605.28915: `f(k) ≤ 2 ^ ((log₂ (4 k)) ^ 2 / 4)` for `k ≥ 1`. -/
theorem maxChromatic_le_two_rpow {k : ℕ} (hk : 1 ≤ k) :
    (maxChromatic k : ℝ) ≤ 2 ^ ((Real.logb 2 (4 * k)) ^ 2 / 4) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have h0 := maxChromatic_zero
  have h1 : maxChromatic 1 ≤ 2 := by simpa [h0] using maxChromatic_succ_le 0
  have h2 : maxChromatic 2 ≤ 3 :=
    (maxChromatic_succ_le 1).trans (by rw [show 1 / 4 = 0 from rfl, h0]; omega)
  have h3 : maxChromatic 3 ≤ 4 :=
    (maxChromatic_succ_le 2).trans (by rw [show 2 / 4 = 0 from rfl, h0]; omega)
  have hpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.logb 2 (4 * k) = 2 + Real.logb 2 k := by
    rw [Real.logb_mul (by norm_num) hpos.ne', show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog0 : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
  have hlog1 : 2 ≤ k → 1 ≤ Real.logb 2 k := fun h ↦ by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
    simpa using (by exact_mod_cast h : (2 : ℝ) ≤ k)
  rw [hlog]
  rcases lt_or_ge k 4 with hk4 | hk4
  · obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
    · calc (maxChromatic 1 : ℝ) ≤ 2 := by exact_mod_cast h1
        _ = 2 ^ ((2 + Real.logb 2 ((1 : ℕ) : ℝ)) ^ 2 / 4) := by norm_num
    · have h4 : maxChromatic k ≤ 4 := by
        obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
        exacts [h2.trans (by norm_num), h3]
      calc (maxChromatic k : ℝ) ≤ 2 ^ (2 : ℝ) := by norm_num; exact_mod_cast h4
        _ ≤ 2 ^ ((2 + Real.logb 2 k) ^ 2 / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith [hlog1 hk2]
  · have hq : 1 ≤ k / 4 := by omega
    have hq' : (0 : ℝ) < ((k / 4 : ℕ) : ℝ) := by exact_mod_cast hq
    have h4q : (4 * ((k / 4 : ℕ) : ℝ)) ≤ k := by exact_mod_cast Nat.mul_div_le k 4
    have hl : Real.logb 2 (4 * ((k / 4 : ℕ) : ℝ)) ≤ Real.logb 2 k :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h4q
    have hl0 : 0 ≤ Real.logb 2 (4 * ((k / 4 : ℕ) : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by
        have : (1 : ℝ) ≤ ((k / 4 : ℕ) : ℝ) := by exact_mod_cast hq
        linarith)
    calc (maxChromatic k : ℝ) ≤ k * maxChromatic (k / 4) := by
          exact_mod_cast maxChromatic_le_mul hk4
      _ ≤ k * 2 ^ ((Real.logb 2 (4 * ((k / 4 : ℕ) : ℝ))) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (ih (k / 4) (by omega) hq) hpos.le
      _ ≤ 2 ^ Real.logb 2 k * 2 ^ ((Real.logb 2 k) ^ 2 / 4) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
          gcongr
          norm_num
      _ = 2 ^ (Real.logb 2 k + (Real.logb 2 k) ^ 2 / 4) := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ 2 ^ ((2 + Real.logb 2 k) ^ 2 / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith

end TopComb.BicliquePartition
