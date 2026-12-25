module

public import TopComb.Combinatorics.TriangleFreeIndependence
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# Threshold graphs and the threshold dimension

A graph `G` on a finite vertex set is a *threshold graph* if its independent sets are the 0/1
solutions of one linear inequality `∑ w v x v ≤ t` with nonnegative coefficients
(`TopComb.IsThresholdGraph`).

* `TopComb.isThresholdGraph_tfae`: equivalent are: `G` is a threshold graph; the coefficients can be
  taken to be positive integers; for some numbers `r v` and `t` two different vertices `u`, `v` are
  adjacent if and only if `r u + r v > t`; `G` has no two edges `ab`, `cd` for which `ac` and `bd`
  are not edges (`a ≠ c`, `b ≠ d`); of the neighborhoods of any two vertices `u`, `v`, one is
  contained in the other apart from `u` and `v`; every nonempty set of vertices `S` has an element
  that is adjacent to no element of `S` or to all others.
* `TopComb.isThresholdGraph_iff_forbidden`: `G` is a threshold graph if and only if it has none of
  `2K₂`, `P₄`, `C₄` as an induced subgraph.
* `TopComb.exists_inequality_iff_isThresholdGraph`: a set packing system, "at most one element of
  each set `R i`", has the same 0/1 solutions as a single linear inequality if and only if the graph
  of the pairs contained in some `R i` is a threshold graph.
* `TopComb.thresholdDim`: the least number of threshold graphs whose union is `G`.
  `TopComb.hasThresholdCover_iff_exists_inequalities`: it is the least number of linear inequalities
  whose 0/1 solutions are the independent sets of `G`.
* `TopComb.thresholdDim_add_indepNum_le`: the threshold dimension is at most `n - α(G)`, and
  `TopComb.thresholdDim_add_indepNum_eq` gives equality for a graph without triangles.
  `TopComb.exists_lt_thresholdDim`: for every `ε > 0` some graph with `n > 0` vertices has threshold
  dimension greater than `(1 - ε) n`.
* `TopComb.HasThresholdCover.colorable_conflictGraph`: the threshold dimension is at least the
  chromatic number of the graph on the edges of `G` in which `ab` and `cd` are adjacent if `ac` and
  `bd` are not edges.

## References

* V. Chvátal and P. L. Hammer, *Aggregation of inequalities in integer programming*, Studies in
  Integer Programming, Annals of Discrete Mathematics 1 (1977), 145–162.
* D. Bhowmick, *A note on threshold dimension of permutation graphs*, arXiv:0906.1165.
* M. C. Francis and D. Jacob, *The lexicographic method for the threshold cover problem*,
  arXiv:1912.05819.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} {G : SimpleGraph V}

/-! ### Threshold graphs -/

/-- A graph is a **threshold graph** if its finite independent sets are the finite sets `S` with
`∑ v ∈ S, w v ≤ t`, for some nonnegative real weights `w` and a real number `t`. -/
def IsThresholdGraph (G : SimpleGraph V) : Prop :=
  ∃ (w : V → ℝ) (t : ℝ), (∀ v, 0 ≤ w v) ∧ ∀ S : Finset V, ∑ v ∈ S, w v ≤ t ↔ G.IsIndepSet S

/-- The condition that there are no two edges `ab`, `cd` such that `ac` and `bd` are not edges. -/
def NoAlternatingCycle (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj c d → a ≠ c → b ≠ d → G.Adj a c ∨ G.Adj b d

theorem isIndepSet_pair {u v : V} (h : u ≠ v) : G.IsIndepSet {u, v} ↔ ¬ G.Adj u v := by
  constructor
  · exact fun h' => h' (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) h
  · rintro h' a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact h'
    · exact fun h'' => h' h''.symm
    · exact absurd rfl hab

/-- Weights for a threshold graph decide adjacency: `u ≠ v` are adjacent if and only if
`t < w u + w v`. -/
theorem adj_iff_lt_add {w : V → ℝ} {t : ℝ}
    (h : ∀ S : Finset V, ∑ v ∈ S, w v ≤ t ↔ G.IsIndepSet S) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔ t < w u + w v := by
  classical
  have := h {u, v}
  rw [sum_pair huv, coe_pair, isIndepSet_pair huv] at this
  rw [← not_le, this, not_not]

theorem noAlternatingCycle_of_weights {r : V → ℝ} {t : ℝ}
    (h : ∀ u v, u ≠ v → (G.Adj u v ↔ t < r u + r v)) : NoAlternatingCycle G := by
  intro a b c d hab hcd hac hbd
  by_contra hn
  rw [not_or, h a c hac, h b d hbd, not_lt, not_lt] at hn
  have h₁ := (h a b hab.ne).1 hab
  have h₂ := (h c d hcd.ne).1 hcd
  linarith [hn.1, hn.2]

/-- Without alternating cycles, one of two neighborhoods contains the other, apart from the two
vertices themselves. -/
theorem noAlternatingCycle_iff_nested : NoAlternatingCycle G ↔
    ∀ u v, (∀ x, G.Adj u x → x ≠ v → G.Adj v x) ∨ ∀ x, G.Adj v x → x ≠ u → G.Adj u x := by
  constructor
  · intro h u v
    by_contra hn
    push Not at hn
    obtain ⟨⟨x, hux, hxv, hvx⟩, ⟨y, hvy, hyu, huy⟩⟩ := hn
    rcases h u x y v hux hvy.symm hyu.symm hxv with h' | h'
    · exact huy h'
    · exact hvx h'.symm
  · intro h a b c d hab hcd hac hbd
    by_contra hn
    rw [not_or] at hn
    rcases h a d with h' | h'
    · exact hn.2 (h' b hab hbd).symm
    · exact hn.1 (h' c hcd.symm hac.symm)

/-- Without alternating cycles, every nonempty finite set of vertices has an element that is
isolated in it or adjacent to all its other elements. -/
theorem NoAlternatingCycle.exists_isolated_or_dominating (h : NoAlternatingCycle G) {S : Finset V}
    (hS : S.Nonempty) :
    ∃ v ∈ S, (∀ u ∈ S, ¬ G.Adj v u) ∨ ∀ u ∈ S, u ≠ v → G.Adj v u := by
  classical
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image (fun v => (S.filter (G.Adj v)).card) hS
  by_contra hn
  push Not at hn
  obtain ⟨-, u, hu, huv, hvu⟩ := hn v hv
  obtain ⟨⟨x, hx, hux⟩, -⟩ := hn u hu
  -- the vertex `x` has more neighbors in `S` than `v`
  have hvx : v ≠ x := fun h' => hvu (h' ▸ hux.symm)
  have hsub (y) (hy : G.Adj v y) (hyx : y ≠ x) : G.Adj x y :=
    (h x u y v hux.symm hy.symm hyx.symm huv).resolve_right fun h' => hvu h'.symm
  refine (hmax x hx).not_gt ?_
  by_cases hadj : G.Adj v x
  · have h₁ : insert u (insert v ((S.filter (G.Adj v)).erase x)) ⊆ S.filter (G.Adj x) := by
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_filter.2 ⟨hu, hux.symm⟩
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_filter.2 ⟨hv, hadj.symm⟩
      · obtain ⟨hyx, hy⟩ := mem_erase.1 hy
        exact mem_filter.2 ⟨(mem_filter.1 hy).1, hsub y (mem_filter.1 hy).2 hyx⟩
    have h₂ := card_le_card h₁
    have hx' : x ∈ S.filter (G.Adj v) := mem_filter.2 ⟨hx, hadj⟩
    rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem hx'] at h₂
    · have := card_pos.2 ⟨x, hx'⟩
      omega
    · simp
    · simp [huv, hvu]
  · have h₁ : insert u (S.filter (G.Adj v)) ⊆ S.filter (G.Adj x) := by
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_filter.2 ⟨hu, hux.symm⟩
      · exact mem_filter.2 ⟨(mem_filter.1 hy).1, hsub y (mem_filter.1 hy).2 fun h' =>
          hadj (h' ▸ (mem_filter.1 hy).2)⟩
    have h₂ := card_le_card h₁
    rw [card_insert_of_notMem (by simp [hvu])] at h₂
    exact h₂

/-- Positive integer weights from the removal of isolated and dominating vertices. -/
theorem exists_nat_weights_of_removal
    (h : ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, (∀ u ∈ S, ¬ G.Adj v u) ∨ ∀ u ∈ S, u ≠ v → G.Adj v u) (S : Finset V) :
    ∃ (w : V → ℕ) (t : ℕ), 0 < t ∧ (∀ v, 0 < w v) ∧
      ∀ T ⊆ S, ∑ v ∈ T, w v ≤ t ↔ G.IsIndepSet T := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · refine ⟨fun _ => 1, 1, one_pos, fun _ => one_pos, fun T hT => ?_⟩
      rw [subset_empty.1 hT]
      simp
    obtain ⟨v, hv, hc⟩ := h S hS
    obtain ⟨w, t, ht, hw, hT⟩ := ih (S.erase v).card (hn ▸ card_erase_lt_of_mem hv) _ rfl
    have herase {T : Finset V} (hTS : T ⊆ S) : T.erase v ⊆ S.erase v := erase_subset_erase _ hTS
    rcases hc with hc | hc
    · refine ⟨Function.update (fun u => 2 * w u) v 1, 2 * t + 1, by omega, fun u => ?_,
        fun T hTS => ?_⟩
      · by_cases hu : u = v
        · simp [hu]
        · simpa [hu] using hw u
      have hsum : ∑ u ∈ T.erase v, Function.update (fun u => 2 * w u) v 1 u =
          2 * ∑ u ∈ T.erase v, w u := by
        rw [mul_sum]
        exact sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]
      have hindep : G.IsIndepSet (T : Set V) ↔ G.IsIndepSet (T.erase v : Set V) := by
        refine ⟨fun h' => h'.mono (by exact_mod_cast erase_subset _ _), fun h' a ha b hb hab => ?_⟩
        by_cases hav : a = v
        · exact hav ▸ hc b (hTS hb)
        by_cases hbv : b = v
        · exact fun h'' => hc a (hTS ha) (hbv ▸ h''.symm)
        · exact h' (mem_coe.2 (mem_erase.2 ⟨hav, ha⟩)) (mem_coe.2 (mem_erase.2 ⟨hbv, hb⟩)) hab
      rw [hindep, ← hT _ (herase hTS)]
      by_cases hvT : v ∈ T
      · rw [← add_sum_erase _ _ hvT, hsum, Function.update_self]
        omega
      · have h' : ∑ u ∈ T, Function.update (fun u => 2 * w u) v 1 u = 2 * ∑ u ∈ T, w u := by
          rwa [erase_eq_of_notMem hvT] at hsum
        rw [h', erase_eq_of_notMem hvT]
        omega
    · refine ⟨Function.update w v t, t, ht, fun u => ?_, fun T hTS => ?_⟩
      · by_cases hu : u = v
        · simpa [hu] using ht
        · simpa [hu] using hw u
      have hsum : ∑ u ∈ T.erase v, Function.update w v t u = ∑ u ∈ T.erase v, w u :=
        sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]
      by_cases hvT : v ∈ T
      · rw [← add_sum_erase _ _ hvT, hsum, Function.update_self]
        rcases (T.erase v).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
        · rw [h0, sum_empty, add_zero, (erase_eq_empty_iff _ _).1 h0 |>.resolve_left
            (ne_empty_of_mem hvT)]
          simp
        · have hpos : 0 < ∑ u ∈ T.erase v, w u := sum_pos (fun u _ => hw u) ⟨u, hu⟩
          refine iff_of_false (by omega) fun h' => ?_
          obtain ⟨huv, huT⟩ := mem_erase.1 hu
          exact h' (mem_coe.2 hvT) (mem_coe.2 huT) huv.symm (hc u (hTS huT) huv)
      · have he : T.erase v = T := erase_eq_of_notMem hvT
        rw [he] at hsum
        rw [hsum]
        exact hT T (he ▸ herase hTS)

/-- **Threshold graphs** (V. Chvátal and P. L. Hammer, *Aggregation of inequalities in integer
programming*, 1977): characterizations by one linear inequality, by weights for pairs, by
alternating cycles, by nested neighborhoods, and by the removal of isolated and dominating
vertices. -/
theorem isThresholdGraph_tfae [Finite V] (G : SimpleGraph V) : List.TFAE [
    IsThresholdGraph G,
    ∃ (w : V → ℕ) (t : ℕ), (∀ v, 0 < w v) ∧ ∀ S : Finset V, ∑ v ∈ S, w v ≤ t ↔ G.IsIndepSet S,
    ∃ (r : V → ℝ) (t : ℝ), ∀ u v, u ≠ v → (G.Adj u v ↔ t < r u + r v),
    NoAlternatingCycle G,
    ∀ u v, (∀ x, G.Adj u x → x ≠ v → G.Adj v x) ∨ ∀ x, G.Adj v x → x ≠ u → G.Adj u x,
    ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, (∀ u ∈ S, ¬ G.Adj v u) ∨ ∀ u ∈ S, u ≠ v → G.Adj v u] := by
  have := Fintype.ofFinite V
  tfae_have 1 → 3 := fun ⟨w, t, _, h⟩ => ⟨w, t, fun _ _ huv => adj_iff_lt_add h huv⟩
  tfae_have 3 → 4 := fun ⟨_, _, h⟩ => noAlternatingCycle_of_weights h
  tfae_have 4 ↔ 5 := noAlternatingCycle_iff_nested
  tfae_have 4 → 6 := fun h _ hS => h.exists_isolated_or_dominating hS
  tfae_have 6 → 2 := fun h => by
    obtain ⟨w, t, -, hw, hT⟩ := exists_nat_weights_of_removal h univ
    exact ⟨w, t, hw, fun S => hT S (subset_univ S)⟩
  tfae_have 2 → 1 := fun ⟨w, t, _, h⟩ => ⟨fun v => w v, t, fun v => by positivity, fun S => by
    rw [← h S, ← Nat.cast_sum, Nat.cast_le]⟩
  tfae_finish

theorem isThresholdGraph_iff_noAlternatingCycle [Finite V] :
    IsThresholdGraph G ↔ NoAlternatingCycle G := (isThresholdGraph_tfae G).out 1 4

theorem isThresholdGraph_of_weights [Finite V] {r : V → ℝ} {t : ℝ}
    (h : ∀ u v, u ≠ v → (G.Adj u v ↔ t < r u + r v)) : IsThresholdGraph G :=
  isThresholdGraph_iff_noAlternatingCycle.2 (noAlternatingCycle_of_weights h)

/-! ### Forbidden induced subgraphs -/

theorem noAlternatingCycle_iff_forbidden : NoAlternatingCycle G ↔
    IsEmpty (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ↪g G) ∧
      IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) := by
  constructor
  · intro h
    refine ⟨⟨fun φ => ?_⟩, ⟨fun φ => ?_⟩, ⟨fun φ => ?_⟩⟩
    · have := h (φ (.inl 0)) (φ (.inl 1)) (φ (.inr 0)) (φ (.inr 1)) (by simp [φ.map_adj_iff])
        (by simp [φ.map_adj_iff]) (by simp) (by simp)
      simp [φ.map_adj_iff] at this
    · have := h (φ 0) (φ 1) (φ 2) (φ 3) (by simp [φ.map_adj_iff, SimpleGraph.pathGraph_adj])
        (by simp [φ.map_adj_iff, SimpleGraph.pathGraph_adj]) (by simp) (by simp)
      simp [φ.map_adj_iff, SimpleGraph.pathGraph_adj] at this
    · have := h (φ 0) (φ 1) (φ 2) (φ 3)
        (φ.map_adj_iff.2 (by decide)) (φ.map_adj_iff.2 (by decide)) (by simp) (by simp)
      rw [φ.map_adj_iff, φ.map_adj_iff] at this
      exact absurd this (by decide)
  · rintro ⟨⟨h₁⟩, ⟨h₂⟩, ⟨h₃⟩⟩ a b c d hab hcd hac hbd
    by_contra hn
    obtain ⟨hac', hbd'⟩ := not_or.1 hn
    have had : a ≠ d := fun h => hac' (h ▸ hcd.symm)
    have hbc : b ≠ c := fun h => hac' (h ▸ hab)
    have hba := hab.symm
    have hdc := hcd.symm
    have hca' : ¬ G.Adj c a := fun h => hac' h.symm
    have hdb' : ¬ G.Adj d b := fun h => hbd' h.symm
    have ha : ¬ G.Adj a a := fun h => h.ne rfl
    have hb : ¬ G.Adj b b := fun h => h.ne rfl
    have hc : ¬ G.Adj c c := fun h => h.ne rfl
    have hd : ¬ G.Adj d d := fun h => h.ne rfl
    have emb {W : Type} (H : SimpleGraph W) (f : W → V) (hf : Function.Injective f)
        (h : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) : Nonempty (H ↪g G) := ⟨⟨⟨f, hf⟩, h _ _⟩⟩
    by_cases h : G.Adj a d <;> by_cases h' : G.Adj b c
    · have k := h.symm
      have k' := h'.symm
      obtain ⟨φ⟩ := emb (SimpleGraph.cycleGraph 4) ![a, b, c, d]
        (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hcd.ne])
        (fun i j => by
          fin_cases i <;> fin_cases j <;>
            first
              | exact iff_of_true (by assumption) (by decide)
              | exact iff_of_false (by assumption) (by decide))
      exact h₃ φ
    · have k := h.symm
      have k' : ¬ G.Adj c b := fun k => h' k.symm
      obtain ⟨φ⟩ := emb (SimpleGraph.pathGraph 4) ![b, a, d, c]
        (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hcd.ne])
        (fun i j => by
          rw [SimpleGraph.pathGraph_adj]
          fin_cases i <;> fin_cases j <;>
            first
              | exact iff_of_true (by assumption) (by decide)
              | exact iff_of_false (by assumption) (by decide))
      exact h₂ φ
    · have k : ¬ G.Adj d a := fun k => h k.symm
      have k' := h'.symm
      obtain ⟨φ⟩ := emb (SimpleGraph.pathGraph 4) ![a, b, c, d]
        (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hcd.ne])
        (fun i j => by
          rw [SimpleGraph.pathGraph_adj]
          fin_cases i <;> fin_cases j <;>
            first
              | exact iff_of_true (by assumption) (by decide)
              | exact iff_of_false (by assumption) (by decide))
      exact h₂ φ
    · have k : ¬ G.Adj d a := fun k => h k.symm
      have k' : ¬ G.Adj c b := fun k => h' k.symm
      obtain ⟨φ⟩ := emb ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))
        (Sum.elim ![a, b] ![c, d])
        (fun i j hij => by
          rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
            simp_all [hab.ne, hcd.ne])
        (fun i j => by
          rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
            first
              | exact iff_of_true (by assumption) (by simp)
              | exact iff_of_false (by assumption) (by simp))
      exact h₁ φ

/-- **Forbidden subgraphs of threshold graphs** (V. Chvátal and P. L. Hammer, *Aggregation of
inequalities in integer programming*, 1977): a finite graph is a threshold graph if and only if it
has no induced subgraph isomorphic to `2K₂`, `P₄` or `C₄`. -/
theorem isThresholdGraph_iff_forbidden [Finite V] : IsThresholdGraph G ↔
    IsEmpty (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ↪g G) ∧
      IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) :=
  isThresholdGraph_iff_noAlternatingCycle.trans noAlternatingCycle_iff_forbidden

/-! ### Threshold covers and linear inequalities -/

/-- `G` is the union of `k` threshold graphs on the same vertex set. -/
def HasThresholdCover (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : Fin k → SimpleGraph V, (∀ i, IsThresholdGraph (H i)) ∧
    ∀ u v, G.Adj u v ↔ ∃ i, (H i).Adj u v

/-- The **threshold dimension** of a graph: the least number of threshold graphs whose union is the
graph. It is `0` for a graph without edges. -/
noncomputable def thresholdDim (G : SimpleGraph V) : ℕ := sInf {k | HasThresholdCover G k}

/-- If the independent sets are the 0/1 solutions of a system of linear inequalities, they are also
the solutions of the system with the negative coefficients replaced by `0`. -/
theorem isIndepSet_iff_sum_max_le {ι : Type*} {a : ι → V → ℝ} {b : ι → ℝ}
    (h : ∀ S : Finset V, G.IsIndepSet S ↔ ∀ i, ∑ v ∈ S, a i v ≤ b i) (S : Finset V) :
    G.IsIndepSet S ↔ ∀ i, ∑ v ∈ S, max (a i v) 0 ≤ b i := by
  classical
  constructor
  · intro hS i
    have hS' : G.IsIndepSet (S.filter fun v => 0 ≤ a i v : Finset V) :=
      hS.mono (by exact_mod_cast filter_subset _ _)
    refine (le_of_eq ?_).trans ((h _).1 hS' i)
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · exact max_eq_left hv
    · exact max_eq_right (not_le.1 hv).le
  · exact fun hS => (h S).2 fun i => (sum_le_sum fun v _ => le_max_left _ _).trans (hS i)

/-- A graph is the union of `k` threshold graphs if and only if its independent sets are the 0/1
solutions of a system of `k` linear inequalities, with real coefficients of any sign. -/
theorem hasThresholdCover_iff_exists_inequalities [Finite V] {k : ℕ} : HasThresholdCover G k ↔
    ∃ (a : Fin k → V → ℝ) (b : Fin k → ℝ),
      ∀ S : Finset V, G.IsIndepSet S ↔ ∀ i, ∑ v ∈ S, a i v ≤ b i := by
  classical
  constructor
  · rintro ⟨H, hH, hG⟩
    choose w t _ hw using hH
    refine ⟨w, t, fun S => ⟨fun hS i => (hw i S).2 fun u hu v hv huv h =>
      hS hu hv huv ((hG u v).2 ⟨i, h⟩), fun hS u hu v hv huv h => ?_⟩⟩
    obtain ⟨i, hi⟩ := (hG u v).1 h
    exact (hw i S).1 (hS i) hu hv huv hi
  · rintro ⟨a, b, h⟩
    have h' := isIndepSet_iff_sum_max_le h
    refine ⟨fun i => SimpleGraph.fromRel fun u v => b i < max (a i u) 0 + max (a i v) 0,
      fun i => isThresholdGraph_of_weights (r := fun v => max (a i v) 0) (t := b i)
        fun u v huv => ?_, fun u v => ?_⟩
    · rw [SimpleGraph.fromRel_adj, add_comm (max (a i v) 0), or_self]
      exact and_iff_right huv
    · simp only [SimpleGraph.fromRel_adj, add_comm (max (a _ v) 0), or_self]
      by_cases huv : u = v
      · simp [huv]
      have := h' {u, v}
      rw [coe_pair, isIndepSet_pair huv] at this
      simp only [sum_pair huv] at this
      rw [← not_iff_not, this]
      push Not
      exact forall_congr' fun i => ⟨fun h _ => h, fun h => h huv⟩

/-- A graph is a threshold graph if and only if its independent sets are the 0/1 solutions of one
linear inequality, with real coefficients of any sign. -/
theorem isThresholdGraph_iff_exists_inequality : IsThresholdGraph G ↔
    ∃ (a : V → ℝ) (b : ℝ), ∀ S : Finset V, G.IsIndepSet S ↔ ∑ v ∈ S, a v ≤ b := by
  refine ⟨fun ⟨w, t, _, h⟩ => ⟨w, t, fun S => (h S).symm⟩, fun ⟨a, b, h⟩ =>
    ⟨fun v => max (a v) 0, b, fun v => le_max_right _ _, fun S => ?_⟩⟩
  have := isIndepSet_iff_sum_max_le (ι := Unit) (a := fun _ => a) (b := fun _ => b)
    (fun S => (h S).trans ⟨fun h _ => h, fun h => h ()⟩) S
  exact (this.trans ⟨fun h => h (), fun h _ => h⟩).symm

/-- The graph of a set packing system: two different vertices are adjacent if some set of the system
contains both. -/
def packingGraph {ι : Type*} (R : ι → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i, u ∈ R i ∧ v ∈ R i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Aggregation of set packing inequalities** (V. Chvátal and P. L. Hammer, *Aggregation of
inequalities in integer programming*, 1977). Let `A` be the 0/1 matrix whose rows are the indicator
vectors of the sets `R i`. There is one linear inequality with the same 0/1 solutions as the system
`A x ≤ (1, …, 1)` if and only if the graph of the pairs contained in some `R i` is a threshold
graph. -/
theorem exists_inequality_iff_isThresholdGraph {ι : Type*} [DecidableEq V] (R : ι → Finset V) :
    (∃ (a : V → ℝ) (b : ℝ), ∀ S : Finset V, (∀ i, (S ∩ R i).card ≤ 1) ↔ ∑ v ∈ S, a v ≤ b) ↔
      IsThresholdGraph (packingGraph R) := by
  rw [isThresholdGraph_iff_exists_inequality]
  refine exists₂_congr fun a b => forall_congr' fun S => iff_congr ?_ Iff.rfl
  constructor
  · rintro h u hu v hv huv ⟨-, i, hui, hvi⟩
    exact huv (card_le_one.1 (h i) u (mem_inter.2 ⟨hu, hui⟩) v (mem_inter.2 ⟨hv, hvi⟩))
  · refine fun h i => card_le_one.2 fun u hu v hv => ?_
    by_contra huv
    rw [mem_inter] at hu hv
    exact h hu.1 hv.1 huv ⟨huv, i, hu.2, hv.2⟩

/-! ### Bounds for the threshold dimension -/

theorem isThresholdGraph_bot : IsThresholdGraph (⊥ : SimpleGraph V) :=
  ⟨0, 0, fun _ => le_rfl, fun S => by simp [SimpleGraph.isIndepSet_iff, Set.Pairwise]⟩

theorem hasThresholdCover_of_finite {ι : Type*} [Finite ι] (H : ι → SimpleGraph V)
    (hH : ∀ i, IsThresholdGraph (H i)) (hG : ∀ u v, G.Adj u v ↔ ∃ i, (H i).Adj u v) :
    HasThresholdCover G (Nat.card ι) := by
  let e := Finite.equivFinOfCardEq (α := ι) rfl
  refine ⟨fun i => H (e.symm i), fun i => hH _, fun u v => (hG u v).trans ?_⟩
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨_, hi⟩⟩

theorem HasThresholdCover.succ {k : ℕ} (h : HasThresholdCover G k) :
    HasThresholdCover G (k + 1) := by
  obtain ⟨H, hH, hG⟩ := h
  refine ⟨Fin.cons ⊥ H, Fin.cases isThresholdGraph_bot hH, fun u v => (hG u v).trans ?_⟩
  simp [Fin.exists_fin_succ]

theorem HasThresholdCover.mono {k l : ℕ} (hkl : k ≤ l) (h : HasThresholdCover G k) :
    HasThresholdCover G l := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih.succ

section Finite

variable [Finite V]

/-- The edges of `G` with one end in the complement of an independent set `S` form stars, one for
each vertex outside `S`. -/
theorem hasThresholdCover_of_isIndepSet {S : Finset V} (hS : G.IsIndepSet S) :
    HasThresholdCover G (Nat.card V - S.card) := by
  classical
  have := Fintype.ofFinite V
  have hc : Nat.card {v // v ∉ S} = Nat.card V - S.card := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_coe]
  rw [← hc]
  refine hasThresholdCover_of_finite (fun c => SimpleGraph.fromRel fun u v => G.Adj u v ∧ u = c.1)
    (fun c => isThresholdGraph_iff_noAlternatingCycle.2 fun a b x y hab hxy hax hby => ?_)
    fun u v => ?_
  · simp only [SimpleGraph.fromRel_adj] at hab hxy ⊢
    obtain ⟨c, hc⟩ := c
    dsimp only at *
    have := G.adj_comm a b
    have := G.adj_comm x y
    grind
  · simp only [SimpleGraph.fromRel_adj]
    constructor
    · intro h
      by_cases hu : u ∈ S
      · exact ⟨⟨v, fun hv => hS hu hv h.ne h⟩, h.ne, Or.inr ⟨h.symm, rfl⟩⟩
      · exact ⟨⟨u, hu⟩, h.ne, Or.inl ⟨h, rfl⟩⟩
    · rintro ⟨c, -, h | h⟩
      · exact h.1
      · exact h.1.symm

/-- The threshold dimension is attained. -/
theorem hasThresholdCover_thresholdDim (G : SimpleGraph V) :
    HasThresholdCover G (thresholdDim G) :=
  Nat.sInf_mem (s := {k | HasThresholdCover G k})
    ⟨_, hasThresholdCover_of_isIndepSet (S := ∅) (by simp)⟩

theorem thresholdDim_le_iff {k : ℕ} : thresholdDim G ≤ k ↔ HasThresholdCover G k :=
  ⟨fun h => (hasThresholdCover_thresholdDim G).mono h, fun h => Nat.sInf_le h⟩

/-- `G` is a threshold graph if and only if its threshold dimension is at most `1`. -/
theorem thresholdDim_le_one_iff : thresholdDim G ≤ 1 ↔ IsThresholdGraph G := by
  rw [thresholdDim_le_iff]
  constructor
  · rintro ⟨H, hH, hG⟩
    have : G = H 0 := by
      ext u v
      simp [hG]
    exact this ▸ hH 0
  · exact fun h => ⟨fun _ => G, fun _ => h, fun u v => by simp⟩

/-- **Upper bound for the threshold dimension** (V. Chvátal and P. L. Hammer, *Aggregation of
inequalities in integer programming*, 1977): a graph with `n` vertices and independence number `α`
is the union of `n - α` threshold graphs. -/
theorem thresholdDim_add_indepNum_le (G : SimpleGraph V) :
    thresholdDim G + G.indepNum ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have h := thresholdDim_le_iff.2 (hasThresholdCover_of_isIndepSet hS.isIndepSet)
  have h' : S.card ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact card_le_univ S
  rw [← hS.card_eq]
  omega

omit [Finite V] in
/-- The edges of a threshold graph without triangles have a common end. -/
theorem NoAlternatingCycle.exists_common_end {H : SimpleGraph V} (h : NoAlternatingCycle H)
    (h₃ : H.CliqueFree 3) {a₀ b₀ : V} (h₀ : H.Adj a₀ b₀) :
    ∃ c, ∀ u v, H.Adj u v → u = c ∨ v = c := by
  classical
  have tri {x y z : V} (hxy : H.Adj x y) (hxz : H.Adj x z) (hyz : H.Adj y z) : False :=
    h₃ {x, y, z} (SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩)
  -- two edges intersect
  have key {a b c d : V} (hab : H.Adj a b) (hcd : H.Adj c d) :
      a = c ∨ a = d ∨ b = c ∨ b = d := by
    by_contra hn
    push Not at hn
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hn
    rcases h a b c d hab hcd h₁ h₄ with k | k <;> rcases h a b d c hab hcd.symm h₂ h₃ with l | l
    · exact tri k l hcd
    · exact tri hab k l
    · exact tri hab l k
    · exact tri l k hcd
  by_contra hn
  push Not at hn
  obtain ⟨u, v, huv, hua, hva⟩ := hn a₀
  obtain ⟨x, y, hxy, hxb, hyb⟩ := hn b₀
  have k₁ := key h₀ huv
  have k₂ := key h₀ hxy
  have k₃ := key huv hxy
  have s₀ := h₀.symm
  have s₁ := huv.symm
  have s₂ := hxy.symm
  have n₁ := huv.ne
  have n₂ := hxy.ne
  rcases k₁ with rfl | rfl | rfl | rfl
  · exact hua rfl
  · exact hva rfl
  · rcases k₂ with rfl | rfl | rfl | rfl
    · rcases k₃ with rfl | rfl | rfl | rfl
      · exact hxb rfl
      · exact hyb rfl
      · exact hva rfl
      · exact tri h₀ hxy huv
    · rcases k₃ with rfl | rfl | rfl | rfl
      · exact hxb rfl
      · exact hyb rfl
      · exact tri h₀ hxy.symm huv
      · exact hva rfl
    · exact hxb rfl
    · exact hyb rfl
  · rcases k₂ with rfl | rfl | rfl | rfl
    · rcases k₃ with rfl | rfl | rfl | rfl
      · exact hua rfl
      · exact tri h₀ hxy huv.symm
      · exact hxb rfl
      · exact hyb rfl
    · rcases k₃ with rfl | rfl | rfl | rfl
      · exact tri h₀ hxy.symm huv.symm
      · exact hua rfl
      · exact hxb rfl
      · exact hyb rfl
    · exact hxb rfl
    · exact hyb rfl

/-- **Threshold dimension of graphs without triangles** (V. Chvátal and P. L. Hammer, *Aggregation
of inequalities in integer programming*, 1977): it is `n - α` for a graph with `n` vertices and
independence number `α`. -/
theorem thresholdDim_add_indepNum_eq (h₃ : G.CliqueFree 3) :
    thresholdDim G + G.indepNum = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  refine (thresholdDim_add_indepNum_le G).antisymm ?_
  obtain ⟨H, hH, hG⟩ := hasThresholdCover_thresholdDim G
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp
  have hc (i) : ∃ c, ∀ u v, (H i).Adj u v → u = c ∨ v = c := by
    by_cases h0 : ∃ a b, (H i).Adj a b
    · obtain ⟨a, b, hab⟩ := h0
      exact (isThresholdGraph_iff_noAlternatingCycle.1 (hH i)).exists_common_end
        (h₃.anti fun u v h => (hG u v).2 ⟨i, h⟩) hab
    · exact ⟨v₀, fun u v h => absurd ⟨u, v, h⟩ h0⟩
  choose c hc using hc
  have hind : G.IsIndepSet ((univ.image c)ᶜ : Finset V) := by
    intro u hu v hv _ h
    obtain ⟨i, hi⟩ := (hG u v).1 h
    simp only [coe_compl, coe_image, coe_univ, Set.image_univ, Set.mem_compl_iff,
      Set.mem_range, not_exists] at hu hv
    rcases hc i u v hi with h | h
    · exact hu i h.symm
    · exact hv i h.symm
  have h₁ := hind.card_le_indepNum
  have h₂ : (univ.image c).card ≤ thresholdDim G := card_image_le.trans (by simp)
  rw [card_compl] at h₁
  rw [Nat.card_eq_fintype_card]
  omega

end Finite

/-- **Graphs of large threshold dimension** (V. Chvátal and P. L. Hammer, *Aggregation of
inequalities in integer programming*, 1977): for every `ε > 0` there is a graph with `n > 0`
vertices whose threshold dimension is greater than `(1 - ε) n`. -/
theorem exists_lt_thresholdDim {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), 0 < Fintype.card V ∧
      (1 - ε) * Fintype.card V < thresholdDim G := by
  obtain ⟨V, _, G, h0, h₃, hα⟩ := exists_cliqueFree_three_indepNum_lt hε
  refine ⟨V, inferInstance, G, h0, ?_⟩
  have h : ((thresholdDim G + G.indepNum : ℕ) : ℝ) = (Nat.card V : ℕ) :=
    congrArg _ (thresholdDim_add_indepNum_eq h₃)
  rw [Nat.card_eq_fintype_card] at h
  push_cast at h
  linarith

/-! ### The conflict graph of the edges -/

/-- The graph on the edges of `G` in which two edges `ab` and `cd` with four different ends are
adjacent if `ac` and `bd` are not edges of `G`. -/
def conflictGraph (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e f := ∃ a b c d, a ≠ c ∧ b ≠ d ∧ e.1 = s(a, b) ∧ f.1 = s(c, d) ∧
    ¬ G.Adj a c ∧ ¬ G.Adj b d
  symm := ⟨fun _ _ ⟨a, b, c, d, hac, hbd, he, hf, h, h'⟩ =>
    ⟨c, d, a, b, hac.symm, hbd.symm, hf, he, fun k => h k.symm, fun k => h' k.symm⟩⟩
  loopless := ⟨by
    rintro ⟨e, he⟩ ⟨a, b, c, d, hac, hbd, h, h', k, k'⟩
    dsimp only at h h'
    subst h
    rcases Sym2.eq_iff.1 h' with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact hac rfl
    · exact k he⟩

/-- **Lower bound for the threshold dimension** (V. Chvátal and P. L. Hammer, *Aggregation of
inequalities in integer programming*, 1977): if `G` is the union of `k` threshold graphs, the
conflict graph of its edges has a coloring with `k` colors. -/
theorem HasThresholdCover.colorable_conflictGraph [Finite V] {k : ℕ} (h : HasThresholdCover G k) :
    (conflictGraph G).Colorable k := by
  obtain ⟨H, hH, hG⟩ := h
  have hc (e : G.edgeSet) : ∃ i, e.1 ∈ (H i).edgeSet := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v => exact (hG u v).1 he
  choose c hc using hc
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  rintro e f ⟨a, b, x, y, hax, hby, he, hf, h₁, h₂⟩ hef
  have he' : (H (c e)).Adj a b := by
    have := hc e
    rwa [he] at this
  have hf' : (H (c e)).Adj x y := by
    have := hc f
    rwa [← hef, hf] at this
  rcases isThresholdGraph_iff_noAlternatingCycle.1 (hH (c e)) a b x y he' hf' hax hby with h | h
  · exact h₁ ((hG a x).2 ⟨_, h⟩)
  · exact h₂ ((hG b y).2 ⟨_, h⟩)

/-- `χ(G*) ≤ t(G)` for the conflict graph `G*` of the edges of `G`. -/
theorem chromaticNumber_conflictGraph_le [Finite V] (G : SimpleGraph V) :
    (conflictGraph G).chromaticNumber ≤ thresholdDim G :=
  (hasThresholdCover_thresholdDim G).colorable_conflictGraph.chromaticNumber_le

end TopComb
