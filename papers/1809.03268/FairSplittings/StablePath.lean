module

public import FairSplittings.Padding
public import FairSplittings.ProductWeak
public import TopComb.Kneser.StableDefect

/-!
# Stable almost fair splittings of a path

Theorems 6.3 and 6.5 of arXiv:1809.03268. The path is `0, 1, …, N` in this order. For
Theorem 6.3 the graph joining two vertices at distance at most `⌊q/6⌋` is a subgraph of the
cyclic graph `TopComb.stableGraph`, in which every vertex has at most `2⌊q/6⌋` neighbours and
at most `2⌊q/6⌋` vertices at distance two; a prime power is not divisible by six, so Engström's
condition holds. For Theorem 6.5 the graph with edges `{i, i + 2}` is a disjoint union of two
paths, and Hell's theorem applies. In both cases Theorem 4.4 along the path, with the stretched
moment curve in the path order, gives a colorful tuple, that is, a weakly `q`-stable splitting.

For a path with `(q - 1) * n + 1` vertices the splitting is weakly `q`-stable
(`theorem_6_3_weak`, `theorem_6_5_weak`). For other lengths, new vertices are added at the end
of the path as a new part, and the splitting is restricted to the original vertices
(`theorem_6_3`, `theorem_6_5`); the restricted sets come from a weakly `q`-stable splitting of the
longer path (`theorem_6_3_restrict`, `theorem_6_5_restrict`).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {q m n N : ℕ}

/-- The graph on the path `0, 1, …, L - 1` joining two distinct vertices at distance less than
`s`. Its independent sets are the `s`-stable sets. -/
def pathStableGraph (L s : ℕ) : SimpleGraph (Fin L) where
  Adj v w := v ≠ w ∧ Nat.dist v.val w.val < s
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Nat.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem isIndep_pathStableGraph {L s : ℕ} {σ : Finset (Fin L)} :
    IsIndep (pathStableGraph L s) σ ↔ IsPathStable s σ := by
  constructor
  · intro h i hi j hj hij
    by_contra hlt
    exact h i hi j hj ⟨hij, by omega⟩
  · intro h v hv w hw hadj
    have := h v hv w hw hadj.1
    exact absurd hadj.2 (by omega)

theorem IsPathStable.of_le {L s t : ℕ} {σ : Finset (Fin L)} (h : IsPathStable t σ)
    (hst : s ≤ t) : IsPathStable s σ :=
  fun i hi j hj hij => hst.trans (h i hi j hj hij)

/-- The core of Theorems 6.3 and 6.5: an obstruction for a graph `G` containing all pairs at
distance less than `s` other than consecutive ones gives a weakly `q`-stable almost fair splitting
by `s`-stable sets of the path. -/
theorem exists_stable_of_no_map (hq : 2 ≤ q) (hn : m + 1 ≤ n)
    (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hN : N + 1 ≤ (q - 1) * n + 1)
    (hno : ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) F) {s : ℕ}
    (hG : ∀ v w : Fin (N + 1), v ≠ w → Nat.dist v.val w.val < s →
      G.Adj v w ∨ Nat.dist v.val w.val = 1) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsPathStable s (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsWeaklyStable S := by
  obtain ⟨S, hS, hfair, hcol⟩ := theorem_4_4_ordered_prod_colorful hq hn G c hV hN
    (no_product_map_of_no_join_map (indCx G) (by omega) (by omega) hno) (Equiv.refl _)
    (pathStableGraph (N + 1) s) (fun v w h => by simpa using hG v w h.1 h.2)
  refine ⟨S, fun i => isIndep_pathStableGraph.mp (hS i), hfair, Or.inr ⟨n - m - 1, ?_⟩⟩
  simpa using hcol

/-- Padding at the end of the path: a stable splitting for all paths with `(q - 1) * n + 1`
vertices, `n ≥ m + 2`, and one more part gives one for every path. -/
theorem exists_stable_of_padded (hq : 2 ≤ q) {s : ℕ} (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card)
    (hpad : ∀ n (c' : Fin ((q - 1) * n + 1) → Fin (m + 1)), m + 2 ≤ n →
      (∀ j, q - 1 ≤ (part c' j).card) →
      ∃ S : Fin q → Finset (Fin ((q - 1) * n + 1)), (∀ i, IsPathStable s (S i)) ∧
        IsAlmostFairSplitting c' S) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsPathStable s (S i)) ∧
      IsAlmostFairSplitting c S := by
  obtain ⟨n', N', hNN, hpad', rfl, hn'⟩ := exists_padding hq N m
  obtain ⟨S, hS, hfair⟩ := hpad n' (padColor _ c) hn' (padColor_parts_large hNN c hV hpad')
  exact ⟨fun i => restrictPad hNN (S i), fun i => (hS i).restrictPad,
    almostFair_restrictPad hNN c hfair⟩

/-- A prime power is not divisible by six. -/
theorem not_six_dvd_of_isPrimePow (h : IsPrimePow q) : ¬ 6 ∣ q := by
  obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff q).1 h
  intro h6
  have h2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
    (Nat.prime_two.dvd_of_dvd_pow ((show (2 : ℕ) ∣ 6 by norm_num).trans h6))).symm
  have h3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
    (Nat.prime_three.dvd_of_dvd_pow ((show (3 : ℕ) ∣ 6 by norm_num).trans h6))).symm
  omega

/-- The obstruction for the graph joining vertices of the path at distance at most `⌊q/6⌋`
(proof of Theorem 6.3 of arXiv:1809.03268), from Engström's theorem for the cyclic
`TopComb.stableGraph` and monotonicity in the graph. -/
theorem not_exists_srMap_pathStableGraph (hpp : IsPrimePow q) (n : ℕ) :
    ¬ ∃ F, IsSrMap tupAct tupAct
      (deletedJoin q (indCx (pathStableGraph ((q - 1) * n + 1) (q / 6 + 1)))) (SW q n) F := by
  have h6 := not_six_dvd_of_isPrimePow hpp
  refine not_exists_srMap_of_le (H := stableGraph ((q - 1) * n + 1) (q / 6 + 1) ((q - 1) * n))
    (fun v w hvw => ⟨hvw.1, v.isLt, w.isLt, ?_⟩) ?_
  · have hlt := hvw.2
    unfold Nat.dist at hlt
    rcases cycOff_spec v.isLt w.isLt with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact Or.inl (by omega)
    · rcases cycOff_spec w.isLt v.isLt with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr (by omega)
      · omega
  · refine not_exists_srMap_of_engstrom hpp _ le_rfl fun v => ?_
    have h1 := card_nbr_stableGraph_le (n := (q - 1) * n + 1) (s := q / 6 + 1) v
    have h2 := card_nbr2_stableGraph_le (n := (q - 1) * n + 1) (s := q / 6 + 1) (by omega) v
    omega

/-- Theorem 6.3 of arXiv:1809.03268 for `n ≥ m + 1`, with the stability `max (⌊q/6⌋ + 1) 2`. -/
theorem exists_stable_six (hpp : IsPrimePow q) (hn : m + 1 ≤ n)
    (c : Fin ((q - 1) * n + 1) → Fin m) (hV : ∀ j, q - 1 ≤ (part c j).card) :
    ∃ S : Fin q → Finset (Fin ((q - 1) * n + 1)),
      (∀ i, IsPathStable (max (q / 6 + 1) 2) (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsWeaklyStable S := by
  refine exists_stable_of_no_map hpp.two_le hn _ c hV le_rfl
    (not_exists_srMap_pathStableGraph hpp n) fun v w hvw hlt => ?_
  have hne : v.val ≠ w.val := Fin.val_ne_of_ne hvw
  rcases lt_max_iff.mp hlt with h | h
  · exact Or.inl ⟨hvw, h⟩
  · unfold Nat.dist at h ⊢
    exact Or.inr (by omega)

/-- **Theorem 6.3 of arXiv:1809.03268**, second assertion, for a path with `(q - 1) * n + 1`
vertices: for a prime power `q`, parts of at least `q - 1` vertices and at least
`(q - 1)(m + 2) + 1` vertices, there is a weakly `q`-stable almost fair splitting by `q` sets that
are `(⌊q/6⌋ + 1)`-stable and independent in the path. -/
theorem theorem_6_3_weak (hpp : IsPrimePow q) (c : Fin ((q - 1) * n + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hlen : (q - 1) * (m + 2) + 1 ≤ (q - 1) * n + 1) :
    ∃ S : Fin q → Finset (Fin ((q - 1) * n + 1)),
      (∀ i, IsPathStable (q / 6 + 1) (S i) ∧ IsPathStable 2 (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsWeaklyStable S := by
  have hq := hpp.two_le
  have hn : m + 2 ≤ n := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < q - 1)
  obtain ⟨S, hS, hfair, hweak⟩ := exists_stable_six hpp (by omega) c hV
  exact ⟨S, fun i => ⟨(hS i).of_le (le_max_left _ _), (hS i).of_le (le_max_right _ _)⟩,
    hfair, hweak⟩

/-- Theorem 6.3 of arXiv:1809.03268, first assertion, for paths of any length. -/
theorem theorem_6_3_general (hpp : IsPrimePow q) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) :
    ∃ S : Fin q → Finset (Fin (N + 1)),
      (∀ i, IsPathStable (q / 6 + 1) (S i) ∧ IsPathStable 2 (S i)) ∧
      IsAlmostFairSplitting c S := by
  obtain ⟨S, hS, hfair⟩ := exists_stable_of_padded hpp.two_le c hV fun n c' hn hV' => by
    obtain ⟨S, hS, hfair, -⟩ := exists_stable_six hpp (by omega) c' hV'
    exact ⟨S, hS, hfair⟩
  exact ⟨S, fun i => ⟨(hS i).of_le (le_max_left _ _), (hS i).of_le (le_max_right _ _)⟩, hfair⟩

/-- Theorem 6.3 of arXiv:1809.03268 for paths of any length, with weak stability through a
longer path: the path `0, 1, …, N` extends at its end to a path with `(q - 1) * n + 1` vertices
whose new vertices form a new part, and this longer path has a weakly `q`-stable almost fair
splitting by `(⌊q/6⌋ + 1)`-stable sets independent in the path, whose restriction to the original
vertices is an almost fair splitting. -/
theorem theorem_6_3_restrict (hpp : IsPrimePow q) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) :
    ∃ (n : ℕ) (h : N ≤ (q - 1) * n) (S : Fin q → Finset (Fin ((q - 1) * n + 1))),
      (∀ i, IsPathStable (q / 6 + 1) (S i) ∧ IsPathStable 2 (S i)) ∧
      IsAlmostFairSplitting (padColor _ c) S ∧ IsWeaklyStable S ∧
      IsAlmostFairSplitting c (fun i => restrictPad h (S i)) := by
  obtain ⟨n', N', hNN, hpad, rfl, hn'⟩ := exists_padding hpp.two_le N m
  obtain ⟨S, hS, hfair, hweak⟩ :=
    exists_stable_six hpp (by omega) (padColor _ c) (padColor_parts_large hNN c hV hpad)
  exact ⟨n', hNN, S, fun i => ⟨(hS i).of_le (le_max_left _ _), (hS i).of_le (le_max_right _ _)⟩,
    hfair, hweak, almostFair_restrictPad hNN c hfair⟩

/-- **Theorem 6.3 of arXiv:1809.03268**, first assertion: for a prime power `q` and a path whose
vertex set is partitioned into parts of at least `q - 1` vertices, with at least
`(q - 1)(m + 2) + 1` vertices, there is an almost fair splitting by `q` pairwise disjoint sets
that are `(⌊q/6⌋ + 1)`-stable and independent in the path. -/
theorem theorem_6_3 (hpp : IsPrimePow q) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (_hlen : (q - 1) * (m + 2) + 1 ≤ N + 1) :
    ∃ S : Fin q → Finset (Fin (N + 1)),
      (∀ i, IsPathStable (q / 6 + 1) (S i) ∧ IsPathStable 2 (S i)) ∧
      IsAlmostFairSplitting c S :=
  theorem_6_3_general hpp c hV

/-- The graph on the path `0, 1, …, L - 1` with edges `{i, i + 2}` (proof of Theorem 6.5 of
arXiv:1809.03268). -/
def stepTwoGraph (L : ℕ) : SimpleGraph (Fin L) where
  Adj v w := Nat.dist v.val w.val = 2
  symm := ⟨fun _ _ h => by rw [Nat.dist_comm]; exact h⟩
  loopless := ⟨fun _ h => by simp [Nat.dist] at h⟩

/-- Hell's obstruction for the graph with edges `{i, i + 2}`, a disjoint union of two paths. -/
theorem not_exists_srMap_stepTwoGraph (hpp : IsPrimePow q) (hq : 4 ≤ q) (n : ℕ) :
    ¬ ∃ F, IsSrMap tupAct tupAct
      (deletedJoin q (indCx (stepTwoGraph ((q - 1) * n + 1)))) (SW q n) F := by
  refine not_exists_srMap_of_rank hpp hq _ le_rfl (fun v => v.val) (fun v w h => Fin.ext h)
    (fun x y z hy hz hxy hxz => Fin.ext ?_) (fun x y z hy hz hxy hxz => Fin.ext ?_)
  · change Nat.dist _ _ = 2 at hy hz
    unfold Nat.dist at hy hz
    omega
  · change Nat.dist _ _ = 2 at hy hz
    unfold Nat.dist at hy hz
    omega

/-- Theorem 6.5 of arXiv:1809.03268 for `n ≥ m + 1`. -/
theorem exists_stable_three (hpp : IsPrimePow q) (hq : 4 ≤ q) (hn : m + 1 ≤ n)
    (c : Fin ((q - 1) * n + 1) → Fin m) (hV : ∀ j, q - 1 ≤ (part c j).card) :
    ∃ S : Fin q → Finset (Fin ((q - 1) * n + 1)), (∀ i, IsPathStable 3 (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsWeaklyStable S := by
  refine exists_stable_of_no_map hpp.two_le hn _ c hV le_rfl
    (not_exists_srMap_stepTwoGraph hpp hq n) fun v w hvw hlt => ?_
  have hne : v.val ≠ w.val := Fin.val_ne_of_ne hvw
  change Nat.dist _ _ = 2 ∨ _
  unfold Nat.dist at hlt ⊢
  omega

/-- **Theorem 6.5 of arXiv:1809.03268**, second assertion, for a path with `(q - 1) * n + 1`
vertices: for a prime power `q ≥ 4`, parts of at least `q - 1` vertices and at least
`(q - 1)(m + 2) + 1` vertices, there is a weakly `q`-stable almost fair splitting by `q`
pairwise disjoint `3`-stable sets. -/
theorem theorem_6_5_weak (hpp : IsPrimePow q) (hq : 4 ≤ q) (c : Fin ((q - 1) * n + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hlen : (q - 1) * (m + 2) + 1 ≤ (q - 1) * n + 1) :
    ∃ S : Fin q → Finset (Fin ((q - 1) * n + 1)), (∀ i, IsPathStable 3 (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsWeaklyStable S := by
  have hn : m + 2 ≤ n := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < q - 1)
  exact exists_stable_three hpp hq (by omega) c hV

/-- Theorem 6.5 of arXiv:1809.03268, first assertion, for paths of any length. -/
theorem theorem_6_5_general (hpp : IsPrimePow q) (hq : 4 ≤ q) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsPathStable 3 (S i)) ∧
      IsAlmostFairSplitting c S :=
  exists_stable_of_padded hpp.two_le c hV fun n c' hn hV' => by
    obtain ⟨S, hS, hfair, -⟩ := exists_stable_three hpp hq (by omega) c' hV'
    exact ⟨S, hS, hfair⟩

/-- Theorem 6.5 of arXiv:1809.03268 for paths of any length, with weak stability through a
longer path: the path `0, 1, …, N` extends at its end to a path with `(q - 1) * n + 1` vertices
whose new vertices form a new part, and this longer path has a weakly `q`-stable almost fair
splitting by `3`-stable sets, whose restriction to the original vertices is an almost fair
splitting. -/
theorem theorem_6_5_restrict (hpp : IsPrimePow q) (hq : 4 ≤ q) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) :
    ∃ (n : ℕ) (h : N ≤ (q - 1) * n) (S : Fin q → Finset (Fin ((q - 1) * n + 1))),
      (∀ i, IsPathStable 3 (S i)) ∧
      IsAlmostFairSplitting (padColor _ c) S ∧ IsWeaklyStable S ∧
      IsAlmostFairSplitting c (fun i => restrictPad h (S i)) := by
  obtain ⟨n', N', hNN, hpad, rfl, hn'⟩ := exists_padding hpp.two_le N m
  obtain ⟨S, hS, hfair, hweak⟩ :=
    exists_stable_three hpp hq (by omega) (padColor _ c) (padColor_parts_large hNN c hV hpad)
  exact ⟨n', hNN, S, hS, hfair, hweak, almostFair_restrictPad hNN c hfair⟩

/-- **Theorem 6.5 of arXiv:1809.03268**, first assertion: for a prime power `q ≥ 4` and a path
whose vertex set is partitioned into parts of at least `q - 1` vertices, with at least
`(q - 1)(m + 2) + 1` vertices, there is an almost fair splitting by `q` pairwise disjoint
`3`-stable sets. -/
theorem theorem_6_5 (hpp : IsPrimePow q) (hq : 4 ≤ q) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (_hlen : (q - 1) * (m + 2) + 1 ≤ N + 1) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsPathStable 3 (S i)) ∧
      IsAlmostFairSplitting c S :=
  theorem_6_5_general hpp hq c hV

end FairSplittings
