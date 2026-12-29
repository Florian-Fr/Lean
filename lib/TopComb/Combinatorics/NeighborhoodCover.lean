module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Covering a graph by the neighborhoods of `k` vertices

A graph with `n` vertices and average degree `c n` has `k` vertices whose neighborhoods together
cover at least `min (1 - (1 - c) ^ k) (√c) * n` vertices. The first vertex has the maximum degree
`s n`, and the others are random. The expected size of the union is at least `F(s) n` for
`F(s) = s + (c - s²) ∑_{i < k - 1} (1 - s)^i`, and `F(s)` is at least the minimum of
`1 - (1 - c) ^ k` and `√c` for `c ≤ s ≤ √c`.

## Main results

* `min_le_add_mul_geom_sum`: the inequality for `F(s)`.
* `exists_sum_le_card_biUnion_inter`: for a graph with all degrees at most `s n` and every set `T`
  of vertices there are `m` vertices whose neighborhoods cover at least
  `(∑_{u ∈ T} deg u) ∑_{i < m} (1 - s)^i / n` vertices of `T`.
* `exists_min_mul_card_le_card_biUnion_neighborFinset`: the theorem for `k` vertices, possibly with
  repetitions; `..._of_le` is the version for average degree at least `c n`.
* `exists_card_eq_and_min_mul_card_le_card_biUnion_neighborFinset`: the version with `k` distinct
  vertices, for `k ≤ n`.

`TopComb.Combinatorics.NeighborhoodCoverSharp` shows that the bound is optimal up to `o(n)`.

## References

* J. Pach, *How large part of a graph can be covered by the neighborhoods of k vertices?*,
  arXiv:2604.27639.
-/

public section

open Finset

namespace TopComb.NeighborhoodCover

/-! ### The inequality in one variable -/

/-- For nonnegative coefficients `a i`, the quotient `(∑_{i < m} a i x^i) / x^m` decreases for
`x > 0`. -/
private theorem sum_mul_pow_mul_pow_le {m : ℕ} {a : ℕ → ℝ} (ha : ∀ i < m, 0 ≤ a i) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∑ i ∈ range m, a i * y ^ i) * x ^ m ≤ (∑ i ∈ range m, a i * x ^ i) * y ^ m := by
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
  have h1 : x ^ (j + 1) ≤ y ^ (j + 1) := pow_le_pow_left₀ hx hxy _
  have h2 : 0 ≤ a i * y ^ i * x ^ i :=
    mul_nonneg (mul_nonneg (ha i (mem_range.1 hi)) (pow_nonneg (hx.trans hxy) i)) (pow_nonneg hx i)
  rw [add_assoc, pow_add x i, pow_add y i]
  linarith [mul_le_mul_of_nonneg_left h1 h2]

/-- **The inequality in one variable**, Lemma 2 of arXiv:2604.27639, where the geometric sum is
written as the quotient `(1 - (1 - s) ^ m) / s`, with `m = k - 1`. -/
theorem min_le_add_mul_geom_sum (m : ℕ) {c s : ℝ} (hc : 0 ≤ c) (hcs : c ≤ s) (hs : s ≤ √c) :
    min (1 - (1 - c) ^ (m + 1)) (√c) ≤ s + (c - s ^ 2) * ∑ i ∈ range m, (1 - s) ^ i := by
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc
  obtain rfl | hs := hs.eq_or_lt
  · simp [hsq]
  -- strict inequalities: `0 < c < √c < 1`
  set r := √c with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg c
  have hr1 : r < 1 := by nlinarith
  have hc0 : 0 < c := by
    refine hc.lt_of_ne fun h => ?_
    rw [hr, ← h, Real.sqrt_zero] at hs
    linarith
  have hgs : s * ∑ i ∈ range m, (1 - s) ^ i = 1 - (1 - s) ^ m := by
    linear_combination -(geom_sum_mul (1 - s) m)
  have hgc : c * ∑ i ∈ range m, (1 - c) ^ i = 1 - (1 - c) ^ m := by
    linear_combination -(geom_sum_mul (1 - c) m)
  rcases le_total (1 - (1 - c) ^ (m + 1)) r with h | h
  · -- the bound `1 - (1 - c) ^ (m + 1)`
    rw [min_eq_left h]
    have hgr : r * ∑ i ∈ range m, (1 - r) ^ i = 1 - (1 - r) ^ m := by
      linear_combination -(geom_sum_mul (1 - r) m)
    -- the difference has the factor `s - c`
    have key : ∀ y : ℝ, (1 - c) ^ (m + 1) - y ^ (m + 1) - (1 - c - y) * ∑ i ∈ range m, y ^ i =
        (1 - c - y) * (y ^ m - ∑ i ∈ range m, (1 - (1 - c) ^ (m - i)) * y ^ i) := fun y => by
      have h1 := (Commute.all y (1 - c)).geom_sum₂_mul (m + 1)
      rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] at h1
      have h2 : ∑ i ∈ range m, y ^ i * (1 - c) ^ (m - i) =
          ∑ i ∈ range m, y ^ i - ∑ i ∈ range m, (1 - (1 - c) ^ (m - i)) * y ^ i := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [h2] at h1
      linear_combination h1
    have ha : ∀ i < m, 0 ≤ 1 - (1 - c) ^ (m - i) := fun i _ =>
      sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
    have hr' : ∑ i ∈ range m, (1 - (1 - c) ^ (m - i)) * (1 - r) ^ i ≤ (1 - r) ^ m := by
      refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := 1 - c - (1 - r)) ?_ (by linarith))
      rw [← key]
      have : (r - c) * ∑ i ∈ range m, (1 - r) ^ i = (1 - r) * (1 - (1 - r) ^ m) := by
        linear_combination (1 - r) * hgr + (∑ i ∈ range m, (1 - r) ^ i) * hsq
      rw [pow_succ (1 - r)]
      linarith
    have hs' : ∑ i ∈ range m, (1 - (1 - c) ^ (m - i)) * (1 - s) ^ i ≤ (1 - s) ^ m := by
      have h1 := sum_mul_pow_mul_pow_le ha (x := 1 - r) (y := 1 - s) (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right hr' (pow_nonneg (by linarith : 0 ≤ 1 - s) m)
      have h3 : 0 < (1 - r) ^ m := pow_pos (by linarith) m
      exact le_of_mul_le_mul_right (h1.trans (h2.trans_eq (mul_comm _ _))) h3
    have h4 := mul_nonneg (by linarith : 0 ≤ 1 - c - (1 - s)) (sub_nonneg.2 hs')
    rw [← key, pow_succ (1 - s)] at h4
    linear_combination h4 - (1 - s) * hgs
  · -- the bound `√c`
    rw [min_eq_right h]
    -- the difference has the factor `√c - s`
    suffices h' : (1 - s) ^ m ≤ r * ∑ i ∈ range m, (1 - s) ^ i by
      have h1 := mul_nonneg (sub_nonneg.2 hs.le) (sub_nonneg.2 h')
      linear_combination h1 - (r - s) * hgs + (∑ i ∈ range m, (1 - s) ^ i) * hsq
    have h1 : (1 - c) ^ m * (1 + r) ≤ 1 := by
      refine le_of_mul_le_mul_right (a := 1 - r) ?_ (by linarith)
      rw [pow_succ] at h
      linear_combination h - (1 - c) ^ m * hsq
    have h2 : (1 - c) ^ m ≤ r * ∑ i ∈ range m, (1 - c) ^ i := by
      refine le_of_mul_le_mul_left (a := r) ?_ (by nlinarith)
      linear_combination h1 - hgc - (∑ i ∈ range m, (1 - c) ^ i) * hsq
    have h3 := sum_mul_pow_mul_pow_le (m := m) (a := fun _ => r) (fun _ _ => hr0)
      (x := 1 - s) (y := 1 - c) (by linarith) (by linarith)
    simp only [← mul_sum] at h3
    have h4 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith : 0 ≤ 1 - s) m)
    exact le_of_mul_le_mul_right ((mul_comm _ _).trans_le (h4.trans h3))
      (pow_pos (by nlinarith) m)

/-! ### Random vertices -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The average over all `m`-tuples of vertices.** If all degrees in `T` are at most `s n`, then
some `m` vertices have neighborhoods that cover at least `(∑_{u ∈ T} deg u) ∑_{i < m} (1 - s)^i / n`
vertices of `T`. -/
theorem exists_sum_le_card_biUnion_inter [Nonempty V] (T : Finset V) {s : ℝ} (hs1 : s ≤ 1)
    (hs : ∀ u ∈ T, (G.degree u : ℝ) ≤ s * Fintype.card V) (m : ℕ) :
    ∃ w : Fin m → V, (∑ u ∈ T, (G.degree u : ℝ)) * (∑ i ∈ range m, (1 - s) ^ i) ≤
      #((univ.biUnion fun i => G.neighborFinset (w i)) ∩ T) * Fintype.card V := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  -- the tuples with no neighbor of `u`
  have hcount : ∀ u, (#{w : Fin m → V | ∀ i, w i ∉ G.neighborFinset u} : ℝ) =
      (n - G.degree u) ^ m := fun u => by
    have : ({w : Fin m → V | ∀ i, w i ∉ G.neighborFinset u} : Finset (Fin m → V)) =
        Fintype.piFinset fun _ => (G.neighborFinset u)ᶜ := by ext w; simp
    rw [this, Fintype.card_piFinset_const, Nat.cast_pow, card_compl,
      G.card_neighborFinset_eq_degree, Nat.cast_sub (G.degree_lt_card_verts u).le]
  have hsum : ∑ w : Fin m → V, (#((univ.biUnion fun i => G.neighborFinset (w i)) ∩ T) : ℝ) =
      ∑ u ∈ T, (n ^ m - (n - G.degree u) ^ m) := by
    have h1 : ∀ w : Fin m → V, (#((univ.biUnion fun i => G.neighborFinset (w i)) ∩ T) : ℝ) =
        ∑ u ∈ T, (1 - if ∀ i, w i ∉ G.neighborFinset u then 1 else 0 : ℝ) := fun w => by
      rw [inter_comm, ← filter_mem_eq_inter, card_filter]
      push_cast
      refine sum_congr rfl fun u _ => ?_
      have : (u ∈ univ.biUnion fun i => G.neighborFinset (w i)) ↔
          ¬ ∀ i, w i ∉ G.neighborFinset u := by simp [G.adj_comm]
      by_cases h : ∀ i, w i ∉ G.neighborFinset u
      · rw [ite_eq_right (this.not.2 (not_not.2 h)), ite_eq_left h, sub_self]
      · rw [ite_eq_left (this.2 h), ite_eq_right h, sub_zero]
    simp only [h1]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_sub_distrib, sum_boole, hcount]
    simp [hn]
  -- the term of `u`
  have hterm : ∀ u ∈ T, G.degree u * (∑ i ∈ range m, (1 - s) ^ i) * n ^ m ≤
      (n ^ m - (n - G.degree u) ^ m) * n := fun u hu => by
    set d : ℝ := (G.degree u : ℝ)
    set x := d / n with hx
    have hd : d = x * n := by rw [hx, div_mul_cancel₀ _ hn0.ne']
    have hxs : x ≤ s := (div_le_iff₀ hn0).2 (hs u hu)
    have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hn0.le
    have h1 : ∑ i ∈ range m, (1 - s) ^ i ≤ ∑ i ∈ range m, (1 - x) ^ i :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) (by linarith) i
    have h2 := geom_sum_mul (1 - x) m
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hx0 (pow_nonneg hn0.le (m + 1)))
    have h4 : (n - x * n) ^ m = (1 - x) ^ m * n ^ m := by rw [← mul_pow]; ring
    rw [hd, h4]
    rw [pow_succ] at h3
    linear_combination h3 - n ^ m * n * h2
  obtain ⟨w, -, hw⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin m → V)))
    (f := fun _ => (∑ u ∈ T, (G.degree u : ℝ)) * (∑ i ∈ range m, (1 - s) ^ i))
    (g := fun w : Fin m → V => (#((univ.biUnion fun i => G.neighborFinset (w i)) ∩ T) : ℝ) * n)
    univ_nonempty (by
      rw [sum_const, ← sum_mul, hsum, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, ← hn, sum_mul, sum_mul, mul_sum]
      exact sum_le_sum fun u hu => (mul_comm _ _).trans_le (hterm u hu))
  exact ⟨w, hw⟩

/-! ### The theorem -/

/-- **Covering by `k` neighborhoods, for average degree at least `c n`.** -/
theorem exists_min_mul_card_le_card_biUnion_neighborFinset_of_le [Nonempty V] {c : ℝ} (hc : 0 ≤ c)
    (h : c * Fintype.card V ≤ (∑ v, (G.degree v : ℝ)) / Fintype.card V) (k : ℕ) :
    ∃ u : Fin k → V, min (1 - (1 - c) ^ k) (√c) * Fintype.card V ≤
      #(univ.biUnion fun i => G.neighborFinset (u i)) := by
  obtain _ | m := k
  · exact ⟨Fin.elim0, by simp [Real.sqrt_nonneg]⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hn0] at h
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  set S := G.neighborFinset v with hS
  set s := G.degree v / n with hs
  have hsn : (G.degree v : ℝ) = s * n := by rw [hs, div_mul_cancel₀ _ hn0.ne']
  have hdeg : ∀ u, (G.degree u : ℝ) ≤ s * n := fun u => by
    rw [← hsn, ← hv]
    exact_mod_cast G.degree_le_maxDegree u
  have hSc : (#S : ℝ) = s * n := by rw [hS, G.card_neighborFinset_eq_degree, hsn]
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hn0).2 (by rw [hn]; exact_mod_cast (G.degree_lt_card_verts v).le)
  have hsumle : ∀ T : Finset V, ∑ u ∈ T, (G.degree u : ℝ) ≤ #T * (s * n) := fun T => by
    simpa using sum_le_sum fun u (_ : u ∈ T) => hdeg u
  have hcs : c ≤ s := by
    have h1 := h.trans (hsumle univ)
    rw [card_univ, ← hn, mul_comm n, mul_assoc, mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 (mul_pos hn0 hn0)
  rcases le_or_gt (√c) s with hr | hr
  · -- one vertex suffices
    refine ⟨fun _ => v, (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hr) hn0.le).trans ?_⟩
    rw [← hSc]
    exact_mod_cast card_le_card (subset_biUnion_of_mem (fun _ : Fin (m + 1) => S) (mem_univ 0))
  -- the degree sum outside `S`
  have hT : (c - s ^ 2) * n * n ≤ ∑ u ∈ Sᶜ, (G.degree u : ℝ) := by
    have h1 := hsumle S
    rw [hSc] at h1
    have h2 := sum_add_sum_compl S fun u => (G.degree u : ℝ)
    linear_combination h + h1 - h2
  obtain ⟨w, hw⟩ := exists_sum_le_card_biUnion_inter G Sᶜ hs1 (fun u _ => hdeg u) m
  rw [← hn] at hw
  refine ⟨Fin.cons v w, ?_⟩
  have hunion : #S + #((univ.biUnion fun i => G.neighborFinset (w i)) ∩ Sᶜ) ≤
      #(univ.biUnion fun i => G.neighborFinset ((Fin.cons v w : Fin (m + 1) → V) i)) := by
    rw [← card_union_of_disjoint (disjoint_compl_right.mono_right inter_subset_right)]
    refine card_le_card (union_subset (fun x hx => ?_) fun x hx => ?_)
    · exact mem_biUnion.2 ⟨0, mem_univ _, by simpa [hS] using hx⟩
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 (mem_inter.1 hx).1
      exact mem_biUnion.2 ⟨i.succ, mem_univ _, by simpa using hi⟩
  have hunion' : (#S : ℝ) + #((univ.biUnion fun i => G.neighborFinset (w i)) ∩ Sᶜ) ≤
      #(univ.biUnion fun i => G.neighborFinset ((Fin.cons v w : Fin (m + 1) → V) i)) := by
    exact_mod_cast hunion
  refine le_trans ?_ hunion'
  have hq : 0 ≤ ∑ i ∈ range m, (1 - s) ^ i := sum_nonneg fun i _ => pow_nonneg (by linarith) i
  have h3 := (mul_le_mul_of_nonneg_right hT hq).trans hw
  have h4 : (c - s ^ 2) * n * ∑ i ∈ range m, (1 - s) ^ i ≤
      #((univ.biUnion fun i => G.neighborFinset (w i)) ∩ Sᶜ) :=
    le_of_mul_le_mul_right (by linear_combination h3) hn0
  have h5 := mul_le_mul_of_nonneg_right (min_le_add_mul_geom_sum m hc hcs hr.le) hn0.le
  rw [hSc]
  linear_combination h5 + h4

/-- **Covering a graph by the neighborhoods of `k` vertices**, Theorem 1 of arXiv:2604.27639: a
graph with `n ≥ 1` vertices and average degree `c n` has vertices `u₀, …, u_{k-1}`, possibly with
repetitions, whose neighborhoods together cover at least `min (1 - (1 - c) ^ k) (√c) * n` vertices.
The number `c` lies in `[0, 1]`, because it is determined by the graph. -/
theorem exists_min_mul_card_le_card_biUnion_neighborFinset [Nonempty V] {c : ℝ}
    (h : (∑ v, (G.degree v : ℝ)) / Fintype.card V = c * Fintype.card V) (k : ℕ) :
    ∃ u : Fin k → V, min (1 - (1 - c) ^ k) (√c) * Fintype.card V ≤
      #(univ.biUnion fun i => G.neighborFinset (u i)) := by
  refine exists_min_mul_card_le_card_biUnion_neighborFinset_of_le G ?_ h.ge k
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ v, (G.degree v : ℝ)) / Fintype.card V :=
    div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hn0.le
  rw [h] at h0
  exact nonneg_of_mul_nonneg_left h0 hn0

/-- **Covering by the neighborhoods of `k` distinct vertices**: the vertices in Theorem 1 of
arXiv:2604.27639 can be chosen distinct if `k ≤ n`. -/
theorem exists_card_eq_and_min_mul_card_le_card_biUnion_neighborFinset [Nonempty V] {c : ℝ}
    (h : (∑ v, (G.degree v : ℝ)) / Fintype.card V = c * Fintype.card V) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ U : Finset V, #U = k ∧ min (1 - (1 - c) ^ k) (√c) * Fintype.card V ≤
      #(U.biUnion fun u => G.neighborFinset u) := by
  obtain ⟨u, hu⟩ := exists_min_mul_card_le_card_biUnion_neighborFinset G h k
  obtain ⟨U, h1, h2⟩ := exists_superset_card_eq (s := univ.image u)
    (card_image_le.trans_eq (by simp)) hk
  refine ⟨U, h2, hu.trans ?_⟩
  exact_mod_cast card_le_card (biUnion_subset.2 fun i _ =>
    subset_biUnion_of_mem (fun u => G.neighborFinset u) (h1 (mem_image_of_mem u (mem_univ i))))

end TopComb.NeighborhoodCover
