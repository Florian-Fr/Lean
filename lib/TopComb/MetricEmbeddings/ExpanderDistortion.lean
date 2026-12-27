module

public import TopComb.Expanders.SecondEigenvalue
public import TopComb.MetricEmbeddings.SparsestCut
public import TopComb.MetricEmbeddings.SquaredEuclideanMetrics
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
import TopComb.MetricEmbeddings.CutPseudometrics
import TopComb.MetricEmbeddings.FiniteSubsetsOfLp

/-!
# Expanders need logarithmic distortion

Let `G` be a connected graph on `n ≥ 2` vertices with degrees at most `r` and with
`β ‖x‖² ≤ xᵀ L x`, `β > 0`, for the Laplace matrix `L` and all `x` with sum zero. In every map to a
Euclidean space the sum of the squared distances over all pairs of vertices is at most `n / β` times
the sum over the edges. In the graph metric the edges have length `1`, and most distances are of
order `log n`, because the balls grow at most by the factor `r + 1`. So every Euclidean embedding
has distortion at least `c log n`, where `c > 0` depends on `r` and `β`. The same holds for `ℓ_1`,
because the distances in `ℓ_1` are squares of Euclidean distances.

## Main results

* `LapGap.mul_sum_dist_sq_le`: `β ∑_{all} ‖f u - f v‖² ≤ n ∑_{edges} ‖f u - f v‖²`.
* `card_filter_dist_le`: balls of radius `k` have at most `(r + 1)^k` vertices.
* `LapGap.log_lt_of_isDEmbeddingOf`: `D > √(β / (8 r)) log n / log (r + 1)` for every Euclidean
  `D`-embedding of the graph metric.
* `LapGap.log_lt_of_isDEmbeddingOf_sq`: `D > β log n / (4 r log (r + 1))` if the graph metric is
  approximated up to the factor `D` by squares of Euclidean distances.
* `dist_mem_squaredEuclideanCone_of_lp_one`: the distances of points of `ℓ_1` are squares of
  Euclidean distances.
* `LapGap.log_lt_of_isDEmbeddingOf_lp_one`: the lower bound for `ℓ_1`.
* `distanceRatio_le_sqrt_div_secondEigenvalue`, `distanceRatio_eq_of_eigenvector`: the largest ratio
  of the two sums is `√(n / μ₂(G))`, and it is attained at an eigenvector.

## References

* N. Linial, E. London, Y. Rabinovich, *The geometry of graphs and some of its algorithmic
  applications*, Combinatorica 15 (1995).
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Theorem 15.5.1.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace TopComb.MetricEmbeddings

open Laplacian Expanders

variable {V : Type*} [Fintype V]

/-! ### Sums over all pairs and over the edges -/

theorem sum_adjWeight_mul_sq (G : SimpleGraph V) (f : V → ℝ) :
    ∑ u, ∑ v, adjWeight G u v * (f u - f v) ^ 2 = 2 * Spectral.energy G f := by
  classical
  rw [← sum_sum_adj_eq]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [adjWeight, ite_mul, one_mul, zero_mul]

/-- **The inequality for the sums of squared distances** (J. Matoušek, *Lectures on Discrete
Geometry*, (15.4)): for a map of the vertices to an inner product space the sum of the squared
distances over all ordered pairs is at most `n / β` times the sum over the ordered pairs of adjacent
vertices. -/
theorem _root_.TopComb.Laplacian.LapGap.mul_sum_dist_sq_le {G : SimpleGraph V} {β : ℝ}
    (h : LapGap G β) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V → E) :
    β * ∑ u, ∑ v, dist (f u) (f v) ^ 2 ≤
      Fintype.card V * ∑ u, ∑ v, adjWeight G u v * dist (f u) (f v) ^ 2 := by
  have h1 := sqSum_le_of_real (φ := fun _ _ => β)
    (η := fun u v => Fintype.card V * adjWeight G u v) (fun g => ?_) f
  · simpa only [sqSum, mul_assoc, ← Finset.mul_sum] using h1
  simp only [sqSum, mul_assoc, ← Finset.mul_sum, Real.dist_eq, sq_abs]
  rw [sum_adjWeight_mul_sq]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  -- subtract the mean value
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set m := (∑ v, g v) / n with hm
  have hsum : ∑ v, (g v - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn, hm,
      mul_div_cancel₀ _ hn0.ne', sub_self]
  have h2 := h (fun v => g v - m) hsum
  have h3 := sum_sum_sq_sub fun v => g v - m
  rw [hsum] at h3
  simp only [Spectral.energy, sub_sub_sub_cancel_right] at h2 h3 ⊢
  rw [h3, ← hn]
  nlinarith [mul_le_mul_of_nonneg_left h2 hn0.le]

/-- The same inequality for the squared Euclidean metrics. -/
theorem _root_.TopComb.Laplacian.LapGap.mul_sum_le {G : SimpleGraph V} {β : ℝ} (h : LapGap G β)
    {y : V → V → ℝ} (hy : y ∈ squaredEuclideanCone V) :
    β * ∑ u, ∑ v, y u v ≤ Fintype.card V * ∑ u, ∑ v, adjWeight G u v * y u v := by
  obtain ⟨k, f, hf⟩ := hy
  simpa only [hf] using h.mul_sum_dist_sq_le f

/-! ### Distances in graphs of bounded degree -/

omit [Fintype V] in
/-- The graph distance of a connected graph is a metric. -/
theorem isMetric_graphDist {G : SimpleGraph V} (hG : G.Connected) :
    IsMetric fun u v => (G.dist u v : ℝ) where
  self u := by simp
  comm u v := by rw [G.dist_comm]
  triangle u v w := by exact_mod_cast hG.dist_triangle
  eq_of_eq_zero h := by
    rw [Nat.cast_eq_zero] at h
    exact hG.dist_eq_zero_iff.1 h

/-- In a connected graph with degrees at most `r` there are at most `(r + 1)^k` vertices at distance
at most `k` from a given vertex. -/
theorem card_filter_dist_le {G : SimpleGraph V} (hG : G.Connected) {r : ℕ}
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) (u : V) (k : ℕ) :
    #{v | G.dist u v ≤ k} ≤ (r + 1) ^ k := by
  classical
  induction k with
  | zero =>
    have h1 : ({v | G.dist u v ≤ 0} : Finset V) = {u} := by
      ext v
      simp [hG.dist_eq_zero_iff, eq_comm]
    rw [h1, Finset.card_singleton, pow_zero]
  | succ k ih =>
    have h1 : ({v | G.dist u v ≤ k + 1} : Finset V) ⊆
        ({v | G.dist u v ≤ k} : Finset V).biUnion fun w => insert w (G.neighborFinset w) := by
      intro v hv
      rw [Finset.mem_filter_univ] at hv
      rw [Finset.mem_biUnion]
      rcases hv.lt_or_eq with h | h
      · exact ⟨v, (Finset.mem_filter_univ _).2 (Nat.lt_succ_iff.1 h), Finset.mem_insert_self _ _⟩
      · rw [G.dist_comm] at h
        obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v u
        rw [h] at hp
        cases p with
        | nil => exact absurd hp (by simp)
        | @cons _ w _ hadj p =>
          rw [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
          refine ⟨w, (Finset.mem_filter_univ _).2 ?_, Finset.mem_insert_of_mem ?_⟩
          · rw [G.dist_comm]
            exact (G.dist_le p).trans hp.le
          · exact (G.mem_neighborFinset w v).2 hadj.symm
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ (r + 1)
      fun w _ => ?_).trans ?_)
    · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine le_of_eq_of_le ?_ (hr w)
      rw [← Set.ncard_coe_finset, G.coe_neighborFinset]
    · rw [pow_succ]
      exact Nat.mul_le_mul_right _ ih

/-- **Most distances are large**: in a connected graph on `n ≥ 2` vertices with degrees at most `r`,
`r ≥ 1`, the sum of the `p`-th powers of the distances from a vertex is larger than `n / 2` times
the `p`-th power of `log (n / 2) / log (r + 1)`, for `p ≥ 1`. -/
theorem lt_sum_dist_pow {G : SimpleGraph V} (hG : G.Connected) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) (hV : 2 ≤ Fintype.card V) {p : ℕ} (hp : p ≠ 0) (u : V) :
    (Fintype.card V : ℝ) / 2 * (Real.log ((Fintype.card V : ℝ) / 2) / Real.log (r + 1)) ^ p <
      ∑ v, (G.dist u v : ℝ) ^ p := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn2 : 2 ≤ n := by rw [hn]; exact_mod_cast hV
  have hr0 : (1 : ℝ) < r + 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  have hlog : 0 < Real.log (r + 1) := Real.log_pos hr0
  set L := Real.log (n / 2) / Real.log (r + 1) with hL
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg (by linarith)) hlog.le
  set F : Finset V := {v | L < G.dist u v} with hF
  -- at least half of the vertices have distance larger than `L`
  have hcard : n / 2 ≤ #F := by
    have h1 : (#(Fᶜ) : ℝ) ≤ n / 2 := by
      have h2 : Fᶜ ⊆ ({v | G.dist u v ≤ ⌊L⌋₊} : Finset V) := by
        intro v hv
        rw [Finset.mem_compl, hF, Finset.mem_filter_univ, not_lt] at hv
        exact (Finset.mem_filter_univ _).2 (Nat.le_floor hv)
      have h3 : (#(Fᶜ) : ℝ) ≤ (r + 1 : ℝ) ^ ⌊L⌋₊ := by
        exact_mod_cast (Finset.card_le_card h2).trans (card_filter_dist_le hG hr u _)
      refine h3.trans ?_
      rw [← Real.rpow_natCast]
      refine (Real.rpow_le_rpow_of_exponent_le hr0.le (Nat.floor_le hL0)).trans ?_
      rw [Real.rpow_def_of_pos (by linarith), hL, mul_div_cancel₀ _ hlog.ne',
        Real.exp_log (by linarith)]
    have h2 : (#F : ℝ) + #(Fᶜ) = n := by
      rw [hn]
      exact_mod_cast Finset.card_add_card_compl F
    linarith
  have hF0 : F.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < #F := by linarith
    exact_mod_cast this
  calc n / 2 * L ^ p ≤ #F * L ^ p := by gcongr
    _ = ∑ _v ∈ F, L ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ < ∑ v ∈ F, (G.dist u v : ℝ) ^ p := by
        refine Finset.sum_lt_sum_of_nonempty hF0 fun v hv => ?_
        rw [hF, Finset.mem_filter_univ] at hv
        exact pow_lt_pow_left₀ hv hL0 hp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => by
        positivity

/-- The sum of the powers of the graph distances over the ordered pairs of adjacent vertices is at
most `n r`. -/
theorem sum_adjWeight_mul_dist_pow_le {G : SimpleGraph V} {r : ℕ}
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) (p : ℕ) :
    ∑ u, ∑ v, adjWeight G u v * (G.dist u v : ℝ) ^ p ≤ Fintype.card V * r := by
  classical
  have h1 : ∀ u, ∑ v, adjWeight G u v * (G.dist u v : ℝ) ^ p ≤ r := fun u => by
    calc ∑ v, adjWeight G u v * (G.dist u v : ℝ) ^ p = ∑ v, if G.Adj u v then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h : G.Adj u v
          · simp [adjWeight, h, SimpleGraph.dist_eq_one_iff_adj.2 h]
          · simp [adjWeight, h]
      _ = ((G.neighborSet u).ncard : ℝ) := by
          rw [Finset.sum_boole, ← Set.ncard_coe_finset]
          congr 2
          ext v
          simp
      _ ≤ r := by exact_mod_cast hr u
  refine (Finset.sum_le_sum fun u _ => h1 u).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The Laplace matrix of a graph with degrees at most `r` on at least two vertices has no lower
bound larger than `2 r` on the functions with sum zero. -/
theorem _root_.TopComb.Laplacian.LapGap.le_two_mul_degree {G : SimpleGraph V} {β : ℝ}
    (h : LapGap G β) (hV : 2 ≤ Fintype.card V) {r : ℕ}
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) : β ≤ 2 * r := by
  classical
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h1 := h.card_mul_card_compl_le {v}
  have h2 : #(G.interedges {v} {v}ᶜ) ≤ r := by
    refine le_trans ?_ (hr v)
    rw [← G.coe_neighborFinset, Set.ncard_coe_finset]
    refine Finset.card_le_card_of_injOn Prod.snd (fun e he => ?_) fun e he e' he' hee => ?_
    · obtain ⟨h3, -, h4⟩ := (SimpleGraph.mem_interedges_iff _).1 he
      rw [Finset.mem_singleton.1 h3] at h4
      exact Finset.mem_coe.2 ((G.mem_neighborFinset _ _).2 h4)
    · have h3 := Finset.mem_singleton.1 ((SimpleGraph.mem_interedges_iff _).1 he).1
      have h4 := Finset.mem_singleton.1 ((SimpleGraph.mem_interedges_iff _).1 he').1
      exact Prod.ext (h3.trans h4.symm) hee
  have h3 : (#({v}ᶜ : Finset V) : ℝ) = Fintype.card V - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Nat.cast_sub (by omega), Nat.cast_one]
  rw [h3, Finset.card_singleton, Nat.cast_one, one_mul] at h1
  have h4 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have h5 : β * (Fintype.card V - 1 : ℝ) ≤ Fintype.card V * r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 h2) (by linarith))
    convert h1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  by_contra! h6
  nlinarith

/-! ### The lower bounds -/

/-- The common part of the lower bounds: let `y` be a squared Euclidean metric on the vertices with
`a ρ^p ≤ y ≤ A a ρ^p` for the graph metric `ρ`. Then `A > (β / (2 r)) L^p` with
`L = log (n / 2) / log (r + 1)`. -/
theorem _root_.TopComb.Laplacian.LapGap.lt_of_mem_squaredEuclideanCone {G : SimpleGraph V} {β : ℝ}
    (h : LapGap G β) (hβ : 0 < β) (hV : 2 ≤ Fintype.card V) {r : ℕ}
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) {p : ℕ} (hp : p ≠ 0) {y : V → V → ℝ}
    (hy : y ∈ squaredEuclideanCone V) {a A : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hya : ∀ u v, a * (G.dist u v : ℝ) ^ p ≤ y u v ∧ y u v ≤ A * a * (G.dist u v : ℝ) ^ p) :
    β / (2 * r) * (Real.log ((Fintype.card V : ℝ) / 2) / Real.log (r + 1)) ^ p < A := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hG := h.connected hβ
  have hr0 : (0 : ℝ) < r := by linarith [h.le_two_mul_degree hV hr]
  have hr1 : 1 ≤ r := by exact_mod_cast hr0
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set X := (Real.log (n / 2) / Real.log (r + 1)) ^ p
  have h1 : n * (n / 2 * X) < ∑ u, ∑ v, (G.dist u v : ℝ) ^ p := by
    have h2 : ∑ _u : V, n / 2 * X = n * (n / 2 * X) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← h2]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ =>
      lt_sum_dist_pow hG hr1 hr hV hp u
  have h3 : a * ∑ u, ∑ v, (G.dist u v : ℝ) ^ p ≤ ∑ u, ∑ v, y u v := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hya u v).1
  have h4 : ∑ u, ∑ v, adjWeight G u v * y u v ≤ A * a * (n * r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_adjWeight_mul_dist_pow_le hr p)
      (mul_nonneg hA ha.le))
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    calc adjWeight G u v * y u v ≤ adjWeight G u v * (A * a * (G.dist u v : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left (hya u v).2 (adjWeight_nonneg G u v)
      _ = _ := by ring
  have h5 : β * (a * (n * (n / 2 * X))) < n * (A * a * (n * r)) :=
    calc β * (a * (n * (n / 2 * X))) < β * (a * ∑ u, ∑ v, (G.dist u v : ℝ) ^ p) := by gcongr
      _ ≤ β * ∑ u, ∑ v, y u v := by gcongr
      _ ≤ n * ∑ u, ∑ v, adjWeight G u v * y u v := h.mul_sum_le hy
      _ ≤ _ := by gcongr
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have h6 : 0 < a * n ^ 2 := by positivity
  refine lt_of_mul_lt_mul_left ?_ h6.le
  linarith

/-- From `log (n / 2)` to `log n`. -/
private theorem log_lt_of_log_half_lt {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) {t D : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1 / 2) (hD : 1 ≤ D)
    (h : 2 * t * (Real.log ((n : ℝ) / 2) / Real.log (r + 1)) < D) :
    t / Real.log (r + 1) * Real.log n < D := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hr' : (2 : ℝ) ≤ r + 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hlog : Real.log 2 ≤ Real.log (r + 1) := Real.log_le_log two_pos hr'
  have hlog0 := h2.trans_le hlog
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 :=
    Real.log_div hn'.ne' two_ne_zero
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rcases le_or_gt 4 n with hn4 | hn4
  · have h5 : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn4)
    refine lt_of_le_of_lt ?_ h
    calc t / Real.log (r + 1) * Real.log n
        ≤ t / Real.log (r + 1) * (2 * Real.log ((n : ℝ) / 2)) := by
          gcongr
          linarith
      _ = _ := by ring
  · have h5 : Real.log n < Real.log 4 := Real.log_lt_log hn' (by exact_mod_cast hn4)
    have h6 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    refine lt_of_lt_of_le ?_ hD
    calc t / Real.log (r + 1) * Real.log n ≤ 1 / 2 / Real.log 2 * Real.log n := by gcongr
      _ < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one h2]
        linarith

/-- **Expanders are badly embeddable into Euclidean spaces.** Let `G` be a graph on `n ≥ 2` vertices
with degrees at most `r` and with `β ‖x‖² ≤ xᵀ L x`, `β > 0`, for all `x` with sum zero. For every
`D`-embedding of the graph metric into a Euclidean space of any dimension,
`D > c log n` with `c = √(β / (8 r)) / log (r + 1)`
(J. Matoušek, *Lectures on Discrete Geometry*, Theorem 15.5.1). -/
theorem _root_.TopComb.Laplacian.LapGap.log_lt_of_isDEmbeddingOf {G : SimpleGraph V} {β : ℝ}
    (h : LapGap G β) (hβ : 0 < β) (hV : 2 ≤ Fintype.card V) {r : ℕ}
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : V → E} {D : ℝ}
    (hf : IsDEmbeddingOf D (fun u v => (G.dist u v : ℝ)) f) :
    √(β / (8 * r)) / Real.log (r + 1) * Real.log (Fintype.card V) < D := by
  have hβr := h.le_two_mul_degree hV hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hD := hf.one_le
  obtain ⟨-, s, hs, hf'⟩ := hf
  have h1 := h.lt_of_mem_squaredEuclideanCone hβ hV hr two_ne_zero
    (dist_sq_mem_squaredEuclideanCone f) (pow_pos hs 2) (sq_nonneg D) fun u v => by
      obtain ⟨h1, h2⟩ := hf' u v
      have h3 : 0 ≤ s * (G.dist u v : ℝ) := by positivity
      constructor
      · rw [← mul_pow]
        exact pow_le_pow_left₀ h3 h1 2
      · rw [← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ dist_nonneg h2 2
  refine log_lt_of_log_half_lt hV (by exact_mod_cast hr0) (Real.sqrt_nonneg _) ?_ hD ?_
  · rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by linarith) (lt_of_eq_of_lt ?_ h1)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
    norm_num

/-- **Expanders are not close to squared Euclidean metrics**: if the graph metric `ρ` satisfies
`a ρ ≤ y ≤ D a ρ` for a squared Euclidean metric `y` and some `a > 0`, `D ≥ 1`, then `D > c log n`
with `c = β / (4 r log (r + 1))`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem _root_.TopComb.Laplacian.LapGap.log_lt_of_isDEmbeddingOf_sq {G : SimpleGraph V} {β : ℝ}
    (h : LapGap G β) (hβ : 0 < β) (hV : 2 ≤ Fintype.card V) {r : ℕ}
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) {y : V → V → ℝ} (hy : y ∈ squaredEuclideanCone V)
    {a D : ℝ} (hD : 1 ≤ D) (ha : 0 < a)
    (hya : ∀ u v, a * G.dist u v ≤ y u v ∧ y u v ≤ D * a * G.dist u v) :
    β / (4 * r) / Real.log (r + 1) * Real.log (Fintype.card V) < D := by
  have hβr := h.le_two_mul_degree hV hr
  have hr0 : (0 : ℝ) < r := by linarith
  have h1 := h.lt_of_mem_squaredEuclideanCone (A := D) hβ hV hr one_ne_zero hy ha (by linarith)
    fun u v => by simpa only [pow_one] using hya u v
  refine log_lt_of_log_half_lt hV (by exact_mod_cast hr0) (by positivity) ?_ hD ?_
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · refine lt_of_eq_of_lt ?_ h1
    rw [pow_one]
    congr 1
    field_simp
    norm_num

/-! ### Embeddings into `ℓ_1` -/

/-- **Line pseudometrics are squared Euclidean metrics**: `|φ(u) - φ(v)|` is a sum of cut
pseudometrics with positive coefficients, and a cut pseudometric is its own square. -/
theorem abs_sub_mem_squaredEuclideanCone (φ : V → ℝ) :
    (fun u v => |φ u - φ v|) ∈ squaredEuclideanCone V := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun _ => 0, fun u => isEmptyElim u⟩
  obtain ⟨m, a, A, -, ha, -, h⟩ := exists_abs_sub_eq_sum_cutDist φ
  have h1 : (fun u v => |φ u - φ v|) = ∑ i, a i • cutDist (A i) := by
    ext u v
    rw [h, Finset.sum_apply, Finset.sum_apply]
    rfl
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => (squaredEuclideanCone V).smul_mem (ha i).le ?_
  have h2 : cutDist (A i) = fun u v => dist (if u ∈ A i then (1 : ℝ) else 0)
      (if v ∈ A i then (1 : ℝ) else 0) ^ 2 := by
    ext u v
    by_cases hu : u ∈ A i <;> by_cases hv : v ∈ A i <;> simp [cutDist, hu, hv]
  rw [h2]
  exact dist_sq_mem_squaredEuclideanCone fun u => if u ∈ A i then (1 : ℝ) else 0

/-- **`ℓ_1`-metrics are squared Euclidean metrics** on finite sets
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem dist_mem_squaredEuclideanCone_of_lp_one {ι : Type*} (f : V → lp (fun _ : ι => ℝ) 1) :
    (fun u v => dist (f u) (f v)) ∈ squaredEuclideanCone V := by
  obtain ⟨g, hg⟩ := exists_dist_eq_piLp ENNReal.one_ne_top f
  have h1 : (fun u v => dist (f u) (f v)) = ∑ i, fun u v => |g u i - g v i| := by
    ext u v
    rw [← hg, PiLp.dist_eq_of_L1, Finset.sum_apply, Finset.sum_apply]
    rfl
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => abs_sub_mem_squaredEuclideanCone fun u => g u i

/-- **Expanders are badly embeddable into `ℓ_1`**: for every `D`-embedding of the graph metric into
a space `ℓ_1`, `D > c log n` with `c = β / (4 r log (r + 1))`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem _root_.TopComb.Laplacian.LapGap.log_lt_of_isDEmbeddingOf_lp_one {G : SimpleGraph V} {β : ℝ}
    (h : LapGap G β) (hβ : 0 < β) (hV : 2 ≤ Fintype.card V) {r : ℕ}
    (hr : ∀ v, (G.neighborSet v).ncard ≤ r) {ι : Type*} {f : V → lp (fun _ : ι => ℝ) 1} {D : ℝ}
    (hf : IsDEmbeddingOf D (fun u v => (G.dist u v : ℝ)) f) :
    β / (4 * r) / Real.log (r + 1) * Real.log (Fintype.card V) < D := by
  obtain ⟨hD, s, hs, h1⟩ := hf
  exact h.log_lt_of_isDEmbeddingOf_sq hβ hV hr (dist_mem_squaredEuclideanCone_of_lp_one f) hD hs h1

/-! ### The largest ratio -/

/-- For the edges of a connected graph and all pairs of vertices the ratio of the sums of squared
distances is at most `√(n / μ₂(G))` for every map to an inner product space
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem distanceRatio_le_sqrt_div_secondEigenvalue {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Fintype.card V) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V → E) : distanceRatio (adjWeight G) (fun _ _ => 1) (fun u v => dist (f u) (f v)) ≤
      √(Fintype.card V / secondEigenvalue G) := by
  have hμ := secondEigenvalue_pos hV hG
  have h1 := (lapGap_secondEigenvalue G).mul_sum_dist_sq_le f
  refine Real.sqrt_le_sqrt ?_
  have h2 := sqSum_nonneg (adjWeight_nonneg G) fun u v => dist (f u) (f v)
  refine div_le_of_le_mul₀ h2 (by positivity) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ, mul_comm]
  simpa only [sqSum, one_mul] using h1

/-- The ratio `√(n / μ₂(G))` is attained on the line, by an eigenvector for the second eigenvalue
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem distanceRatio_eq_of_eigenvector [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) {x : V → ℝ} (hx : x ≠ 0) (hsum : ∑ v, x v = 0)
    (hL : (G.lapMatrix ℝ).mulVec x = secondEigenvalue G • x) :
    distanceRatio (adjWeight G) (fun _ _ => 1) (fun u v => dist (x u) (x v)) =
      √(Fintype.card V / secondEigenvalue G) := by
  have hμ := secondEigenvalue_pos hV hG
  have h0 : 0 < ∑ v, x v ^ 2 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun v _ => sq_nonneg _) ⟨v, Finset.mem_univ v, by
      have : x v ≠ 0 := hv
      positivity⟩
  have h1 : sqSum (fun _ _ => 1) (fun u v => dist (x u) (x v)) =
      2 * (Fintype.card V * ∑ v, x v ^ 2) := by
    simp only [sqSum, one_mul, Real.dist_eq, sq_abs]
    rw [sum_sum_sq_sub, hsum]
    ring
  have h2 : sqSum (adjWeight G) (fun u v => dist (x u) (x v)) =
      2 * (secondEigenvalue G * ∑ v, x v ^ 2) := by
    simp only [sqSum, Real.dist_eq, sq_abs]
    rw [sum_adjWeight_mul_sq, ← dotProduct_lapMatrix_eq_energy, hL, dotProduct_smul, smul_eq_mul,
      dotProduct]
    simp only [sq]
  rw [distanceRatio, h1, h2]
  congr 1
  field_simp

end TopComb.MetricEmbeddings
