module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TopComb.Girth.ExtremalNumber
public import TopComb.MetricEmbeddings.Distortion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TopComb.Girth.IncidenceGraphs
import TopComb.Girth.RandomGraphs
import TopComb.MetricEmbeddings.JohnsonLindenstrauss

/-!
# Lower bounds for the distortion by counting

A graph with many edges and without short cycles has many subgraphs with essentially different
distances. If all of them have embeddings with small distortion into the same normed space of
dimension `d`, then the images can be rounded to the points of a net, and `d` cannot be small.

## Main results

* `truncatedDist H ℓ`: the metric `min (ℓ, d_H)` of a graph `H`; `isMetric_truncatedDist`.
* `maxEdges_le_mul_logb`: if every metric on `n` points has a `D`-embedding into a normed space of
  dimension `d` and `D < ℓ`, then `maxEdges ℓ n ≤ n d log₂ (16 D ℓ / (ℓ - D))`.
* `exists_forall_mul_le_finrank`, `exists_forall_mul_sqrt_le_finrank`,
  `exists_forall_mul_rpow_le_finrank`: the dimension is at least of the order `n`, `n^(1/2)`,
  `n^(1/3)` for `D < 3`, `D < 5`, `D < 7`.
* `exists_isMetric_forall_log_div_le`: for `n ≥ 3` there is a metric on `n` points such that every
  embedding into a Euclidean space has a distortion of at least `log n / (64 log log n)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.3.
* J. Matoušek, *On the distortion required for embedding finite metric spaces into normed spaces*,
  Israel J. Math. 93 (1996).
* J. Bourgain, *On Lipschitz embedding of finite metric spaces in Hilbert space*, Israel J. Math. 52
  (1985).
-/

public section

open Finset Metric Module Real SimpleGraph TopComb.Girth
open scoped NNReal

namespace TopComb.MetricEmbeddings

/-! ### The truncated metric of a graph -/

section Truncated

variable {V : Type*}

/-- The distance of two vertices of a graph, but at most `ℓ`; vertices of different components have
the distance `ℓ`. -/
noncomputable def truncatedDist (H : SimpleGraph V) (ℓ : ℕ) (u v : V) : ℝ :=
  ((min (ℓ : ℕ∞) (H.edist u v)).toNat : ℝ)

variable {H : SimpleGraph V} {ℓ : ℕ} {u v : V}

private theorem coe_toNat_min (a : ℕ∞) (ℓ : ℕ) :
    ((min (ℓ : ℕ∞) a).toNat : ℕ∞) = min (ℓ : ℕ∞) a :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top ℓ) (min_le_left _ _))

theorem truncatedDist_le (H : SimpleGraph V) (ℓ : ℕ) (u v : V) : truncatedDist H ℓ u v ≤ ℓ := by
  have h : ((min (ℓ : ℕ∞) (H.edist u v)).toNat : ℕ∞) ≤ ℓ := by
    rw [coe_toNat_min]
    exact min_le_left _ _
  exact Nat.cast_le.2 (by exact_mod_cast h)

theorem truncatedDist_eq (h : (ℓ : ℕ∞) ≤ H.edist u v) : truncatedDist H ℓ u v = ℓ := by
  rw [truncatedDist, min_eq_left h, ENat.toNat_natCast]

theorem truncatedDist_le_one (h : H.Adj u v) : truncatedDist H ℓ u v ≤ 1 := by
  have h : ((min (ℓ : ℕ∞) (H.edist u v)).toNat : ℕ∞) ≤ (1 : ℕ) := by
    rw [coe_toNat_min, edist_eq_one_iff_adj.2 h]
    exact min_le_right _ _
  unfold truncatedDist
  exact_mod_cast h

/-- The truncated distances are a metric. -/
theorem isMetric_truncatedDist (H : SimpleGraph V) (hℓ : 1 ≤ ℓ) :
    IsMetric (truncatedDist H ℓ) where
  self u := by simp [truncatedDist]
  comm u v := by rw [truncatedDist, truncatedDist, edist_comm]
  triangle u v w := by
    have h : ((min (ℓ : ℕ∞) (H.edist u w)).toNat : ℕ∞) ≤
        ((min (ℓ : ℕ∞) (H.edist u v)).toNat + (min (ℓ : ℕ∞) (H.edist v w)).toNat : ℕ) := by
      rw [Nat.cast_add, coe_toNat_min, coe_toNat_min, coe_toNat_min]
      rcases le_total (ℓ : ℕ∞) (H.edist u v) with h1 | h1
      · rw [min_eq_left h1]
        exact (min_le_left _ _).trans le_self_add
      rcases le_total (ℓ : ℕ∞) (H.edist v w) with h2 | h2
      · rw [min_eq_left h2]
        exact (min_le_left _ _).trans le_add_self
      · rw [min_eq_right h1, min_eq_right h2]
        exact (min_le_right _ _).trans SimpleGraph.edist_triangle
    unfold truncatedDist
    exact_mod_cast h
  eq_of_eq_zero {u v} h := by
    have h1 : (min (ℓ : ℕ∞) (H.edist u v)).toNat = 0 := by
      rw [truncatedDist] at h
      exact_mod_cast h
    have h2 := coe_toNat_min (H.edist u v) ℓ
    rw [h1, Nat.cast_zero] at h2
    rcases min_choice (ℓ : ℕ∞) (H.edist u v) with h3 | h3
    · rw [h3] at h2
      exact absurd (show 0 = ℓ by exact_mod_cast h2) (by omega)
    · rw [h3] at h2
      exact edist_eq_zero_iff.1 h2.symm

/-- If `G` has no cycles of length at most `ℓ`, then the ends of an edge of `G` that is missing in
the subgraph `H` have the truncated distance `ℓ` in `H`. -/
theorem truncatedDist_eq_of_not_adj {G : SimpleGraph V} (hG : (ℓ : ℕ∞) < G.egirth) (hle : H ≤ G)
    (hadj : G.Adj u v) (hnot : ¬H.Adj u v) : truncatedDist H ℓ u v = ℓ := by
  classical
  refine truncatedDist_eq (not_lt.1 fun hlt => hnot ?_)
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hlt.ne_top
  have hpk : p.length < ℓ := by exact_mod_cast hp ▸ hlt
  have h1 := mem_edges_of_isPath_of_lt_egirth hadj (p.bypass_isPath.mapLe hle) (by
    refine lt_of_le_of_lt ?_ hG
    rw [Walk.length_map]
    exact_mod_cast p.length_bypass_le_length.trans_lt hpk)
  rw [Walk.edges_mapLe_eq_edges] at h1
  exact p.bypass.edges_subset_edgeSet h1

end Truncated

/-! ### Distortion and dimension -/

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ Z] in
/-- A `D`-embedding of a metric on `n` points with distances at most `ℓ` into the ball with the
radius `ℓ`. -/
private theorem exists_contracting {n : ℕ} {ρ : Fin n → Fin n → ℝ} {D ℓ : ℝ}
    (hρ : ∀ u v, ρ u v ≤ ℓ) (h : ∃ f : Fin n → Z, IsDEmbeddingOf D ρ f) :
    ∃ f : Fin n → Z, (∀ u, f u ∈ closedBall 0 ℓ) ∧
      ∀ u v, ρ u v / D ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ ρ u v := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨c, -, hc⟩ := hf.exists_smul_contracting
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨a⟩⟩
  · exact ⟨f, fun u => (hn.false u).elim, fun u => (hn.false u).elim⟩
  refine ⟨fun u => c • f u - c • f a, fun u => ?_, fun u v => ?_⟩
  · rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact (hc u a).2.trans (hρ u a)
  · rw [dist_sub_right]
    exact hc u v

/-- **Distortion and dimension.** If every metric on `n` points has a `D`-embedding into the normed
space `Z` of dimension `d`, and if `D < ℓ`, then
`maxEdges ℓ n ≤ n d log₂ (16 D ℓ / (ℓ - D))`.
(J. Matoušek, *Lectures on Discrete Geometry*, Proposition 15.3.3.) -/
theorem maxEdges_le_mul_logb {D : ℝ} {ℓ n : ℕ} (hD : D < ℓ)
    (h : ∀ ρ : Fin n → Fin n → ℝ, IsMetric ρ → ∃ f : Fin n → Z, IsDEmbeddingOf D ρ f) :
    (maxEdges ℓ n : ℝ) ≤ n * finrank ℝ Z * logb 2 (16 * D * ℓ / (ℓ - D)) := by
  classical
  -- the condition `1 ≤ D` is a part of the definition of a `D`-embedding
  have hD1 : 1 ≤ D := by
    obtain ⟨f, hf⟩ := h _ (isMetric_truncatedDist ⊥ le_rfl)
    exact hf.one_le
  have hD0 : 0 < D := by linarith
  have hℓ1 : (1 : ℝ) < ℓ := by linarith
  have hℓ : 1 ≤ ℓ := by exact_mod_cast hℓ1.le
  have hℓD : 0 < (ℓ : ℝ) - D := by linarith
  obtain ⟨G, hG, hm⟩ := exists_ncard_edgeSet_eq_maxEdges ℓ n
  rw [← coe_edgeFinset, Set.ncard_coe_finset] at hm
  -- the net
  set β : ℝ := (ℓ - D) / (4 * D) with hβ
  have hβ0 : 0 < β := by positivity
  have hβD : ℓ / D = 1 + 4 * β := by rw [hβ]; field_simp; ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ≥0, (η : ℝ) = 2 / 3 * β := ⟨_, coe_toNNReal _ (by positivity)⟩
  obtain ⟨N, -, hN, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall (E := Z)
    (A := closedBall 0 ((ℓ : ℝ≥0) : ℝ)) (x := 0) (r := (ℓ : ℝ≥0))
    (ε := η) (by
      rintro rfl
      rw [NNReal.coe_zero] at hη
      linarith) subset_rfl
  have hN' : ∀ z ∈ closedBall (0 : Z) ℓ, ∃ y ∈ N, dist z y ≤ 2 / 3 * β := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := hN (by simpa using hz)
    refine ⟨y, hy, ?_⟩
    have h1 : edist z y ≤ (η : ENNReal) := hzy
    rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist, hη] at h1
    exact h1
  have hcard' : (#N : ℝ) ≤ (16 * D * ℓ / (ℓ - D)) ^ finrank ℝ Z := by
    refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have h1 : 16 * D * ℓ / (ℓ - D) = 4 * ℓ / β := by rw [hβ]; field_simp; ring
    have h2 : β ≤ ℓ := by
      rw [hβ, div_le_iff₀ (by positivity)]
      nlinarith
    rw [h1, NNReal.coe_natCast, hη, le_div_iff₀ hβ0]
    have h3 : (1 + 2 * (ℓ : ℝ) / (2 / 3 * β)) * β = β + 3 * ℓ := by field_simp
    linarith
  -- the embeddings of the subgraphs and the rounding
  let H : Finset (Sym2 (Fin n)) → SimpleGraph (Fin n) := fun T => fromEdgeSet T
  have hf : ∀ T, ∃ g : Fin n → N, ∀ u v,
      truncatedDist (H T) ℓ u v / D - 4 / 3 * β ≤ dist (g u : Z) (g v) ∧
        dist (g u : Z) (g v) ≤ truncatedDist (H T) ℓ u v + 4 / 3 * β := by
    intro T
    obtain ⟨f, hf1, hf2⟩ := exists_contracting (Z := Z) (D := D)
      (truncatedDist_le (H T) ℓ) (h _ (isMetric_truncatedDist (H T) hℓ))
    choose g hgN hg using fun u => hN' (f u) (hf1 u)
    refine ⟨fun u => ⟨g u, hgN u⟩, fun u v => ?_⟩
    have h1 := hf2 u v
    have h2 := dist_triangle4 (f u) (g u) (g v) (f v)
    have h3 := dist_triangle4 (g u) (f u) (f v) (g v)
    rw [dist_comm (g v) (f v)] at h2
    rw [dist_comm (g u) (f u)] at h3
    have h4 := hg u
    have h5 := hg v
    constructor <;> dsimp only <;> linarith
  choose g hg using hf
  -- different subgraphs have different maps
  have hinj : Set.InjOn g (G.edgeFinset.powerset : Finset (Finset (Sym2 (Fin n)))) := by
    have key : ∀ T T', T ⊆ G.edgeFinset → T' ⊆ G.edgeFinset → g T = g T' → T ⊆ T' := by
      intro T T' hT hT' hgT e he
      by_contra hne
      have hadj := hT he
      induction e with | _ u v
      rw [mem_edgeFinset, mem_edgeSet] at hadj
      have h1 : (H T).Adj u v := (fromEdgeSet_adj _).2 ⟨he, hadj.ne⟩
      have h2 : ¬(H T').Adj u v := fun h => hne ((fromEdgeSet_adj _).1 h).1
      have hle : H T' ≤ G := fun x y hxy => by
        have := hT' (mem_coe.1 ((fromEdgeSet_adj _).1 hxy).1)
        rwa [mem_edgeFinset, mem_edgeSet] at this
      have h3 := (hg T u v).2
      have h4 := (hg T' u v).1
      rw [truncatedDist_eq_of_not_adj hG hle hadj h2, hβD, ← hgT] at h4
      have h5 := truncatedDist_le_one (ℓ := ℓ) h1
      linarith
    intro T hT T' hT' hgT
    rw [mem_coe, mem_powerset] at hT hT'
    exact (key T T' hT hT' hgT).antisymm (key T' T hT' hT hgT.symm)
  have hcount : 2 ^ maxEdges ℓ n ≤ #N ^ n := by
    have := card_le_card_of_injOn g (fun _ _ => mem_univ _) hinj
    rw [card_powerset, hm] at this
    simpa using this
  -- the calculation
  have hK : (0 : ℝ) < 16 * D * ℓ / (ℓ - D) := by positivity
  have h1 : (2 : ℝ) ^ maxEdges ℓ n ≤ (16 * D * ℓ / (ℓ - D)) ^ (finrank ℝ Z * n) := by
    rw [pow_mul]
    refine le_trans (by exact_mod_cast hcount) (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard' n)
  have h2 := logb_le_logb_of_le one_lt_two (by positivity) h1
  rw [logb_pow, logb_pow, logb_self_eq_one one_lt_two, mul_one] at h2
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

/-! ### The dimension for a fixed distortion -/

omit [FiniteDimensional ℝ Z] in
/-- A lower bound for `maxEdges ℓ n` gives a lower bound for the dimension if `D < ℓ`. -/
theorem exists_forall_mul_rpow_le_finrank_of_le {D : ℝ} {ℓ : ℕ} (hD : D < ℓ) {a γ : ℝ} (ha : 0 < a)
    (hℓ : ∀ n : ℕ, 2 ≤ n → a * (n * (n : ℝ) ^ γ) ≤ maxEdges ℓ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [FiniteDimensional ℝ Z],
      (∀ ρ : Fin n → Fin n → ℝ, IsMetric ρ → ∃ f : Fin n → Z, IsDEmbeddingOf D ρ f) →
        c * (n : ℝ) ^ γ ≤ finrank ℝ Z := by
  set K : ℝ := max 1 (logb 2 (16 * D * ℓ / (ℓ - D))) with hK
  have hK0 : 0 < K := one_pos.trans_le (le_max_left _ _)
  refine ⟨a / K, by positivity, fun n hn Z _ _ _ h => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := (hℓ n hn).trans (maxEdges_le_mul_logb hD h)
  have h2 : (n : ℝ) * finrank ℝ Z * logb 2 (16 * D * ℓ / (ℓ - D)) ≤ n * finrank ℝ Z * K := by
    gcongr
    exact le_max_right _ _
  have h3 : n * (a * (n : ℝ) ^ γ) ≤ n * (finrank ℝ Z * K) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
  exact le_of_mul_le_mul_left h3 hn0

/-- **Distortion smaller than `3`** requires a dimension of the order `n`.
(J. Matoušek, *Lectures on Discrete Geometry*, Corollary 15.3.4.) -/
theorem exists_forall_mul_le_finrank {D : ℝ} (hD : D < 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [FiniteDimensional ℝ Z],
      (∀ ρ : Fin n → Fin n → ℝ, IsMetric ρ → ∃ f : Fin n → Z, IsDEmbeddingOf D ρ f) →
        c * n ≤ finrank ℝ Z := by
  have h := exists_forall_mul_rpow_le_finrank_of_le (ℓ := 3) (γ := 1) (a := 1 / 8)
    (by exact_mod_cast hD) (by norm_num) fun n hn => by
      rw [maxEdges_three, rpow_one]
      have h1 : n * n ≤ 8 * (n / 2 * ((n + 1) / 2)) := by
        obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
        · rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
          nlinarith
        · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
          have : 1 ≤ k := by omega
          nlinarith
      have h2 : (n : ℝ) * n ≤ 8 * ((n / 2 * ((n + 1) / 2) : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
  simpa only [rpow_one] using h

/-- **Distortion smaller than `5`** requires a dimension of the order `n^(1/2)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Corollary 15.3.4.) -/
theorem exists_forall_mul_sqrt_le_finrank {D : ℝ} (hD : D < 5) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [FiniteDimensional ℝ Z],
      (∀ ρ : Fin n → Fin n → ℝ, IsMetric ρ → ∃ f : Fin n → Z, IsDEmbeddingOf D ρ f) →
        c * √n ≤ finrank ℝ Z := by
  simp only [sqrt_eq_rpow]
  refine exists_forall_mul_rpow_le_finrank_of_le (ℓ := 5) (a := 1 / 32) (by exact_mod_cast hD)
    (by norm_num) fun n hn => ?_
  have h := rpow_div_le_maxEdges_five hn
  rw [rpow_add (by exact_mod_cast (by omega : 0 < n)), rpow_one] at h
  linarith

/-- **Distortion smaller than `7`** requires a dimension of the order `n^(1/3)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Corollary 15.3.4.) -/
theorem exists_forall_mul_rpow_le_finrank {D : ℝ} (hD : D < 7) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [FiniteDimensional ℝ Z],
      (∀ ρ : Fin n → Fin n → ℝ, IsMetric ρ → ∃ f : Fin n → Z, IsDEmbeddingOf D ρ f) →
        c * (n : ℝ) ^ (1 / 3 : ℝ) ≤ finrank ℝ Z := by
  refine exists_forall_mul_rpow_le_finrank_of_le (ℓ := 7) (a := 1 / 64) (by exact_mod_cast hD)
    (by norm_num) fun n hn => ?_
  have h := rpow_div_le_maxEdges_seven hn
  rw [rpow_add (by exact_mod_cast (by omega : 0 < n)), rpow_one] at h
  linarith

/-! ### Euclidean spaces of arbitrary dimension -/

/-- **A lower bound for Euclidean spaces.** For every `n ≥ 3` there is a metric on `n` points such
that every embedding into a real inner product space has a distortion of at least
`log n / (64 log log n)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Proposition 15.3.5.) -/
theorem exists_isMetric_forall_log_div_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ ρ : Fin n → Fin n → ℝ, IsMetric ρ ∧
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Fin n → E) (D : ℝ),
        IsDEmbeddingOf D ρ f → log n / (64 * log (log n)) ≤ D := by
  by_contra! hcon
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L : ℝ := log n with hL
  set D₀ : ℝ := L / (64 * log L) with hD₀
  have hL1 : 1.09 < L := by
    have h1 : log 3 ≤ L := log_le_log (by norm_num) hn3
    have h2 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / exp 1 by positivity)
    rw [log_div (by norm_num) (exp_pos 1).ne', log_exp, inv_div] at h2
    linarith [exp_one_lt_d9]
  have hL0 : 0 < L := by linarith
  have hM0 : 0 < log L := log_pos (by linarith)
  -- some embedding has a distortion smaller than `D₀`, so `D₀ > 1` and `L` is large
  have hD1 : 1 < D₀ := by
    obtain ⟨E, _, _, f, D, hf, hD⟩ := hcon _ (isMetric_truncatedDist ⊥ le_rfl)
    exact hf.one_le.trans_lt hD
  have hLM : 64 * log L < L := by rwa [hD₀, one_lt_div (by positivity)] at hD1
  have hL60 : 60 < L := by
    have h1 := one_sub_inv_le_log_of_pos hL0
    have h2 : 64 * (L - 1) < L * L := by
      have h3 : 64 * (1 - L⁻¹) < L := by linarith
      calc 64 * (L - 1) = 64 * (1 - L⁻¹) * L := by field_simp
        _ < _ := by gcongr
    by_contra! h4
    nlinarith
  -- embeddings into a Euclidean space of small dimension
  set k : ℕ := ⌈41 * L⌉₊ with hk
  have hk1 : (k : ℝ) ≤ 42 * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 41 * L by positivity)
    linarith
  have hemb : ∀ ρ : Fin n → Fin n → ℝ, IsMetric ρ →
      ∃ f : Fin n → EuclideanSpace ℝ (Fin k), IsDEmbeddingOf (2 * D₀) ρ f := by
    intro ρ hρ
    obtain ⟨E, _, _, f, D, hf, hD⟩ := hcon ρ hρ
    obtain ⟨T, hT⟩ := exists_continuousLinearMap_isDEmbeddingOf (ι := Fin k) f one_pos le_rfl (by
      rw [Fintype.card_fin, Fintype.card_fin, one_pow, one_mul]
      exact Nat.le_ceil _)
    obtain ⟨-, r, hr, h1⟩ := hT
    obtain ⟨h2, s, hs, h3⟩ := hf
    refine ⟨fun v => T (f v), by linarith, r * s, by positivity, fun u v => ⟨?_, ?_⟩⟩
    · calc r * s * ρ u v = r * (s * ρ u v) := by ring
        _ ≤ r * dist (f u) (f v) := by gcongr; exact (h3 u v).1
        _ ≤ _ := (h1 u v).1
    · have h4 := hρ.nonneg u v
      calc _ ≤ (1 + 1) * r * dist (f u) (f v) := (h1 u v).2
        _ ≤ (1 + 1) * r * (D * s * ρ u v) := by gcongr; exact (h3 u v).2
        _ ≤ (1 + 1) * r * (D₀ * s * ρ u v) := by gcongr
        _ = _ := by ring
  -- the two bounds for the number of edges
  set ℓ : ℕ := ⌈4 * D₀⌉₊ with hℓ
  have hℓ1 : 4 * D₀ ≤ ℓ := Nat.le_ceil _
  have hℓ2 : (ℓ : ℝ) < 4 * D₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hℓ3 : 3 ≤ ℓ := by
    have : (3 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hup := maxEdges_le_mul_logb (ℓ := ℓ) (by linarith) hemb
  have hlow := (rpow_div_nine_le_maxEdges hℓ3 (by omega : 2 ≤ n)).trans hup
  rw [finrank_euclideanSpace_fin, rpow_add hn0, rpow_one] at hlow
  have hlog : logb 2 (16 * (2 * D₀) * ℓ / (ℓ - 2 * D₀)) ≤ 2 * L := by
    have h1 : 16 * (2 * D₀) * ℓ / (ℓ - 2 * D₀) ≤ L := by
      have h2 : 64 * D₀ ≤ L := by
        rw [hD₀, show 64 * (L / (64 * log L)) = L / log L by field_simp]
        refine div_le_self hL0.le ?_
        have := one_sub_inv_le_log_of_pos (show 0 < L / 4 by positivity)
        have h5 : (L / 4)⁻¹ ≤ 1 / 15 := by
          rw [inv_div, div_le_div_iff₀ hL0 (by norm_num)]
          linarith
        have h6 : log (L / 4) = log L - 2 * log 2 := by
          rw [log_div hL0.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
          norm_num
        linarith [Real.log_two_gt_d9]
      refine le_trans ?_ h2
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h3 := log_two_gt_d9
    calc _ ≤ logb 2 L := logb_le_logb_of_le one_lt_two (by
          have : 0 < (ℓ : ℝ) - 2 * D₀ := by linarith
          positivity) h1
      _ = log L / log 2 := rfl
      _ ≤ 2 * L := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [log_le_sub_one_of_pos hL0]
  have hpow : L ^ 16 ≤ (n : ℝ) ^ (1 / ((ℓ : ℝ) - 1)) := by
    have h1 : (0 : ℝ) < ℓ - 1 := by linarith
    rw [rpow_def_of_pos hn0, ← hL]
    calc L ^ 16 = exp (16 * log L) := by
          rw [show (16 : ℝ) = (16 : ℕ) by norm_num, exp_nat_mul, exp_log hL0]
      _ ≤ _ := by
        rw [exp_le_exp, mul_one_div, le_div_iff₀ h1]
        calc 16 * log L * (ℓ - 1) ≤ 16 * log L * (4 * D₀) := by gcongr; linarith
          _ = L := by rw [hD₀]; field_simp; norm_num
  have h1 : n * (1 / 9 * L ^ 16) ≤ n * (42 * L * (2 * L)) := by
    calc n * (1 / 9 * L ^ 16) ≤ 1 / 9 * (n * (n : ℝ) ^ (1 / ((ℓ : ℝ) - 1))) := by
          rw [mul_left_comm]
          gcongr
      _ ≤ n * k * logb 2 (16 * (2 * D₀) * ℓ / (ℓ - 2 * D₀)) := hlow
      _ ≤ n * k * (2 * L) := by gcongr
      _ ≤ n * (42 * L) * (2 * L) := by gcongr
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left h1 hn0
  have h3 : L ^ 4 ≤ L ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : 3600 * L ^ 2 ≤ L ^ 4 := by
    have : (3600 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith [sq_nonneg L]
  nlinarith [sq_nonneg L, pow_pos hL0 2]

end TopComb.MetricEmbeddings
