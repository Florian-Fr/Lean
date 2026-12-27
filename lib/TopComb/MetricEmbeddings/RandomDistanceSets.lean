module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TopComb.Probability.BernoulliSamples
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Distances to random subsets of a finite metric space

For a subset `A` of a finite metric space `V` the function `x ↦ ρ(x, A)` has the Lipschitz constant
`1`. This module gives the estimates for random sets `A` that are used for embeddings into the
spaces `ℓ_∞` and `ℓ_p`: for two points `u, v` and a suitable density of `A`, the difference
`|ρ(u, A) - ρ(v, A)|` is large with a probability that is bounded below. A random subset contains
each point independently with probability `p`; probabilities are finite sums
(`TopComb.FiniteSample.bernoulliProb`). All results hold for pseudometric spaces.

## Main results

* `bernoulliProb_hits_and_avoids`: a random set meets `S` and avoids `T` with probability
  `(1 - (1 - p)^|S|) (1 - p)^|T|`, for disjoint `S`, `T`.
* `exists_le_bernoulliProb_div_le`: with `n` points, `q ≥ 1` and `p = n^(-1/q)` there is
  `j ∈ {1, …, q}` such that a random set of density `min (1/2) (p^j)` satisfies
  `|ρ(u, A) - ρ(v, A)| ≥ ρ(u, v) / (2 q - 1)` with probability at least `p / 12`.
* `exists_sum_eq_and_le_bernoulliProb`: there are `Δ_1, …, Δ_q ≥ 0`, `q = ⌊log₂ n⌋ + 1`, with the
  sum `ρ(u, v) / 4`, such that a random set of density `2^(-j)` satisfies
  `|ρ(u, A) - ρ(v, A)| ≥ Δ_j` with probability at least `1 / 12`.
* `exists_sum_pow_card_le`: a choice of `m` samples for which the number of successes is large for
  all of finitely many events at the same time.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Lemmas 15.6.3 and 15.7.2.
* J. Bourgain, *On Lipschitz embedding of finite metric spaces in Hilbert space*, Israel J. Math. 52
  (1985), 46–52.
-/

public section

open Finset Metric TopComb.FiniteSample

namespace TopComb.MetricEmbeddings

/-! ### Random sets that meet one set and avoid another -/

section Samples

variable {α : Type*} {V S T : Finset α} {p : ℝ}

/-- **Hitting and avoiding.** A random subset of `V` with density `p` meets `S` and avoids `T` with
probability `(1 - (1 - p)^|S|) (1 - p)^|T|`, for disjoint subsets `S`, `T` of `V`. -/
theorem bernoulliProb_hits_and_avoids (hS : S ⊆ V) (hT : T ⊆ V) (hST : Disjoint S T) (p : ℝ) :
    bernoulliProb p V (fun A => ¬Disjoint S A ∧ Disjoint T A) =
      (1 - (1 - p) ^ #S) * (1 - p) ^ #T := by
  classical
  have h1 := bernoulliProb_disjoint hT p
  have h2 := bernoulliProb_disjoint (union_subset hS hT) p
  have h3 : bernoulliProb p V (fun A => Disjoint T A) =
      bernoulliProb p V (fun A => ¬Disjoint S A ∧ Disjoint T A) +
        bernoulliProb p V (fun A => Disjoint (S ∪ T) A) := by
    simp only [bernoulliProb]
    rw [← bernoulliMean_add]
    refine bernoulliMean_congr fun A _ => ?_
    simp only [disjoint_union_left]
    by_cases h : Disjoint S A <;> by_cases h' : Disjoint T A <;> simp [h, h']
  rw [card_union_of_disjoint hST, pow_add] at h2
  linarith

private theorem quarter_le_pow (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) {t : ℕ} (ht : p * t ≤ 1) :
    1 / 4 ≤ (1 - p) ^ t := by
  have h1 : Real.exp (-(2 * Real.log 2) * p) ≤ 1 - p := by
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-Real.log 2))
      (by linarith : 0 ≤ 1 - 2 * p) (by linarith : 0 ≤ 2 * p) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
      Real.exp_log two_pos] at h
    calc _ = Real.exp (2 * p * -Real.log 2) := by ring_nf
      _ ≤ _ := h
      _ = 1 - p := by ring
  have hlog := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  calc (1 / 4 : ℝ) = Real.exp (-(2 * Real.log 2)) := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log two_pos]
        norm_num
    _ ≤ Real.exp (t * (-(2 * Real.log 2) * p)) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_nonneg hlog (sub_nonneg.2 ht)]
    _ = Real.exp (-(2 * Real.log 2) * p) ^ t := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) h1 t

/-- **The probability of a good set.** Let `S`, `T` be disjoint and let `p ≤ 1/2` be a density with
`p |T| ≤ 1` and `p |S| ≥ x`, where `0 ≤ x ≤ 1/2`. Then a random set of density `p` meets `S` and
avoids `T` with probability at least `x / 6`. -/
theorem div_six_le_bernoulliProb_hits_and_avoids (hS : S ⊆ V) (hT : T ⊆ V) (hST : Disjoint S T)
    (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hpT : p * #T ≤ 1) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2)
    (hpS : x ≤ p * #S) : x / 6 ≤ bernoulliProb p V fun A => ¬Disjoint S A ∧ Disjoint T A := by
  rw [bernoulliProb_hits_and_avoids hS hT hST]
  have h1 : (1 - p) ^ #S ≤ 1 - 2 / 3 * x := calc
    (1 - p) ^ #S ≤ Real.exp (-p) ^ #S :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (-(p * #S)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    _ ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
    _ ≤ 1 - 2 / 3 * x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
  calc x / 6 = 2 / 3 * x * (1 / 4) := by ring
    _ ≤ _ := mul_le_mul (by linarith) (quarter_le_pow hp hp2 hpT) (by norm_num) (by linarith)

end Samples

/-! ### Distances to a set that separates two balls -/

section Balls

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

private theorem disjoint_balls {u v : V} {r s : ℝ} (h : r + s ≤ dist u v) :
    Disjoint ({x | dist x u ≤ r} : Finset V) ({x | dist x v < s} : Finset V) := by
  rw [disjoint_left]
  intro x hx hx'
  rw [mem_filter_univ] at hx hx'
  linarith [dist_triangle_left u v x]

/-- If `A` meets the closed ball of radius `r` around `u` and avoids the open ball of radius `s`
around `v`, then `ρ(v, A) - ρ(u, A) ≥ s - r`. -/
theorem sub_le_infDist_sub_infDist {u v : V} {r s : ℝ} {A : Finset V}
    (h1 : ¬Disjoint ({x | dist x u ≤ r} : Finset V) A)
    (h2 : Disjoint ({x | dist x v < s} : Finset V) A) :
    s - r ≤ infDist v A - infDist u A := by
  obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.1 h1
  rw [mem_filter_univ] at hx
  have h3 : infDist u A ≤ r :=
    (infDist_le_dist_of_mem (mem_coe.2 hxA)).trans (by rwa [dist_comm])
  have h4 : s ≤ infDist v A := by
    refine (le_infDist ⟨x, mem_coe.2 hxA⟩).2 fun {y} hy => ?_
    by_contra! h
    exact disjoint_left.1 h2 (mem_filter_univ _ |>.2 (by rwa [dist_comm])) (mem_coe.1 hy)
  linarith

/-- **Two balls.** Let the closed ball of radius `r` around `u` have at least `x / p` points, and
let the open ball of radius `s` around `v` have at most `1 / p` points, `p ≤ 1/2`, `x ≤ 1/2`. If
`r + s ≤ ρ(u, v)`, then a random set `A` of density `p` satisfies `|ρ(u, A) - ρ(v, A)| ≥ s - r` with
probability at least `x / 6`. -/
theorem div_six_le_bernoulliProb_infDist {u v : V} {r s p x : ℝ} (h : r + s ≤ dist u v)
    (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2)
    (hpS : x ≤ p * #({y | dist y u ≤ r} : Finset V))
    (hpT : p * #({y | dist y v < s} : Finset V) ≤ 1) :
    x / 6 ≤ bernoulliProb p univ fun A : Finset V => s - r ≤ |infDist u A - infDist v A| := by
  refine (div_six_le_bernoulliProb_hits_and_avoids (subset_univ _) (subset_univ _)
    (disjoint_balls h) hp hp2 hpT hx hx2 hpS).trans
    (bernoulliProb_mono hp (by linarith) fun A _ hA => ?_)
  rw [abs_sub_comm]
  exact (sub_le_infDist_sub_infDist hA.1 hA.2).trans (le_abs_self _)

/-! ### Distances for one density -/

/-- **The density for a pair of points.** Let `V` have `n` points, let `q ≥ 1` and `p = n^(-1/q)`.
For all `u, v` there is `j ∈ {1, …, q}` such that a random set `A` of density `min (1/2) (p^j)`
satisfies `|ρ(u, A) - ρ(v, A)| ≥ ρ(u, v) / (2 q - 1)` with probability at least `p / 12`.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.6.3.) -/
theorem exists_le_bernoulliProb_div_le {q : ℕ} (hq : 1 ≤ q) {p : ℝ}
    (hp : p = (Fintype.card V : ℝ) ^ (-(1 / q : ℝ))) (u v : V) :
    ∃ j ∈ Icc 1 q, p / 12 ≤ bernoulliProb (min (1 / 2) (p ^ j)) univ fun A : Finset V =>
      dist u v / (2 * q - 1) ≤ |infDist u A - infDist v A| := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u⟩
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : 0 < p := hp ▸ Real.rpow_pos_of_pos (by linarith) _
  have hpq : p ^ q * Fintype.card V = 1 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), neg_mul,
      one_div_mul_cancel (by positivity), Real.rpow_neg_one, inv_mul_cancel₀ (by linarith)]
  have hp1 : p ≤ 1 := by
    rw [hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by
      rw [neg_nonpos]
      positivity)
  set δ := dist u v / (2 * q - 1) with hδ
  have hδ0 : 0 ≤ δ := div_nonneg dist_nonneg (by linarith)
  have hδq : (2 * q - 1) * δ = dist u v := mul_div_cancel₀ _ (by linarith)
  -- the centers and the numbers of points of the balls
  let c : ℕ → V := fun t => if Even t then u else v
  let N : ℕ → ℝ := fun t => #({y | dist y (c t) ≤ t * δ} : Finset V)
  -- the last ball that has at least `p^(-t)` points
  obtain ⟨t, htq, h1, h2⟩ : ∃ t < q, 1 ≤ p ^ t * N t ∧ p ^ (t + 1) * N (t + 1) ≤ 1 := by
    by_contra! hcon
    have key : ∀ t ≤ q, 1 ≤ p ^ t * N t := by
      intro t
      induction t with
      | zero =>
        intro _
        have : 0 < #({y | dist y (c 0) ≤ (0 : ℕ) * δ} : Finset V) :=
          card_pos.2 ⟨c 0, by simp⟩
        simpa [N, Nat.one_le_cast] using Nat.one_le_iff_ne_zero.2 this.ne'
      | succ t ih => exact fun ht => (hcon t ht (ih (by omega))).le
    have h3 := hcon (q - 1) (by omega) (key _ (by omega))
    rw [Nat.sub_add_cancel hq] at h3
    have h4 : N q ≤ Fintype.card V := Nat.cast_le.2 (card_le_univ _)
    have := mul_le_mul_of_nonneg_left h4 (pow_nonneg hp0.le q)
    linarith
  refine ⟨t + 1, mem_Icc.2 ⟨by omega, htq⟩, ?_⟩
  set P := min (1 / 2 : ℝ) (p ^ (t + 1)) with hP
  have hP0 : 0 ≤ P := le_min (by norm_num) (by positivity)
  have htq' : (t : ℝ) + 1 ≤ q := by exact_mod_cast htq
  have hc : dist (c t) (c (t + 1)) = dist u v := by
    by_cases h : Even t
    · simp [c, h, Nat.even_add_one]
    · simp [c, h, Nat.even_add_one, dist_comm]
  have hN0 : 0 ≤ N t := Nat.cast_nonneg _
  have hN1 : 1 ≤ N t := by
    have := mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le hp1 (n := t)) hN0
    linarith
  have key := div_six_le_bernoulliProb_infDist (u := c t) (v := c (t + 1)) (r := t * δ)
    (s := ((t + 1 : ℕ) : ℝ) * δ) (p := P) (x := min (1 / 2) p)
    (by rw [hc, ← hδq]; push_cast; nlinarith) hP0 (min_le_left _ _)
    (le_min (by norm_num) hp0.le) (min_le_left _ _) ?_ ?_
  · refine le_trans ?_ (key.trans (bernoulliProb_mono hP0 ((min_le_left _ _).trans (by norm_num))
      fun A _ hA => ?_))
    · rcases min_cases (1 / 2 : ℝ) p with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    · have hA' : δ ≤ |infDist (c t) A - infDist (c (t + 1)) A| := by
        refine le_trans (le_of_eq ?_) hA
        push_cast
        ring
      by_cases h : Even t
      · simpa [c, h, Nat.even_add_one] using hA'
      · rw [abs_sub_comm]
        simpa [c, h, Nat.even_add_one] using hA'
  · change _ ≤ P * N t
    rcases min_cases (1 / 2 : ℝ) (p ^ (t + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hP, h]
    · exact (min_le_left _ _).trans (by linarith)
    · refine (min_le_right _ _).trans ?_
      rw [pow_succ]
      nlinarith
  · have h5 : (#({y | dist y (c (t + 1)) < ((t + 1 : ℕ) : ℝ) * δ} : Finset V) : ℝ) ≤ N (t + 1) :=
      Nat.cast_le.2 <| card_le_card fun y hy => by
        rw [mem_filter_univ] at hy ⊢
        exact hy.le
    calc _ ≤ p ^ (t + 1) * N (t + 1) :=
          mul_le_mul (min_le_right _ _) h5 (Nat.cast_nonneg _) (by positivity)
      _ ≤ 1 := h2

/-! ### Distances for all densities `2^(-j)` -/

/-- The radius for the number `M`: the least one for which both closed balls have at least `M`
points, but at most `R`. -/
private theorem exists_radius (u v : V) {R : ℝ} (hR : 0 ≤ R) (M : ℕ) :
    ∃ r, 0 ≤ r ∧ r ≤ R ∧ (r < R → M ≤ #({y | dist y u ≤ r} : Finset V) ∧
      M ≤ #({y | dist y v ≤ r} : Finset V)) ∧
      (0 < r → #({y | dist y u < r} : Finset V) < M ∨ #({y | dist y v < r} : Finset V) < M) := by
  classical
  let D : Finset ℝ := insert 0 (univ.image (fun y => dist y u) ∪ univ.image fun y => dist y v)
  let G : ℝ → Prop := fun r => M ≤ #({y | dist y u ≤ r} : Finset V) ∧
      M ≤ #({y | dist y v ≤ r} : Finset V)
  let F : Finset ℝ := insert R (D.filter fun r => r < R ∧ G r)
  have hD : ∀ r ∈ D, 0 ≤ r := by
    intro r hr
    simp only [D, mem_insert, mem_union, mem_image, mem_univ, true_and] at hr
    rcases hr with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [le_rfl, dist_nonneg, dist_nonneg]
  obtain ⟨r, hrF, hmin⟩ := F.exists_min_image id ⟨R, mem_insert_self _ _⟩
  have hrR : r ≤ R := hmin R (mem_insert_self _ _)
  have hr : r = R ∨ r ∈ D ∧ r < R ∧ G r := by simpa [F] using hrF
  refine ⟨r, ?_, hrR, fun h => (hr.resolve_left h.ne).2.2, fun h0 => ?_⟩
  · rcases hr with h | h
    exacts [h ▸ hR, hD r h.1]
  by_contra! hcon
  -- the largest distance that is smaller than `r`
  obtain ⟨s, hs, hmax⟩ := (D.filter (· < r)).exists_max_image id
    ⟨0, mem_filter.2 ⟨mem_insert_self _ _, h0⟩⟩
  obtain ⟨hsD, hsr⟩ := mem_filter.1 hs
  have hG : G s := by
    refine ⟨hcon.1.trans (card_le_card fun y hy => ?_), hcon.2.trans (card_le_card fun y hy => ?_)⟩
    all_goals
      rw [mem_filter_univ] at hy ⊢
      exact hmax _ (mem_filter.2 ⟨by simp [D], hy⟩)
  have := hmin s (mem_insert_of_mem (mem_filter.2 ⟨hsD, hsr.trans_le hrR, hG⟩))
  exact absurd hsr (not_lt.2 this)

/-- **Contributions of the densities `2^(-j)`.** Let `V` have `n` points and let
`q = ⌊log₂ n⌋ + 1`. For all `u, v` there are numbers `Δ_1, …, Δ_q ≥ 0` with the sum `ρ(u, v) / 4`
such that for `j = 1, …, q` a random set `A` of density `2^(-j)` satisfies
`|ρ(u, A) - ρ(v, A)| ≥ Δ_j` with probability at least `1 / 12`.
(J. Matoušek, *Lectures on Discrete Geometry*, Lemma 15.7.2.) -/
theorem exists_sum_eq_and_le_bernoulliProb (u v : V) :
    ∃ Δ : ℕ → ℝ, (∀ j, 0 ≤ Δ j) ∧
      ∑ j ∈ Icc 1 (Nat.log 2 (Fintype.card V) + 1), Δ j = dist u v / 4 ∧
      ∀ j, 1 ≤ j → 1 / 12 ≤ bernoulliProb ((1 / 2) ^ j) univ fun A : Finset V =>
        Δ j ≤ |infDist u A - infDist v A| := by
  set R := dist u v / 4 with hR
  have hR0 : 0 ≤ R := by positivity
  choose r h0 hrR hlt hpos using fun j : ℕ => exists_radius u v hR0 (2 ^ j)
  have hself : ∀ (x : V) {s : ℝ}, 0 < s → 1 ≤ #({y | dist y x < s} : Finset V) := fun x s hs =>
    card_pos.2 ⟨x, by simpa using hs⟩
  have hsub : ∀ (x : V) {s t : ℝ}, s < t →
      #({y | dist y x ≤ s} : Finset V) ≤ #({y | dist y x < t} : Finset V) := fun x s t hst =>
    card_le_card fun y hy => by
      rw [mem_filter_univ] at hy ⊢
      exact hy.trans_lt hst
  have hmono : Monotone r := monotone_nat_of_le_succ fun j => by
    by_contra! h
    obtain ⟨h1, h2⟩ := hlt (j + 1) (h.trans_le (hrR j))
    have h3 : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right two_pos j.le_succ
    rcases hpos j ((h0 _).trans_lt h) with h4 | h4
    · exact absurd h4 (not_lt.2 (h3.trans (h1.trans (hsub u h))))
    · exact absurd h4 (not_lt.2 (h3.trans (h2.trans (hsub v h))))
  have hr0 : r 0 = 0 := by
    by_contra h
    have h' := lt_of_le_of_ne (h0 0) (Ne.symm h)
    rcases hpos 0 h' with h4 | h4
    · exact absurd h4 (not_lt.2 (hself u h'))
    · exact absurd h4 (not_lt.2 (hself v h'))
  have hrq : r (Nat.log 2 (Fintype.card V) + 1) = R := by
    refine le_antisymm (hrR _) (not_lt.1 fun h => ?_)
    have h1 := (hlt _ h).1.trans (card_le_univ _)
    exact absurd h1 (not_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
  refine ⟨fun j => r j - r (j - 1), fun j => sub_nonneg.2 (hmono (Nat.sub_le _ _)), ?_, ?_⟩
  · have h1 : ∀ m : ℕ, ∑ j ∈ Icc 1 m, (r j - r (j - 1)) = r m - r 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_Icc_succ_top (by omega), ih]
        simp
    rw [h1, hr0, hrq, sub_zero]
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ (i + 1) := by positivity
  have hp2 : ((1 : ℝ) / 2) ^ (i + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    have := pow_le_one₀ (n := i) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    linarith
  rcases eq_or_lt_of_le (hmono i.le_succ) with h | h
  · -- a term `0`
    have h1 : bernoulliProb ((1 / 2 : ℝ) ^ (i + 1)) (univ : Finset V)
        (fun A => r (i + 1) - r i ≤ |infDist u A - infDist v A|) = 1 := by
      refine (bernoulliMean_congr fun A _ => ite_eq_left ?_).trans
        (bernoulliMean_const ((1 / 2 : ℝ) ^ (i + 1)) (univ : Finset V) 1)
      rw [← h, sub_self]
      exact abs_nonneg _
    rw [h1]
    norm_num
  obtain ⟨h1, h2⟩ := hlt i (h.trans_le (hrR _))
  have hrr : r i + r (i + 1) ≤ dist u v := by
    have := hrR i
    have := hrR (i + 1)
    have : 0 ≤ dist u v := dist_nonneg
    linarith
  have hpow : ((1 : ℝ) / 2) ^ (i + 1) * 2 ^ (i + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have hS : ∀ {k : ℕ}, 2 ^ i ≤ k → (1 / 2 : ℝ) ≤ (1 / 2) ^ (i + 1) * k := fun {k} hk => by
    have h3 : (2 : ℝ) ^ i ≤ k := by exact_mod_cast hk
    have h4 := mul_le_mul_of_nonneg_left h3 hp0
    rw [pow_succ 2] at hpow
    linarith
  have hT : ∀ {k : ℕ}, k < 2 ^ (i + 1) → (1 / 2 : ℝ) ^ (i + 1) * k ≤ 1 := fun {k} hk => by
    have h3 : (k : ℝ) ≤ 2 ^ (i + 1) := by exact_mod_cast hk.le
    exact (mul_le_mul_of_nonneg_left h3 hp0).trans_eq hpow
  rcases hpos (i + 1) ((h0 i).trans_lt h) with h3 | h3
  · have key := div_six_le_bernoulliProb_infDist (u := v) (v := u) (by rwa [dist_comm]) hp0 hp2
      (by norm_num) le_rfl (hS h2) (hT h3)
    simp only [abs_sub_comm (infDist v _)] at key
    linarith
  · have key := div_six_le_bernoulliProb_infDist (u := u) (v := v) hrr hp0 hp2
      (by norm_num) le_rfl (hS h1) (hT h3)
    linarith

end Balls

/-! ### Several samples -/

/-- **A choice of `m` samples.** Let `P i`, `i ∈ I`, be events for a random subset of `V` with
probabilities at least `c`, and let `0 ≤ θ ≤ 1`. Then there are `m` subsets of `V` such that the sum
of `θ^(N_i)` over `i ∈ I` is at most `|I| (1 - (1 - θ) c)^m`, where `N_i` is the number of the
subsets with the property `P i`. This is the estimate of the expectation for independent samples;
the subsets are chosen one after the other. -/
theorem exists_sum_pow_card_le {α ι : Type*} {V : Finset α} {p c θ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (I : Finset ι) (P : ι → Finset α → Prop)
    [∀ i, DecidablePred (P i)] (hP : ∀ i ∈ I, c ≤ bernoulliProb p V (P i)) (m : ℕ) :
    ∃ A : Fin m → Finset α, ∑ i ∈ I, θ ^ #{k | P i (A k)} ≤ #I * (1 - (1 - θ) * c) ^ m := by
  classical
  induction m with
  | zero => exact ⟨fun _ => ∅, by simp⟩
  | succ m ih =>
    obtain ⟨A, hA⟩ := ih
    rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · exact ⟨fun _ => ∅, by simp⟩
    have hc1 : c ≤ 1 := (hP i₀ hi₀).trans <| by
      have := bernoulliProb_nonneg hp hp1 V fun S => ¬P i₀ S
      rw [bernoulliProb_not] at this
      linarith
    have hfac : 0 ≤ 1 - (1 - θ) * c := by nlinarith
    let w : ι → ℝ := fun i => θ ^ #{k | P i (A k)}
    have hw : ∀ i, 0 ≤ w i := fun i => pow_nonneg hθ _
    obtain ⟨S, -, hS⟩ := exists_le_bernoulliMean hp hp1 V
      fun S => ∑ i ∈ I, w i * (1 - (1 - θ) * if P i S then 1 else 0)
    have h1 : bernoulliMean p V (fun S => ∑ i ∈ I, w i * (1 - (1 - θ) * if P i S then 1 else 0)) =
        ∑ i ∈ I, w i * (1 - (1 - θ) * bernoulliProb p V (P i)) := by
      rw [bernoulliMean_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [bernoulliMean_const_mul]
      congr 1
      have h2 := bernoulliMean_add p V (fun _ => 1) fun S => -(1 - θ) * if P i S then 1 else 0
      rw [bernoulliMean_const, bernoulliMean_const_mul] at h2
      simp only [neg_mul, ← sub_eq_add_neg] at h2
      rw [h2, bernoulliProb]
      congr!
    refine ⟨Fin.cons S A, ?_⟩
    have h3 : ∀ i, θ ^ #{k | P i ((Fin.cons S A : Fin (m + 1) → Finset α) k)} =
        w i * (1 - (1 - θ) * if P i S then 1 else 0) := fun i => by
      rw [Fin.card_filter_univ_succ]
      by_cases h : P i S
      · simp [h, w, pow_succ]
      · simp [h, w]
    calc _ = ∑ i ∈ I, w i * (1 - (1 - θ) * if P i S then 1 else 0) := sum_congr rfl fun i _ => h3 i
      _ ≤ ∑ i ∈ I, w i * (1 - (1 - θ) * bernoulliProb p V (P i)) := hS.trans_eq h1
      _ ≤ ∑ i ∈ I, w i * (1 - (1 - θ) * c) := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by nlinarith [hP i hi]) (hw i)
      _ = (∑ i ∈ I, w i) * (1 - (1 - θ) * c) := (sum_mul _ _ _).symm
      _ ≤ #I * (1 - (1 - θ) * c) ^ m * (1 - (1 - θ) * c) := mul_le_mul_of_nonneg_right hA hfac
      _ = _ := by ring

end TopComb.MetricEmbeddings
