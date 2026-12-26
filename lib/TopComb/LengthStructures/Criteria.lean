module

public import TopComb.LengthStructures.FiniteDistance
public import TopComb.LengthSpaces.Midpoints
import TopComb.LengthSpaces.HopfRinow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Midpoints and chains in extended metric spaces

In a length space with possibly infinite distances, two points at finite distance have approximate
midpoints and are joined by chains of points with short jumps whose total length is close to the
distance; in a strictly intrinsic space there are midpoints, and chains whose total length is the
distance. For complete spaces the converse statements hold. A complete locally compact length space
is strictly intrinsic, and its closed balls of finite radius are compact.

The statements for metric spaces are in `TopComb.LengthSpaces.Midpoints` and
`TopComb.LengthSpaces.HopfRinow`; here they are applied to the components of finiteness.

## Main results

* `exists_edist_eq_and_edist_eq`, `exists_edist_eq_half`: points between two points of a strictly
  intrinsic space.
* `exists_edist_lt_and_edist_lt`, `exists_edist_approx_half`: the same for length spaces.
* `exists_chain_sum_eq`, `exists_chain_sum_lt`: chains with short jumps.
* `infEDist_eball`, `infEDist_closedEBall`: the distance from a ball.
* `isStrictlyIntrinsic_iff_exists_midpoint`, `isLengthSpace_iff_exists_edist_approx_half`,
  `isLengthSpace_iff_exists_edist_chain`: criteria for complete spaces.
* `isStrictlyIntrinsic_of_completeSpace`, `isCompact_closedEBall_of_completeSpace`: complete locally
  compact length spaces.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 2.4 and 2.5.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

variable {X : Type*} [EMetricSpace X] {x y : X}

/-! ### Points between two points -/

/-- In a strictly intrinsic space the closed balls of radii `r` and `s` about points at finite
distance `r + s` meet (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 2.4.9). -/
theorem exists_edist_eq_and_edist_eq [IsStrictlyIntrinsic X] {r s : ℝ≥0∞} (h : edist x y = r + s)
    (hfin : edist x y ≠ ∞) : ∃ z, edist x z = r ∧ edist z y = s := by
  obtain ⟨hr, hs⟩ := ENNReal.add_ne_top.1 (h ▸ hfin)
  obtain ⟨γ, h0, h1, hγ⟩ := IsStrictlyIntrinsic.exists_unit_speed hfin
  have hL : (edist x y).toReal = r.toReal + s.toReal := by rw [h, ENNReal.toReal_add hr hs]
  have hr0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have hs0 : 0 ≤ s.toReal := ENNReal.toReal_nonneg
  have hm : r.toReal ∈ Icc 0 (edist x y).toReal := ⟨hr0, by linarith⟩
  refine ⟨γ r.toReal, ?_, ?_⟩
  · rw [← h0, hγ 0 ⟨le_rfl, ENNReal.toReal_nonneg⟩ _ hm, zero_sub, abs_neg, abs_of_nonneg hr0,
      ENNReal.ofReal_toReal hr]
  · rw [← h1, hγ _ hm _ ⟨ENNReal.toReal_nonneg, le_rfl⟩, hL, sub_add_cancel_left, abs_neg,
      abs_of_nonneg hs0, ENNReal.ofReal_toReal hs]

/-- **Midpoints.** Two points at finite distance of a strictly intrinsic space have a midpoint
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma 2.4.8). -/
theorem exists_edist_eq_half [IsStrictlyIntrinsic X] (hfin : edist x y ≠ ∞) :
    ∃ z, edist x z = edist x y / 2 ∧ edist z y = edist x y / 2 :=
  exists_edist_eq_and_edist_eq (ENNReal.add_halves _).symm hfin

/-- In a length space the open balls of radii `r > 0` and `s > 0` about `x` and `y` meet if
`d(x, y) < r + s` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 2.4.11). -/
theorem exists_edist_lt_and_edist_lt [IsLengthSpace X] {r s : ℝ≥0∞} (hr : 0 < r) (hs : 0 < s)
    (h : edist x y < r + s) : ∃ z, edist x z < r ∧ edist z y < s := by
  have hfin : edist x y ≠ ∞ := (h.trans_le le_top).ne
  rcases eq_or_ne r ∞ with rfl | hr'
  · exact ⟨y, hfin.lt_top, by simpa using hs⟩
  rcases eq_or_ne s ∞ with rfl | hs'
  · exact ⟨x, by simpa using hr, hfin.lt_top⟩
  have hd : dist (⟨x, self_mem_finiteComponent x⟩ : finiteComponent x)
      ⟨y, mem_finiteComponent.2 hfin⟩ < r.toReal + s.toReal := by
    rw [dist_finiteComponent, ← ENNReal.toReal_add hr' hs']
    exact (ENNReal.toReal_lt_toReal hfin (ENNReal.add_ne_top.2 ⟨hr', hs'⟩)).2 h
  obtain ⟨z, hz1, hz2⟩ := LengthSpaces.exists_dist_lt_dist_lt (ENNReal.toReal_pos hr.ne' hr')
    (ENNReal.toReal_pos hs.ne' hs') hd
  rw [dist_finiteComponent] at hz1 hz2
  exact ⟨z, (ENNReal.toReal_lt_toReal (mem_finiteComponent.1 z.2) hr').1 hz1,
    (ENNReal.toReal_lt_toReal
      (edist_ne_top_of_mem_finiteComponent z.2 (mem_finiteComponent.2 hfin)) hs').1 hz2⟩

/-- **Approximate midpoints.** For two points `x`, `y` at finite distance of a length space and
`ε > 0` there is a point `z` such that `2 d(x, z)` and `2 d(z, y)` differ from `d(x, y)` by at most
`ε` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma 2.4.10). -/
theorem exists_edist_approx_half [IsLengthSpace X] (hfin : edist x y ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ z, (2 * edist x z ≤ edist x y + ε ∧ edist x y ≤ 2 * edist x z + ε) ∧
      2 * edist z y ≤ edist x y + ε ∧ edist x y ≤ 2 * edist z y + ε := by
  have h2 : 0 < (edist x y + ε) / 2 :=
    ENNReal.div_pos (hε.trans_le le_add_self).ne' ENNReal.ofNat_ne_top
  obtain ⟨z, h1, h2⟩ := exists_edist_lt_and_edist_lt (x := x) (y := y) h2 h2
    (by rw [ENNReal.add_halves]; exact ENNReal.lt_add_right hfin hε.ne')
  have e (a : ℝ≥0∞) : 2 * (a / 2) = a := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have h1' : 2 * edist x z ≤ edist x y + ε := (mul_le_mul_right h1.le 2).trans_eq (e _)
  have h2' : 2 * edist z y ≤ edist x y + ε := (mul_le_mul_right h2.le 2).trans_eq (e _)
  have h3 : edist x y + edist x y ≤ 2 * edist x z + 2 * edist z y := by
    rw [← two_mul, ← mul_add]
    exact mul_le_mul_right (edist_triangle x z y) 2
  refine ⟨z, ⟨h1', ?_⟩, h2', ?_⟩
  · refine (ENNReal.add_le_add_iff_right hfin).1 (h3.trans ?_)
    rw [add_assoc, add_comm ε]
    exact add_le_add le_rfl h2'
  · refine (ENNReal.add_le_add_iff_right hfin).1 (h3.trans ?_)
    rw [add_comm (2 * edist x z), add_assoc, add_comm ε]
    exact add_le_add le_rfl h1'

/-! ### Chains -/

/-- **Chains in strictly intrinsic spaces.** Two points at finite distance are joined by a finite
chain of points whose jumps are at most `ε` and add up to the distance (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 2.4.12). -/
theorem exists_chain_sum_eq [IsStrictlyIntrinsic X] (hfin : edist x y ≠ ∞) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (z : ℕ → X), z 0 = x ∧ z n = y ∧ (∀ i < n, edist (z i) (z (i + 1)) ≤ ε) ∧
      ∑ i ∈ Finset.range n, edist (z i) (z (i + 1)) = edist x y := by
  obtain ⟨γ, hγ, hd⟩ := IsStrictlyIntrinsic.exists_constant_speed hfin
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hstep (i : ℕ) (hi : i < n) :
      edist (γ (i / n)) (γ ((i + 1 : ℕ) / n)) = edist x y / n := by
    have h1 : ((i : ℝ) + 1) / n ≤ 1 := (div_le_one hn0').2 (by exact_mod_cast hi)
    have h2 : (i : ℝ) / n ≤ ((i : ℝ) + 1) / n := by gcongr; linarith
    push_cast
    rw [hd _ ⟨by positivity, h2.trans h1⟩ _ ⟨by positivity, h1⟩, ← sub_div,
      sub_add_cancel_left, abs_div, abs_neg, abs_one, abs_of_pos hn0', one_div,
      ENNReal.ofReal_inv_of_pos hn0', ENNReal.ofReal_natCast, mul_comm, ENNReal.div_eq_inv_mul,
      mul_comm]
  have hn0'' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn0.ne'
  refine ⟨n, fun i => γ (i / n), by simpa using hγ.source, ?_, fun i hi => ?_, ?_⟩
  · simpa [div_self hn0'.ne'] using hγ.target
  · rw [hstep i hi]
    exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hn.le)
  · rw [Finset.sum_congr rfl fun i hi => hstep i (Finset.mem_range.1 hi), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ENNReal.mul_div_cancel hn0'' (ENNReal.natCast_ne_top n)]

/-- **Chains in length spaces.** Two points at finite distance are joined by a finite chain of
points whose jumps are at most `ε` and add up to less than `d(x, y) + ε` (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 2.4.12). -/
theorem exists_chain_sum_lt [IsLengthSpace X] (hfin : edist x y ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (n : ℕ) (z : ℕ → X), z 0 = x ∧ z n = y ∧ (∀ i < n, edist (z i) (z (i + 1)) ≤ ε) ∧
      ∑ i ∈ Finset.range n, edist (z i) (z (i + 1)) < edist x y + ε := by
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.lt_add_right hfin hε.ne')
  obtain ⟨γ, hγ, hL⟩ := exists_lipschitzOnWith hr
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' (ENNReal.coe_ne_top (r := r))
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn0'' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn0.ne'
  have hstep (i : ℕ) (hi : i < n) :
      edist (γ (i / n)) (γ ((i + 1 : ℕ) / n)) ≤ r / n := by
    have h1 : ((i : ℝ) + 1) / n ≤ 1 := (div_le_one hn0').2 (by exact_mod_cast hi)
    have h2 : (i : ℝ) / n ≤ ((i : ℝ) + 1) / n := by gcongr; linarith
    push_cast
    refine (hL ⟨by positivity, h2.trans h1⟩ ⟨by positivity, h1⟩).trans_eq ?_
    rw [edist_dist, Real.dist_eq, ← sub_div, sub_add_cancel_left, abs_div, abs_neg, abs_one,
      abs_of_pos hn0', one_div, ENNReal.ofReal_inv_of_pos hn0', ENNReal.ofReal_natCast,
      ENNReal.div_eq_inv_mul, mul_comm]
  refine ⟨n, fun i => γ (i / n), by simpa using hγ.source, ?_, fun i hi => ?_, ?_⟩
  · simpa [div_self hn0'.ne'] using hγ.target
  · exact (hstep i hi).trans (ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hn.le))
  · refine (Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.1 hi)).trans_lt ?_
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.mul_div_cancel hn0'' (ENNReal.natCast_ne_top n)]

/-! ### The distance from a ball -/

/-- **The distance from a ball.** If `0 < r < d(x, y)` in a length space, then the distance of `y`
from the open ball of radius `r` about `x` is `d(x, y) - r` (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 2.4.13). -/
theorem infEDist_eball [IsLengthSpace X] {r : ℝ≥0∞} (hr : 0 < r) (h : r < edist x y) :
    Metric.infEDist y (Metric.eball x r) = edist x y - r := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (Metric.le_infEDist.2 fun z hz => ?_)
  · have hr' : r ≠ ∞ := (h.trans_le le_top).ne
    have hc' : edist x y < r + c := by
      rw [add_comm]
      exact (ENNReal.sub_lt_iff_lt_right hr' h.le).1 hc
    obtain ⟨z, h1, h2⟩ := exists_edist_lt_and_edist_lt hr (zero_le.trans_lt hc) hc'
    refine (Metric.infEDist_le_edist_of_mem ?_).trans_lt (by rwa [edist_comm] at h2)
    rwa [Metric.mem_eball, edist_comm]
  · rw [Metric.mem_eball, edist_comm] at hz
    refine tsub_le_iff_left.2 ((edist_triangle x z y).trans ?_)
    rw [edist_comm z y]
    exact add_le_add hz.le le_rfl

/-- The closed ball of radius `r` about `x` has the same distance from `y` as the open ball, if
`0 < r < d(x, y)` in a length space. -/
theorem infEDist_closedEBall [IsLengthSpace X] {r : ℝ≥0∞} (hr : 0 < r) (h : r < edist x y) :
    Metric.infEDist y (Metric.closedEBall x r) = edist x y - r := by
  refine le_antisymm ?_ (Metric.le_infEDist.2 fun z hz => ?_)
  · rw [← infEDist_eball hr h]
    exact Metric.infEDist_anti Metric.eball_subset_closedEBall
  · rw [Metric.mem_closedEBall, edist_comm] at hz
    refine tsub_le_iff_left.2 ((edist_triangle x z y).trans ?_)
    rw [edist_comm z y]
    exact add_le_add hz le_rfl

/-! ### Complete spaces -/

/-- **A complete space with midpoints is strictly intrinsic** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Theorem 2.4.16). The midpoints are required for points at
finite distance. -/
theorem isStrictlyIntrinsic_of_exists_midpoint [CompleteSpace X]
    (h : ∀ x y : X, edist x y ≠ ∞ →
      ∃ m, edist x m ≤ edist x y / 2 ∧ edist m y ≤ edist x y / 2) :
    IsStrictlyIntrinsic X := by
  refine isStrictlyIntrinsic_iff_finiteComponent.2 fun x =>
    LengthSpaces.isGeodesicSpace_of_exists_midpoint fun p q => ?_
  have hpq : edist (p : X) q ≠ ∞ := edist_ne_top_of_mem_finiteComponent p.2 q.2
  have hpq2 : edist (p : X) q / 2 ≠ ∞ := ENNReal.div_ne_top hpq two_ne_zero
  obtain ⟨m, h1, h2⟩ := h p q hpq
  have hm : m ∈ finiteComponent x := by
    rw [finiteComponent_eq (mem_finiteComponent.1 p.2)]
    exact mem_finiteComponent.2 (ne_top_of_le_ne_top hpq2 h1)
  refine ⟨⟨m, hm⟩, ?_, ?_⟩
  · simpa [dist_finiteComponent] using ENNReal.toReal_mono hpq2 h1
  · simpa [dist_finiteComponent] using ENNReal.toReal_mono hpq2 h2

/-- A complete extended metric space is strictly intrinsic if and only if any two points at finite
distance have a midpoint. -/
theorem isStrictlyIntrinsic_iff_exists_midpoint [CompleteSpace X] :
    IsStrictlyIntrinsic X ↔ ∀ x y : X, edist x y ≠ ∞ →
      ∃ m, edist x m = edist x y / 2 ∧ edist m y = edist x y / 2 :=
  ⟨fun _ _ _ h => exists_edist_eq_half h, fun h => isStrictlyIntrinsic_of_exists_midpoint
    fun x y hxy => (h x y hxy).imp fun _ hm => ⟨hm.1.le, hm.2.le⟩⟩

/-- **A complete space with approximate midpoints is a length space** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 2.4.16). The approximate midpoints are
required for points at finite distance. -/
theorem isLengthSpace_of_exists_edist_approx_half [CompleteSpace X]
    (h : ∀ x y : X, edist x y ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ m, 2 * edist x m ≤ edist x y + ε ∧ 2 * edist m y ≤ edist x y + ε) :
    IsLengthSpace X := by
  refine isLengthSpace_iff_finiteComponent.2 fun x =>
    LengthSpaces.isLengthSpace_of_exists_approx_midpoint fun p q ε hε => ?_
  have hpq : edist (p : X) q ≠ ∞ := edist_ne_top_of_mem_finiteComponent p.2 q.2
  have hfin : edist (p : X) q + ENNReal.ofReal (2 * ε) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hpq, ENNReal.ofReal_ne_top⟩
  obtain ⟨m, h1, h2⟩ := h p q hpq (ENNReal.ofReal (2 * ε)) (ENNReal.ofReal_pos.2 (by positivity))
  have hm : m ∈ finiteComponent x := by
    rw [finiteComponent_eq (mem_finiteComponent.1 p.2)]
    refine mem_finiteComponent.2 (ne_top_of_le_ne_top hfin (le_trans ?_ h1))
    exact le_mul_of_one_le_left zero_le one_le_two
  have key {a : ℝ≥0∞} (ha : 2 * a ≤ edist (p : X) q + ENNReal.ofReal (2 * ε)) :
      a.toReal ≤ (edist (p : X) q).toReal / 2 + ε := by
    have h3 := ENNReal.toReal_mono hfin ha
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hpq ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h3
    linarith
  refine ⟨⟨m, hm⟩, ?_, ?_⟩
  · rw [dist_finiteComponent, dist_finiteComponent]
    exact key h1
  · rw [dist_finiteComponent, dist_finiteComponent]
    exact key h2

/-- A complete extended metric space is a length space if and only if any two points at finite
distance have approximate midpoints. -/
theorem isLengthSpace_iff_exists_edist_approx_half [CompleteSpace X] :
    IsLengthSpace X ↔ ∀ x y : X, edist x y ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ m, 2 * edist x m ≤ edist x y + ε ∧ 2 * edist m y ≤ edist x y + ε :=
  ⟨fun _ _ _ h _ hε => (exists_edist_approx_half h hε).imp fun _ hm => ⟨hm.1.1, hm.2.1⟩,
    isLengthSpace_of_exists_edist_approx_half⟩

/-- **Chains and length spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Corollary 2.4.17). A complete extended metric space is a length space if and only if for any
two points `x`, `y` at finite distance and every `ε > 0` there is a finite chain from `x` to `y`
whose jumps are at most `ε` and add up to less than `d(x, y) + ε`. -/
theorem isLengthSpace_iff_exists_edist_chain [CompleteSpace X] :
    IsLengthSpace X ↔ ∀ x y : X, edist x y ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (n : ℕ) (z : ℕ → X), z 0 = x ∧ z n = y ∧ (∀ i < n, edist (z i) (z (i + 1)) ≤ ε) ∧
        ∑ i ∈ Finset.range n, edist (z i) (z (i + 1)) < edist x y + ε := by
  refine ⟨fun _ _ _ h _ hε => exists_chain_sum_lt h hε, fun h => ?_⟩
  refine isLengthSpace_iff_finiteComponent.2 fun x =>
    LengthSpaces.isLengthSpace_iff_exists_chain.2 fun p q ε hε => ?_
  have hpq : edist (p : X) q ≠ ∞ := edist_ne_top_of_mem_finiteComponent p.2 q.2
  obtain ⟨n, z, h0, hn, hz, hsum⟩ := h p q hpq (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  -- The points of the chain are at finite distance from `x`.
  have hmem (i : ℕ) (hi : i ≤ n) : z i ∈ finiteComponent x := by
    induction i with
    | zero => exact h0 ▸ p.2
    | succ i ih =>
      rw [finiteComponent_eq (mem_finiteComponent.1 (ih (by omega)))]
      exact mem_finiteComponent.2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hz i hi))
  let w (i : ℕ) : finiteComponent x := ⟨z (min i n), hmem _ (min_le_right _ _)⟩
  have hw (i : ℕ) (hi : i ≤ n) : (w i : X) = z i := by simp only [w, min_eq_left hi]
  have hne (i : ℕ) (hi : i < n) : edist (z i) (z (i + 1)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hz i hi)
  have hdist (i : ℕ) (hi : i < n) : dist (w i) (w (i + 1)) = (edist (z i) (z (i + 1))).toReal := by
    rw [dist_finiteComponent, hw i hi.le, hw (i + 1) hi]
  refine ⟨n, w, Subtype.ext ((hw 0 (Nat.zero_le n)).trans h0), Subtype.ext ((hw n le_rfl).trans hn),
    fun i hi => ?_, ?_⟩
  · rw [hdist i hi]
    exact ENNReal.toReal_le_of_le_ofReal hε.le (hz i hi)
  · rw [Finset.sum_congr rfl fun i hi => hdist i (Finset.mem_range.1 hi),
      ← ENNReal.toReal_sum fun i hi => hne i (Finset.mem_range.1 hi), dist_finiteComponent,
      ← ENNReal.toReal_ofReal hε.le, ← ENNReal.toReal_add hpq ENNReal.ofReal_ne_top]
    exact (ENNReal.toReal_lt_toReal (hsum.trans_le le_top).ne
      (ENNReal.add_ne_top.2 ⟨hpq, ENNReal.ofReal_ne_top⟩)).2 hsum

/-! ### Complete locally compact spaces -/

section LocallyCompact

variable [LocallyCompactSpace X] [CompleteSpace X] [IsLengthSpace X]

instance instLocallyCompactSpaceFiniteComponent {X : Type*} [EMetricSpace X]
    [LocallyCompactSpace X] (x : X) : LocallyCompactSpace (finiteComponent x) :=
  (isClopen_finiteComponent x).isOpen.locallyCompactSpace

/-- **Shortest paths in complete locally compact length spaces** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Theorem 2.5.23): two points at finite distance are joined by a
curve whose length is their distance. -/
theorem isStrictlyIntrinsic_of_completeSpace : IsStrictlyIntrinsic X :=
  isStrictlyIntrinsic_iff_finiteComponent.2 fun _ => LengthSpaces.isGeodesicSpace_of_completeSpace

/-- **Compact balls** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Proposition 2.5.22). In a complete locally compact length space the closed balls of finite radius
are compact. -/
theorem isCompact_closedEBall_of_completeSpace (x : X) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    IsCompact (Metric.closedEBall x r) := by
  have := LengthSpaces.properSpace_of_completeSpace (X := finiteComponent x)
  let p : finiteComponent x := ⟨x, self_mem_finiteComponent x⟩
  have h := (isCompact_closedBall p r.toReal).image continuous_subtype_val
  convert h using 1
  ext y
  rw [Metric.mem_closedEBall, edist_comm]
  constructor
  · intro hy
    have hy' := ne_top_of_le_ne_top hr hy
    refine ⟨⟨y, mem_finiteComponent.2 hy'⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_comm, dist_finiteComponent]
    exact ENNReal.toReal_mono hr hy
  · rintro ⟨q, hq, rfl⟩
    rw [Metric.mem_closedBall, dist_comm, dist_finiteComponent] at hq
    exact (ENNReal.toReal_le_toReal (mem_finiteComponent.1 q.2) hr).1 hq

end LocallyCompact

end TopComb.LengthStructures
