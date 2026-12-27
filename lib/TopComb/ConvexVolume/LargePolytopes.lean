module

public import TopComb.ConvexVolume.LargeInradius
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Separation.Connected

/-!
# Polytopes with `N` vertices of large volume

For `n ≥ 2` and `2 n ≤ N ≤ 4 ^ n` there are `N` points on the unit sphere of an `n`-dimensional real
inner product space whose convex hull contains the ball of radius `√(ln(N / n) / n) / 5`. Hence the
upper bound for the volume of a polytope with `N` vertices in the unit ball from
`TopComb.ConvexVolume.HullVolumes` is sharp in this range, up to the constant.

For `N < 6 n` the crosspolytope is used. Otherwise the space is divided into blocks of dimension at
most `k`, where `3 ^ k` is about `N / (2 n)`, and in each block a `1`-dense set of at most `3 ^ k`
points of its sphere is chosen.

## Main results

* `TopComb.exists_finset_closedBall_subset_convexHull`: the polytopes with a large ball.
* `TopComb.exists_finset_rpow_log_div_le_volume_convexHull`: their volume.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.3.
-/

public section

open MeasureTheory Metric Module Set Real

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit sphere of a space of dimension at least two is infinite. -/
theorem infinite_sphere_of_two_le_finrank (hn : 2 ≤ finrank ℝ E) :
    (sphere (0 : E) 1).Infinite := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.2 zero_le_one
  have hr : 1 < Module.rank ℝ E := by
    exact_mod_cast lt_rank_of_lt_finrank (show 1 < finrank ℝ E by omega)
  refine IsPreconnected.infinite_of_nontrivial (isPreconnected_sphere hr 0 1)
    ⟨x, hx, -x, by simpa using hx, fun h ↦ ?_⟩
  have h1 : x = 0 := by
    have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  simp [h1] at hx

/-- A finite set of at most `N` unit vectors is contained in a set of exactly `N` unit vectors, if
the dimension is at least two. -/
theorem exists_finset_superset_sphere (hn : 2 ≤ finrank ℝ E) {V : Finset E}
    (hV : (V : Set E) ⊆ sphere 0 1) {N : ℕ} (h : V.card ≤ N) :
    ∃ W : Finset E, V ⊆ W ∧ (W : Set E) ⊆ sphere 0 1 ∧ W.card = N := by
  obtain ⟨W, hf, hVW, hW, hN⟩ := (infinite_sphere_of_two_le_finrank hn).exists_superset_ncard_eq hV
    V.finite_toSet (k := N) (by rwa [Set.ncard_coe_finset])
  refine ⟨hf.toFinset, ?_, by simpa using hW, by rw [← hN, ncard_eq_toFinset_card W hf]⟩
  intro x hx
  exact hf.mem_toFinset.2 (hVW hx)

/-- For `1 ≤ k ≤ n` the numbers `0, …, n - 1` can be divided into `q ≤ 2 n / k` classes of size at
most `k`. -/
private theorem exists_classes {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (q : ℕ) (c : Fin n → Fin q), 0 < q ∧ q * k ≤ 2 * n ∧
      ∀ j, (Finset.univ.filter fun i ↦ c i = j).card ≤ k := by
  refine ⟨(n - 1) / k + 1, fun i ↦ ⟨i / k, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩,
    Nat.succ_pos _, ?_, fun j ↦ ?_⟩
  · have := Nat.div_mul_le_self (n - 1) k
    rw [add_mul]
    omega
  · calc (Finset.univ.filter fun i : Fin n ↦ (⟨i / k, _⟩ : Fin ((n - 1) / k + 1)) = j).card
        ≤ (Finset.range k).card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ (i : ℕ) % k)
            (fun i _ ↦ Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hk))) ?_
          intro i hi i' hi' h
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, Fin.ext_iff]
            at hi hi' h
          ext
          rw [← Nat.div_add_mod i k, ← Nat.div_add_mod i' k, hi, hi', h]
      _ = k := Finset.card_range k

/-- The logarithm of `18`. -/
private theorem log_eighteen_le : log 18 ≤ 25 / 8 := by
  have h2 := log_two_lt_d9
  have h : log ((18 : ℝ) ^ 5) ≤ log (2 ^ 21) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h
  push_cast at h
  linarith

/-- **Polytopes with a large ball.** Let `n ≥ 2` be the dimension of the space and
`2 n ≤ N ≤ 4 ^ n`. There is a set of `N` unit vectors whose convex hull contains the ball of radius
`√(ln(N / n) / n) / 5` around the origin. See Section 13.3 of J. Matoušek, *Lectures on Discrete
Geometry*. -/
theorem exists_finset_closedBall_subset_convexHull [FiniteDimensional ℝ E]
    (hn : 2 ≤ finrank ℝ E) {N : ℕ} (hN : 2 * finrank ℝ E ≤ N) (hN' : N ≤ 4 ^ finrank ℝ E) :
    ∃ V : Finset E, (V : Set E) ⊆ sphere 0 1 ∧ V.card = N ∧
      closedBall 0 (√(log (N / finrank ℝ E) / finrank ℝ E) / 5) ⊆ convexHull ℝ (V : Set E) := by
  classical
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let b := stdOrthonormalBasis ℝ E
  set n := finrank ℝ E with hndef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- it is enough to have at most `N` points and a larger ball
  suffices h : ∃ (V : Finset E) (r : ℝ), (V : Set E) ⊆ sphere 0 1 ∧ V.card ≤ N ∧
      closedBall 0 r ⊆ convexHull ℝ (V : Set E) ∧ 0 ≤ r ∧ log (N / n) ≤ 25 * (n * r ^ 2) by
    obtain ⟨V, r, hV, hcard, hr, hr0, hlog⟩ := h
    obtain ⟨W, hVW, hW, hWN⟩ := exists_finset_superset_sphere hn hV hcard
    refine ⟨W, hW, hWN, (closedBall_subset_closedBall ?_).trans
      (hr.trans (convexHull_mono (Finset.coe_subset.2 hVW)))⟩
    rw [div_le_iff₀ (by norm_num), sqrt_le_left (by positivity), div_le_iff₀ hn0]
    linarith
  rcases lt_or_ge N (6 * n) with h6 | h6
  · -- the crosspolytope
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨Finset.univ.image b ∪ Finset.univ.image fun i ↦ -b i, 1 / √n, ?_, ?_, ?_, by positivity,
      ?_⟩
    · simp [range_subset_iff]
    · refine (Finset.card_union_le _ _).trans ?_
      have h1 := Finset.card_image_le (s := Finset.univ) (f := b)
      have h2 := Finset.card_image_le (s := Finset.univ) (f := fun i ↦ -b i)
      rw [Finset.card_univ, Fintype.card_fin] at h1 h2
      omega
    · simpa using closedBall_subset_convexHull_orthonormalBasis b
    · have h1 : (N : ℝ) / n ≤ 18 := by
        rw [div_le_iff₀ hn0]
        exact_mod_cast (by omega : N ≤ 18 * n)
      have h2 : log ((N : ℝ) / n) ≤ log 18 := log_le_log (by positivity) h1
      have h3 := log_eighteen_le
      have h4 : (n : ℝ) * (1 / √n) ^ 2 = 1 := by
        rw [div_pow, sq_sqrt hn0.le]
        field_simp
      rw [h4]
      linarith
  · set k := Nat.log 3 (N / (2 * n)) with hk
    have h3 : 3 ≤ N / (2 * n) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have hk1 : 1 ≤ k := Nat.log_pos (by norm_num) h3
    have hkN : 3 ^ k * (2 * n) ≤ N :=
      (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 3 (by omega))
    have hkN' : N < 3 ^ (k + 1) * (2 * n) :=
      (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
    rcases le_or_gt n k with hnk | hnk
    · -- one block
      obtain ⟨V, hV, hcard, hr⟩ := exists_finset_blocks b (fun _ ↦ (0 : Fin 1)) (k := n)
        (fun j ↦ (Finset.card_filter_le _ _).trans (by simp))
      refine ⟨V, 1 / 2, hV, hcard.trans ?_, by simpa using hr, by norm_num, ?_⟩
      · rw [Fintype.card_fin, one_mul]
        refine (Nat.pow_le_pow_right (by norm_num) hnk).trans (le_trans ?_ hkN)
        exact Nat.le_mul_of_pos_right _ (by omega)
      · have h1 : (N : ℝ) / n ≤ 18 ^ n := by
          rw [div_le_iff₀ hn0]
          calc (N : ℝ) ≤ 4 ^ n := by exact_mod_cast hN'
            _ ≤ 18 ^ n * 1 := by rw [mul_one]; gcongr; norm_num
            _ ≤ 18 ^ n * n := by gcongr; exact_mod_cast (by omega : 1 ≤ n)
        have h2 : log ((N : ℝ) / n) ≤ log (18 ^ n) := log_le_log (by positivity) h1
        have h3 := log_eighteen_le
        rw [log_pow] at h2
        nlinarith
    · -- blocks of dimension at most `k`
      obtain ⟨q, c, hq, hqk, hc⟩ := exists_classes hk1 hnk.le
      obtain ⟨V, hV, hcard, hr⟩ := exists_finset_blocks b c hc
      rw [Fintype.card_fin] at hcard hr
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      refine ⟨V, _, hV, hcard.trans (le_trans ?_ hkN), hr, by positivity, ?_⟩
      · rw [mul_comm]
        gcongr
        exact (Nat.le_mul_of_pos_right _ hk1).trans hqk
      · have h1 : (N : ℝ) / n ≤ 18 ^ k := by
          rw [div_le_iff₀ hn0]
          have h : N ≤ 18 ^ k * n := by
            calc N ≤ 3 ^ (k + 1) * (2 * n) := hkN'.le
              _ = 3 ^ k * 6 ^ 1 * n := by ring
              _ ≤ 3 ^ k * 6 ^ k * n := by gcongr
              _ = 18 ^ k * n := by rw [← mul_pow]; norm_num
          exact_mod_cast h
        have h2 : log ((N : ℝ) / n) ≤ log (18 ^ k) := log_le_log (by positivity) h1
        have h3 := log_eighteen_le
        rw [log_pow] at h2
        have h4 : (k : ℝ) / 8 ≤ n * (1 / (2 * √q)) ^ 2 := by
          rw [div_pow, mul_pow, sq_sqrt hq0.le, one_pow, mul_one_div, div_le_div_iff₀ (by norm_num)
            (by positivity)]
          have : (q : ℝ) * k ≤ 2 * n := by exact_mod_cast hqk
          linarith
        nlinarith

/-- **Polytopes of large volume.** Let `n ≥ 2` be the dimension of the space and
`2 n ≤ N ≤ 4 ^ n`. There is a set of `N` unit vectors whose convex hull has volume at least
`(ln(N / n + 1) / (50 n))^(n / 2)` times the volume of the unit ball. -/
theorem exists_finset_rpow_log_div_le_volume_convexHull [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hn : 2 ≤ finrank ℝ E) {N : ℕ} (hN : 2 * finrank ℝ E ≤ N)
    (hN' : N ≤ 4 ^ finrank ℝ E) :
    ∃ V : Finset E, (V : Set E) ⊆ sphere 0 1 ∧ V.card = N ∧
      (log (N / finrank ℝ E + 1) / (50 * finrank ℝ E)) ^ ((finrank ℝ E : ℝ) / 2) *
        volume.real (closedBall (0 : E) 1) ≤ volume.real (convexHull ℝ (V : Set E)) := by
  obtain ⟨V, hV, hcard, hr⟩ := exists_finset_closedBall_subset_convexHull hn hN hN'
  refine ⟨V, hV, hcard, ?_⟩
  set n := finrank ℝ E with hndef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : (2 : ℝ) ≤ N / n := by
    rw [le_div_iff₀ hn0]
    exact_mod_cast hN
  set x : ℝ := N / n
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have h1 : log (x + 1) ≤ 2 * log x := by
    have : log (x + 1) ≤ log (x ^ 2) := log_le_log (by linarith) (by nlinarith)
    rwa [log_pow] at this
  refine le_trans ?_ (measureReal_mono hr
    (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne)
  rw [Measure.addHaar_real_closedBall' volume _
    (show 0 ≤ √(log x / finrank ℝ E) / 5 by positivity), ← hndef]
  gcongr
  have h2 : 0 ≤ √(log x / n) / 5 := by positivity
  have h3 : log x / n / 5 ^ 2 = (√(log x / n) / 5) ^ 2 := by
    rw [div_pow, sq_sqrt (by positivity)]
  have h4 : log (x + 1) / (50 * n) ≤ log x / n / 5 ^ 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h5 : 0 ≤ log (x + 1) := log_nonneg (by linarith)
  calc (log (x + 1) / (50 * n)) ^ ((n : ℝ) / 2) ≤ (log x / n / 5 ^ 2) ^ ((n : ℝ) / 2) := by
        gcongr
    _ = (√(log x / n) / 5) ^ n := by
        rw [h3, ← rpow_natCast, ← rpow_mul h2, ← rpow_natCast]
        congr 1
        push_cast
        ring

end TopComb
