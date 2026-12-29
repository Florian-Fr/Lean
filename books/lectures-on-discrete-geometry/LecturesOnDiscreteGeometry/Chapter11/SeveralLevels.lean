module

public import TopComb.Incidences.SeveralKEdgeLevels

/-!
# Chapter 11: The numbers of k-edges for several values of k

J. Matoušek, *Lectures on Discrete Geometry*, p. 270 and Exercise 11.3.2, p. 281.

For a finite set `X` in the plane `directedKEdges X k` is the set of the pairs `(p, q)` of different
points of `X` such that exactly `k` points of `X` lie to the left of the directed line from `p` to
`q`. These pairs correspond to the `k`-facets of `X`. General position means that no three points of
`X` are on a line. -/

public section

open Finset TopComb.Incidences

namespace LecturesOnDiscreteGeometry

private theorem sq_card_le_two_mul_sum (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) :
    #K * (#K + 1) ≤ 2 * ∑ k ∈ K, k := by
  induction K using Finset.induction_on_max with
  | empty => simp
  | insert a K ha ih =>
    have haK : a ∉ K := fun h => lt_irrefl _ (ha a h)
    have h1 := ih fun k hk => hK k (mem_insert_of_mem hk)
    have h2 : #K + 1 ≤ a := by
      have h3 : insert a K ⊆ Icc 1 a := fun k hk => mem_Icc.2 ⟨hK k hk, by
        rcases mem_insert.1 hk with rfl | hk
        exacts [le_rfl, (ha k hk).le]⟩
      simpa [card_insert_of_notMem haK] using card_le_card h3
    rw [card_insert_of_notMem haK, sum_insert haK]
    nlinarith

/-- **The numbers of `k`-edges for several values of `k`** (p. 270 and Exercise 11.3.2, p. 281). Let
`X` be a set of `n` points in general position in the plane, and let `K` be a finite set of positive
integers. The number of the directed `k`-edges with `k ∈ K` is at most `12 n (∑ k)^(1/2)`, a bound
of Welzl, and at most `11 n (|K| ∑ k)^(1/3)`, where the sums are over `k ∈ K`. The text considers
sets `K` of integers between `1` and `n / 2`. -/
theorem page_270_several_levels {X : Finset (EuclideanSpace ℝ (Fin 2))}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) :
    ∑ k ∈ K, (#(directedKEdges X k) : ℝ) ≤ 12 * #X * √(∑ k ∈ K, (k : ℝ)) ∧
      ∑ k ∈ K, (#(directedKEdges X k) : ℝ) ≤
        11 * #X * ((#K : ℝ) * ∑ k ∈ K, (k : ℝ)) ^ (1 / 3 : ℝ) := by
  have h0 := sum_card_directedKEdges_pow_three_le hX K
  have h1 : #K ≤ ∑ k ∈ K, k := by
    simpa using sum_le_sum fun k hk => hK k hk
  have h2 := sq_card_le_two_mul_sum K hK
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h0
  have e1 : ∑ k ∈ K, (#(directedKEdges X k) : ℝ) = ((∑ k ∈ K, #(directedKEdges X k) : ℕ) : ℝ) := by
    push_cast
    rfl
  have e2 : ∑ k ∈ K, (k : ℝ) = ((∑ k ∈ K, k : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [e1, e2]
  generalize ∑ k ∈ K, #(directedKEdges X k) = N at *
  generalize ∑ k ∈ K, k = S at *
  generalize #K = m at *
  generalize #X = n at *
  have h0 : (N : ℝ) ^ 3 ≤ 512 * (m * (S + m)) * (n : ℝ) ^ 3 := by exact_mod_cast h0
  have h1 : (m : ℝ) ≤ S := by exact_mod_cast h1
  have h2 : (m : ℝ) * (m + 1) ≤ 2 * S := by exact_mod_cast h2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  constructor
  · -- the number of elements of `K` is at most `(2 ∑ k)^(1/2)`
    set r := √(S : ℝ)
    have hr : r ^ 2 = S := Real.sq_sqrt hS
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have h3 : (m : ℝ) ≤ 3 / 2 * r := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (h0.trans ?_)
    have h4 : (m : ℝ) * (S + m) ≤ 3 * r ^ 3 := by
      calc (m : ℝ) * (S + m) ≤ 3 / 2 * r * (S + S) := by gcongr
        _ = 3 * r ^ 3 := by
          rw [← hr]
          ring
    calc 512 * ((m : ℝ) * (S + m)) * (n : ℝ) ^ 3 ≤ 512 * (3 * r ^ 3) * (n : ℝ) ^ 3 := by gcongr
      _ ≤ 1728 * (r ^ 3 * (n : ℝ) ^ 3) := by
        nlinarith [mul_nonneg (pow_nonneg hr0 3) (pow_nonneg hn 3)]
      _ = (12 * n * r) ^ 3 := by ring
  · set r := ((m : ℝ) * S) ^ (1 / 3 : ℝ)
    have hr : r ^ 3 = m * S := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hr0 : 0 ≤ r := by positivity
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (h0.trans ?_)
    calc 512 * ((m : ℝ) * (S + m)) * (n : ℝ) ^ 3 ≤ 512 * (m * (S + S)) * (n : ℝ) ^ 3 := by gcongr
      _ = 1024 * (r ^ 3 * (n : ℝ) ^ 3) := by
        rw [hr]
        ring
      _ ≤ 1331 * (r ^ 3 * (n : ℝ) ^ 3) := by gcongr; norm_num
      _ = (11 * n * r) ^ 3 := by ring

end LecturesOnDiscreteGeometry
