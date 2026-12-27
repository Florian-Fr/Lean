module

public import TopComb.Kneser.NonStarBound
public import TopComb.Kneser.StableReduction
public import Mathlib.Tactic.Positivity

/-!
# The chromatic number of `3`-stable Kneser graphs for large `n`

A `k`-subset of the cycle `[n]` is `3`-stable if any two of its elements have cyclic distance at
least three. F. Meunier conjectured that the Kneser graph of the `s`-stable `k`-subsets of `[n]` has
chromatic number `n - s (k - 1)` for `n ≥ s k`. W.-C. Chen, A. Parker and S. Zerbib
(arXiv:2607.12912) proved this for `s = 3`, `k ≥ 4` and `n ≥ k³ + 3k²`.

* `familyChromatic_two_threeStable_of_large`: Theorem 1.5 of arXiv:2607.12912, for `k ≥ 3`.
* `chromaticNumber_threeStable_of_large`: the same as a statement on the chromatic number of the
  graph.

By `StableKneser.familyChromatic_threeStable_of_card` it is enough to bound the intersecting
families without a common point. The bound is `StableKneser.factorial_mul_card_le`, and
`StableKneser.card_lt_of_large` compares it with the number of `3`-stable sets.
-/

@[expose] public section

open Finset Nat

namespace TopComb

namespace StableKneser

/-- Bernoulli's inequality in the form `n ^ j * (n - (j + 1) * e) ≤ (n - e) ^ (j + 1)`. -/
theorem pow_mul_sub_le_sub_pow {n e : ℤ} (he : 0 ≤ e) (hen : e ≤ n) (j : ℕ) :
    n ^ j * (n - (j + 1) * e) ≤ (n - e) ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 : 0 ≤ n ^ j := pow_nonneg (he.trans hen) j
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hen)
    have h2 : 0 ≤ n ^ j * ((j + 1) * e ^ 2) := by positivity
    calc n ^ (j + 1) * (n - ((j + 1 : ℕ) + 1) * e)
        = (n - e) * (n ^ j * (n - (j + 1) * e)) - n ^ j * ((j + 1) * e ^ 2) := by
          push_cast
          ring
      _ ≤ (n - e) ^ (j + 1 + 1) := by
          rw [pow_succ' (n - e) (j + 1)]
          linarith

/-- The numerical comparison for Theorem 1.5 of arXiv:2607.12912: for `k ≥ 3` and `n ≥ k³ + 3k²`, a
number `c ≤ (k + 1) n ^ (k - 2) / (k - 2)!` satisfies
`k (n - 3k + 2) c < n C(n - 2k - 1, k - 1)`. -/
theorem card_lt_of_large {n k c : ℕ} (hk : 3 ≤ k) (hn : k ^ 3 + 3 * k ^ 2 ≤ n)
    (hc : (k - 2)! * c ≤ (k + 1) * n ^ (k - 2)) :
    k * (n - 3 * k + 2) * c < n * (n - 2 * k - 1).choose (k - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 3 := ⟨k - 3, by omega⟩
  simp only [show l + 3 - 1 = l + 2 by omega, show l + 3 - 2 = l + 1 by omega] at *
  have hn' : 3 * (l + 3) ≤ n := by nlinarith
  obtain ⟨q, hq⟩ : ∃ q, n = q + (3 * l + 8) := ⟨n - (3 * l + 8), by omega⟩
  have hq1 : n - 3 * (l + 3) + 2 = q + 1 := by omega
  -- the falling factorial is at least a power of `q = n - 3k + 1`
  have h1 : q ^ (l + 2) ≤ (l + 2)! * (n - 2 * (l + 3) - 1).choose (l + 2) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    refine le_trans (Nat.pow_le_pow_left ?_ _) (Nat.pow_sub_le_descFactorial _ _)
    omega
  have hqk : (l + 3) ^ 3 ≤ q := by nlinarith
  -- Bernoulli's inequality for `q = n - e`
  have h2 : n ^ l * ((l + 3) ^ 3 + 7 * (l + 3)) ≤ q ^ (l + 1) + 2 * n ^ l := by
    have h3 := pow_mul_sub_le_sub_pow (n := n) (e := 3 * l + 8) (by positivity)
      (by rw [hq]; push_cast; linarith) l
    have h4 : (n : ℤ) - (3 * l + 8) = q := by rw [hq]; push_cast; ring
    rw [h4] at h3
    have h5 : (0 : ℤ) ≤ (n : ℤ) ^ l := by positivity
    have h6 : ((l : ℤ) + 3) ^ 3 + 3 * (l + 3) ^ 2 ≤ n := by exact_mod_cast hn
    have h7 : (n : ℤ) ^ l * ((l + 3) ^ 3 + 7 * (l + 3) - 2) ≤
        (n : ℤ) ^ l * (n - (l + 1) * (3 * l + 8)) := mul_le_mul_of_nonneg_left (by nlinarith) h5
    have h8 : (n : ℤ) ^ l * ((l + 3) ^ 3 + 7 * (l + 3)) ≤
        (q : ℤ) ^ (l + 1) + 2 * (n : ℤ) ^ l := by linarith
    exact_mod_cast h8
  have hnl : 0 < n ^ l := pow_pos (by omega) l
  have h3 : (l + 3) * (l + 2) * (l + 4) * (q + 1) * n ^ l < q ^ (l + 2) := by
    have h4 := Nat.mul_le_mul_right q h2
    have h5 : (l + 3) * (l + 2) * (l + 4) * (q + 1) + 2 * q <
        ((l + 3) ^ 3 + 7 * (l + 3)) * q := by nlinarith
    have h6 := Nat.mul_lt_mul_of_pos_right h5 hnl
    rw [pow_succ q (l + 1)]
    nlinarith
  refine lt_of_mul_lt_mul_left (a := (l + 2)!) ?_ (Nat.zero_le _)
  rw [hq1]
  calc (l + 2)! * ((l + 3) * (q + 1) * c)
      = (l + 3) * (l + 2) * (q + 1) * ((l + 1)! * c) := by rw [Nat.factorial_succ (l + 1)]; ring
    _ ≤ (l + 3) * (l + 2) * (q + 1) * ((l + 3 + 1) * n ^ (l + 1)) := Nat.mul_le_mul_left _ hc
    _ = n * ((l + 3) * (l + 2) * (l + 4) * (q + 1) * n ^ l) := by ring
    _ < n * q ^ (l + 2) := Nat.mul_lt_mul_of_pos_left h3 (by omega)
    _ ≤ n * ((l + 2)! * (n - 2 * (l + 3) - 1).choose (l + 2)) := Nat.mul_le_mul_left _ h1
    _ = (l + 2)! * (n * (n - 2 * (l + 3) - 1).choose (l + 2)) := by ring

end StableKneser

open StableKneser

variable {n k : ℕ}

/-- **The chromatic number of `3`-stable Kneser graphs for large `n`** (Theorem 1.5 of
arXiv:2607.12912, by W.-C. Chen, A. Parker and S. Zerbib, there for `k ≥ 4`): for `k ≥ 3` and
`n ≥ k³ + 3k²` the Kneser graph of the `3`-stable `k`-subsets of `[n]` has chromatic number
`n - 3k + 3`. -/
theorem familyChromatic_two_threeStable_of_large (hk : 3 ≤ k) (hn : k ^ 3 + 3 * k ^ 2 ≤ n) :
    familyChromatic 2 {σ | σ ∈ kSets n k ∧ IsStable 3 σ} = n - 3 * k + 3 := by
  refine familyChromatic_threeStable_of_card (by omega) (by nlinarith) fun C hC hint hstar => ?_
  refine card_lt_of_large hk hn ?_
  have h1 := factorial_mul_card_le hk (fun A hA => (mem_stableSets.1 (hC hA)).1) hint
    (by rw [Fintype.card_fin]; omega) hstar
  rwa [Fintype.card_fin] at h1

/-- **Theorem 1.5 of arXiv:2607.12912** for the graph: for `k ≥ 3` and `n ≥ k³ + 3k²` the graph on
the `3`-stable `k`-subsets of `[n]` in which disjoint sets are adjacent has chromatic number
`n - 3k + 3`. -/
theorem chromaticNumber_threeStable_of_large (hk : 3 ≤ k) (hn : k ^ 3 + 3 * k ^ 2 ≤ n) :
    (kneserGraph {σ : Finset (Fin n) | σ ∈ kSets n k ∧ IsStable 3 σ}).chromaticNumber =
      (n - 3 * k + 3 : ℕ) :=
  chromaticNumber_threeStable_eq (by omega) (familyChromatic_two_threeStable_of_large hk hn)

end TopComb
