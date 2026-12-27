module

public import TopComb.Kneser.ThreeStableTriplesBound
public import TopComb.Kneser.ThreeStableTriplesCertificates
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The chromatic number of the Kneser graph of `3`-stable triples

A `3`-subset of the cycle `[n]` is `3`-stable if any two of its elements have cyclic distance at
least three. The Kneser graph of these sets has chromatic number `n - 6` for every `n ≥ 9`. This is
the case `s = k = 3` of a conjecture of F. Meunier, proved by W.-C. Chen, A. Parker and S. Zerbib
(arXiv:2607.12912).

* `familyChromatic_two_threeStable_triples`: Theorem 1.6 of arXiv:2607.12912.
* `chromaticNumber_threeStable_triples`: the same as a statement on the chromatic number of the
  graph.

By `StableKneser.familyChromatic_threeStable_of_card` it is enough to bound the intersecting
families without a common point. For `n ≥ 15` they have at most `3 n - 28` members by
`StableKneser.card_le_of_intersecting_triples`, and
`3 (n - 7) (3 n - 28) < n (n - 7) (n - 8) / 2`. For `9 ≤ n ≤ 14` the families are bounded with
weights and a finite search, see `TopComb.Kneser.ThreeStableTriplesCertificates`.
-/

@[expose] public section

open Finset

namespace TopComb

open StableKneser

/-- The numerical comparison for Theorem 1.6 of arXiv:2607.12912. -/
theorem StableKneser.triples_card_lt {n c : ℕ} (hn : 15 ≤ n) (hc : c ≤ 3 * n - 28) :
    3 * (n - 3 * 3 + 2) * c < n * (n - 2 * 3 - 1).choose (3 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
  have h1 : (m + 15 - 2 * 3 - 1).choose (3 - 1) * 2 = (m + 8) * (m + 7) := by
    rw [show m + 15 - 2 * 3 - 1 = m + 7 + 1 by omega, show 3 - 1 = 1 + 1 from rfl,
      ← Nat.add_one_mul_choose_eq, Nat.choose_one_right]
  have h2 : c ≤ 3 * m + 17 := by omega
  rw [show m + 15 - 3 * 3 + 2 = m + 8 by omega]
  have h3 : 3 * (m + 8) * c ≤ 3 * (m + 8) * (3 * m + 17) := Nat.mul_le_mul_left _ h2
  have h4 : (m + 15) * (m + 15 - 2 * 3 - 1).choose (3 - 1) * 2 =
      (m + 15) * ((m + 8) * (m + 7)) := by rw [mul_assoc, h1]
  have h5 : 3 * (m + 8) * (3 * m + 17) * 2 + (m + 8) * (m ^ 2 + 4 * m + 3) =
      (m + 15) * ((m + 8) * (m + 7)) := by ring
  have h6 : 0 < (m + 8) * (m ^ 2 + 4 * m + 3) := by positivity
  omega

/-- **The chromatic number of the Kneser graph of `3`-stable triples** (Theorem 1.6 of
arXiv:2607.12912, by W.-C. Chen, A. Parker and S. Zerbib): for `n ≥ 9` the Kneser graph of the
`3`-stable `3`-subsets of `[n]` has chromatic number `n - 6`. -/
theorem familyChromatic_two_threeStable_triples {n : ℕ} (hn : 9 ≤ n) :
    familyChromatic 2 {σ : Finset (Fin n) | σ ∈ kSets n 3 ∧ IsStable 3 σ} = n - 6 := by
  rcases Nat.lt_or_ge 14 n with h | h
  · rw [familyChromatic_threeStable_of_card (by decide) hn fun C hC hint hstar =>
      triples_card_lt h (card_le_of_intersecting_triples h hC hint hstar)]
    omega
  · exact familyChromatic_threeStable_triples_of_le hn h

/-- **Theorem 1.6 of arXiv:2607.12912** for the graph: for `n ≥ 9` the graph on the `3`-stable
`3`-subsets of `[n]` in which disjoint sets are adjacent has chromatic number `n - 6`. -/
theorem chromaticNumber_threeStable_triples {n : ℕ} (hn : 9 ≤ n) :
    (kneserGraph {σ : Finset (Fin n) | σ ∈ kSets n 3 ∧ IsStable 3 σ}).chromaticNumber =
      (n - 6 : ℕ) :=
  chromaticNumber_threeStable_eq (by decide) (familyChromatic_two_threeStable_triples hn)

end TopComb
