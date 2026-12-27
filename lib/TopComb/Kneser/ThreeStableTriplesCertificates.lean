module

public import TopComb.Kneser.ThreeStableTriplesSearch

/-!
# The chromatic number of the Kneser graph of `3`-stable triples for `9 ≤ n ≤ 14`

For `9 ≤ n ≤ 14` the Kneser graph of the `3`-stable `3`-subsets of `[n]` has chromatic number
`n - 6`, the finite part of Theorem 1.6 of arXiv:2607.12912
(`StableKneser.familyChromatic_threeStable_triples_of_le`).

By `StableKneser.familyChromatic_threeStable_of_weight` it is enough to give weights to the
`3`-stable `3`-sets such that every intersecting family without a common point has weight at most
`W`, where `(n - 7) W` is less than the total weight. The certificate for `n` consists of the list
of the sets with weight `2`, as bit masks; all other sets have weight `1`. These lists and the
numbers are as follows.

| `n` | sets of weight `2` | `W` | `(n - 7) W` | total weight |
|---|---|---|---|---|
| 9 | none | 0 | 0 | 3 |
| 10 | none | 0 | 0 | 10 |
| 11 | none | 5 | 20 | 22 |
| 12 | gaps `4, 4, 4` | 8 | 40 | 44 |
| 13 | gaps `4, 4, 5` | 12 | 72 | 78 |
| 14 | gaps `4, 5, 5` | 14 | 98 | 112 |

The bound `W` is verified by `StableKneser.tripleSearch`, evaluated by the kernel. For `n = 9` and
`n = 10` the value `W = 0` says that every intersecting family has a common point.
-/

@[expose] public section

open Finset

namespace TopComb.StableKneser

/-- The weight of a bit mask: `2` for the members of the list `l` and `1` otherwise. -/
def maskWeight (l : List ℕ) (m : ℕ) : ℕ := if m ∈ l then 2 else 1

/-- The chromatic number from a list of sets of weight two for which the search is positive. -/
theorem familyChromatic_three_of_tripleSearch {n f W : ℕ} (l : List ℕ) (hn : 9 ≤ n)
    (hs : tripleSearch f W 0 (2 ^ n - 1) (tripleList n (maskWeight l)) = true)
    (hW : (n - 7) * W < ∑ σ ∈ stableSets 3 n 3, maskWeight l (setMask σ)) :
    familyChromatic 2 {σ : Finset (Fin n) | σ ∈ kSets n 3 ∧ IsStable 3 σ} = n - 6 := by
  rw [familyChromatic_threeStable_of_weight (by decide) hn (fun σ => maskWeight l (setMask σ))
    fun C hC hint hstar => ?_]
  · omega
  · rw [show n - 3 * 3 + 2 = n - 7 by omega]
    exact (Nat.mul_le_mul_left _ (sum_le_of_tripleSearch_tripleList hs hC hint hstar)).trans_lt hW

/-- The bit masks of the `3`-subsets of `[12]` with gaps `4, 4, 4`. -/
def heavyTriples12 : List ℕ := [273, 546, 1092, 2184]

/-- The bit masks of the `3`-subsets of `[13]` with gaps `4, 4, 5`. -/
def heavyTriples13 : List ℕ :=
  [273, 529, 545, 546, 1058, 1090, 1092, 2116, 2180, 2184, 4232, 4360, 4368]

/-- The bit masks of the `3`-subsets of `[14]` with gaps `4, 5, 5`. -/
def heavyTriples14 : List ℕ :=
  [529, 545, 1057, 1058, 1090, 2114, 2116, 2180, 4228, 4232, 4360, 8456, 8464, 8720]

theorem tripleSearch_nine :
    tripleSearch 10 0 0 (2 ^ 9 - 1) (tripleList 9 (maskWeight [])) = true := by
  decide +kernel

theorem tripleSearch_ten :
    tripleSearch 20 0 0 (2 ^ 10 - 1) (tripleList 10 (maskWeight [])) = true := by
  decide +kernel

theorem tripleSearch_eleven :
    tripleSearch 30 5 0 (2 ^ 11 - 1) (tripleList 11 (maskWeight [])) = true := by
  decide +kernel

theorem tripleSearch_twelve :
    tripleSearch 40 8 0 (2 ^ 12 - 1) (tripleList 12 (maskWeight heavyTriples12)) = true := by
  decide +kernel

theorem tripleSearch_thirteen :
    tripleSearch 60 12 0 (2 ^ 13 - 1) (tripleList 13 (maskWeight heavyTriples13)) = true := by
  decide +kernel

theorem tripleSearch_fourteen :
    tripleSearch 90 14 0 (2 ^ 14 - 1) (tripleList 14 (maskWeight heavyTriples14)) = true := by
  decide +kernel

/-- **The Kneser graph of the `3`-stable triples for small `n`** (Theorem 1.6 of arXiv:2607.12912
for `n ≤ 14`): for `9 ≤ n ≤ 14` the Kneser graph of the `3`-stable `3`-subsets of `[n]` has
chromatic number `n - 6`. -/
theorem familyChromatic_threeStable_triples_of_le {n : ℕ} (h9 : 9 ≤ n) (h14 : n ≤ 14) :
    familyChromatic 2 {σ : Finset (Fin n) | σ ∈ kSets n 3 ∧ IsStable 3 σ} = n - 6 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
  · exact familyChromatic_three_of_tripleSearch _ h9 tripleSearch_nine (by decide +kernel)
  · exact familyChromatic_three_of_tripleSearch _ h9 tripleSearch_ten (by decide +kernel)
  · exact familyChromatic_three_of_tripleSearch _ h9 tripleSearch_eleven (by decide +kernel)
  · exact familyChromatic_three_of_tripleSearch _ h9 tripleSearch_twelve (by decide +kernel)
  · exact familyChromatic_three_of_tripleSearch _ h9 tripleSearch_thirteen (by decide +kernel)
  · exact familyChromatic_three_of_tripleSearch _ h9 tripleSearch_fourteen (by decide +kernel)

end TopComb.StableKneser
