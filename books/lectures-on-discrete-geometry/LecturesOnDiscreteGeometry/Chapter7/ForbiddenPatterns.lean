module

public import Mathlib.SetTheory.Cardinal.Finite
public import TopComb.Combinatorics.PermutationPatterns

/-!
# Chapter 7: Permutations and matrices with forbidden patterns

J. Matoušek, *Lectures on Discrete Geometry*, Section 7.3, p. 177.

The book states the conjecture of Stanley and Wilf on permutations that do not contain a given
pattern and the conjecture of Füredi and Hajnal on matrices of zeros and ones that do not contain a
given permutation matrix. Both were proved by A. Marcus and G. Tardos, *Excluded permutation
matrices and the Stanley–Wilf conjecture*, J. Combin. Theory Ser. A 107 (2004), 153–160.

A matrix is given by the finite set of the positions of its ones in `ℕ × ℕ`. The set
`avoidingMatrices σ n` consists of the matrices with `n` rows and `n` columns that do not contain
the permutation matrix of `σ`, and `avoidingPermutations σ n` of the permutations of `n` elements
that do not contain `σ`.
-/

public section

open Finset TopComb

namespace LecturesOnDiscreteGeometry

variable {k : ℕ}

/-- **The conjecture of Füredi and Hajnal** (p. 177), proved by Marcus and Tardos. Let `σ` be a
permutation of `k` elements. If a matrix of zeros and ones with `n` rows and `n` columns has no rows
`r 0 < … < r (k - 1)` and columns `s 0 < … < s (k - 1)` with ones at all the positions
`(r u, s (σ u))`, it has at most `2 k ^ 4 C(k ^ 2, k) n` ones. -/
theorem page_177_furedi_hajnal (σ : Equiv.Perm (Fin k)) {n : ℕ} {M : Finset (ℕ × ℕ)}
    (hn : M ⊆ range n ×ˢ range n)
    (hM : ¬∃ r s : Fin k → ℕ, StrictMono r ∧ StrictMono s ∧ ∀ u, (r u, s (σ u)) ∈ M) :
    #M ≤ 2 * k ^ 4 * (k ^ 2).choose k * n :=
  card_le_of_not_containsPermutationMatrix hM hn

/-- **Klazar's reduction** (p. 177): the conjecture of Füredi and Hajnal implies that of Stanley and
Wilf. If the matrices with `m` rows and `m` columns that do not contain the permutation matrix of
`σ` have at most `c m` ones, for all `m`, there are at most `15 ^ (2 c n)` permutations of `n`
elements that do not contain `σ`. -/
theorem page_177_klazar {σ : Equiv.Perm (Fin k)} {c : ℕ}
    (h : ∀ m, ∀ M ∈ avoidingMatrices σ m, #M ≤ c * m) (n : ℕ) :
    #(avoidingPermutations σ n) ≤ 15 ^ (2 * c * n) :=
  card_avoidingPermutations_le_of_linear h n

/-- **The conjecture of Stanley and Wilf** (p. 177), proved by Marcus and Tardos. For every `k`
there is a number `C` such that for every permutation `σ` of `k` elements and all `n` at most
`C ^ n` permutations `π` of `n` elements do not contain `σ`, that is, have no indices
`i 0 < … < i (k - 1)` with `σ u < σ v ↔ π (i u) < π (i v)` for all `u < v`. One can take
`C = 15 ^ (4 k ^ 4 C(k ^ 2, k))`. -/
theorem page_177_stanley_wilf (k : ℕ) : ∃ C : ℕ, C = 15 ^ (4 * k ^ 4 * (k ^ 2).choose k) ∧
    ∀ (σ : Equiv.Perm (Fin k)) (n : ℕ),
      Nat.card {π : Equiv.Perm (Fin n) // ¬∃ i : Fin k → Fin n, StrictMono i ∧
        ∀ u v, u < v → (σ u < σ v ↔ π (i u) < π (i v))} ≤ C ^ n := by
  classical
  refine ⟨_, rfl, fun σ n => le_trans (le_of_eq ?_) (card_avoidingPermutations_le σ n)⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext π
  rw [mem_avoidingPermutations, mem_filter, and_iff_right (mem_univ π), ContainsPattern]

end LecturesOnDiscreteGeometry
