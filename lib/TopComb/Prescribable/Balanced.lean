module

public import TopComb.Prescribable.Defs

@[expose] public section

/-!
# Balanced tuples: the chessboard complex depends only on the sum

A balanced tuple `dd` (any two entries differ by at most one) with sum `T` is a permutation of
`lower r T`, the nondecreasing balanced tuple with sum `T` (`Combinatorics/Tuple.lean`). Since
`Fits` is invariant under permuting the target, a size vector fits `dd` iff it fits `lower r T`
(`fits_iff_fits_lower_of_balanced`); hence the symmetric multiple chessboard complexes agree:
`Σ^dd_N = Σ^{lower r T}_N` (`SigmaSet_eq_lower_of_balanced`). The proof compares both sides with
Lemma 2.3 of `Combinatorics/Tuple.lean` (`fits_iff_of_balanced`) instead of building the
permutation.

Used for arXiv:1702.05466, Lemma 2.10, whose constraint map is stated for every balanced tuple,
from the form for `lower r ((r-1)d)` proved for arXiv:2612.02152, Lemma 8.2.
-/

noncomputable section

open Finset

namespace TopComb

variable {r : ℕ} {dd : Fin r → ℕ}

/-- Every entry of a balanced tuple is its smallest entry `k₁` or `k₁ + 1`. -/
theorem Balanced.eq_or (h : Balanced dd) (i : Fin r) : dd i = k1 dd ∨ dd i = k1 dd + 1 := by
  obtain ⟨j, hj⟩ := exists_eq_k1 (Fin.pos i) dd
  have h1 := h i j
  have h2 := k1_le dd i
  omega

/-- A balanced tuple has sum `r k₁ + s`, where `s` counts the entries `k₁ + 1`. -/
theorem Balanced.sum_eq (h : Balanced dd) : ∑ i, dd i = r * k1 dd + s dd := by
  rw [← sum_dhat]
  exact sum_congr rfl fun i _ => (dhat_eq_self_of_balanced h i).symm

theorem Balanced.card_eq_succ (h : Balanced dd) : #{i | dd i = k1 dd + 1} = s dd := by
  simp only [s]
  congr 1
  exact filter_congr fun i _ => by rcases h.eq_or i with h' | h' <;> omega

/-- `lower r T` for `T = r k + s` with `s < r`: the entries are `k`, and `k + 1` from index
`r - s` on. -/
theorem lower_eq_of_lt {k s : ℕ} (hs : s < r) (i : Fin r) :
    lower r (r * k + s) i = k + if r - s ≤ (i : ℕ) then 1 else 0 := by
  have hr : 0 < r := by omega
  simp only [lower, Nat.mul_add_div hr, Nat.div_eq_of_lt hs, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hs, add_zero]

/-- For a balanced tuple `dd` with sum `T`, a size vector fits `dd` iff it fits `lower r T`. -/
theorem fits_iff_fits_lower_of_balanced (h : Balanced dd) (a : Fin r → ℕ) :
    Fits a dd ↔ Fits a (lower r (∑ i, dd i)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨fun _ => ⟨1, fun i => i.elim0⟩, fun _ => ⟨1, fun i => i.elim0⟩⟩
  have hs := s_lt hr dd
  rw [h.sum_eq]
  have hlow := lower_eq_of_lt (k := k1 dd) hs
  have hlow' : ∀ i, lower r (r * k1 dd + s dd) i = k1 dd ∨
      lower r (r * k1 dd + s dd) i = k1 dd + 1 := fun i => by
    rw [hlow]
    split_ifs <;> simp
  have hcard : #{i | lower r (r * k1 dd + s dd) i = k1 dd + 1} = s dd := by
    have : (univ.filter fun i : Fin r => lower r (r * k1 dd + s dd) i = k1 dd + 1) =
        univ.filter fun i : Fin r => r - s dd ≤ (i : ℕ) :=
      filter_congr fun i _ => by rw [hlow]; split_ifs <;> omega
    rw [this, card_filter_le_val]
    omega
  rw [fits_iff_of_balanced h.eq_or, fits_iff_of_balanced hlow', h.card_eq_succ, hcard]

/-- **The chessboard complex of a balanced tuple depends only on its sum**:
`Σ^dd_N = Σ^{lower r T}_N` for `T = ∑ dᵢ`. -/
theorem SigmaSet_eq_lower_of_balanced (h : Balanced dd) (N : ℕ) :
    SigmaSet r N dd = SigmaSet r N (lower r (∑ i, dd i)) := by
  ext z
  simp only [mem_SigmaSet, fits_iff_fits_lower_of_balanced h]

end TopComb

end
