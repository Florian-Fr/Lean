module

public import TopComb.FaceNumbers.Unimodality
public import TopComb.SimplicialPolytopes.Macaulay

/-!
# Families of M-sequences

An M-sequence is the sequence of the numbers of elements of size `i` in a nonempty lower set of
multisets (`TopComb.GTheorem.IsMSequence`). By Macaulay's theorem the condition is `g 0 = 1` and
`g (i + 1) ≤ pseudopower i (g i)` for `i ≥ 1`.

* `TopComb.FaceNumbers.isMSequence_choose`: the numbers `binom x i`, the f-vector of a simplex.
* `TopComb.FaceNumbers.isMSequence_truncChoose`: these numbers for `i ≤ r`, continued by `0`.
* `TopComb.FaceNumbers.isMSequence_choose_add`: the numbers `binom (m + i - 1) i` of all multisets
  with elements in a set of `m` elements.
* `TopComb.FaceNumbers.isMSequence_update_one`: the entry `g 1` may be enlarged.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 8.34.
-/

public section

open TopComb.GTheorem TopComb.SimplicialPolytopes

namespace TopComb.FaceNumbers

/-- The numbers `binom x i`, `i ≥ 0`, are an M-sequence. -/
theorem isMSequence_choose (x : ℕ) : IsMSequence fun i => x.choose i := by
  refine isMSequence_iff.2 ⟨Nat.choose_zero_right x, fun i hi => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  change x.choose (r + 2) ≤ pseudopower (r + 1) (x.choose (r + 1))
  rw [pseudopower_choose]
  exact Nat.choose_le_choose _ (Nat.le_succ x)

/-- The numbers `binom x i` for `i ≤ r`, continued by `0`, are an M-sequence. -/
theorem isMSequence_truncChoose (x r : ℕ) : IsMSequence (truncChoose x r) :=
  (isMSequence_choose x).truncate r

/-- The numbers `binom (m + i - 1) i` of the multisets of size `i` with elements in a set of `m`
elements are an M-sequence. -/
theorem isMSequence_choose_add (m : ℕ) : IsMSequence fun i => (m + i - 1).choose i := by
  refine isMSequence_iff.2 ⟨Nat.choose_zero_right _, fun i hi => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  change (m + (r + 1)).choose (r + 2) ≤ pseudopower (r + 1) ((m + r).choose (r + 1))
  rw [pseudopower_choose, add_assoc]

/-- An M-sequence remains an M-sequence if the entry `g 1` is replaced by a larger number. -/
theorem isMSequence_update_one {g : ℕ → ℕ} (hg : IsMSequence g) {m : ℕ} (hm : g 1 ≤ m) :
    IsMSequence (Function.update g 1 m) := by
  obtain ⟨h0, h⟩ := isMSequence_iff.1 hg
  refine isMSequence_iff.2 ⟨by rw [Function.update_of_ne (by omega), h0], fun i hi => ?_⟩
  rw [Function.update_of_ne (by omega)]
  by_cases h1 : i = 1
  · subst h1
    rw [Function.update_self]
    exact (h 1 hi).trans (pseudopower_mono 1 hm)
  · rw [Function.update_of_ne h1]
    exact h i hi

end TopComb.FaceNumbers
