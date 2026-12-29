module

public import TopComb.Pseudolines.ClassNumbers

/-!
# Chapter 6: Encodings of arrangements of pseudolines

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.2, p. 139.

Arrangements of pseudolines and their affine isomorphism classes are those of the module
`Chapter6.Pseudolines`: the pseudolines are graphs of continuous functions `f i : ℝ → ℝ`, numbered
from bottom to top on the left, `simpleClasses n` consists of the classes of simple arrangements of
`n` pseudolines and `isomorphismClasses n` of those of all arrangements. Pseudolines, rows and
columns are numbered from `0`.
-/

public section

open Finset TopComb.Pseudolines

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **Felsner's encoding of a simple arrangement of pseudolines** (p. 139). The entry in row `i` and
column `j` of the matrix `encodingMatrix f` is `1` if and only if the crossing on the pseudoline `i`
that has `j` crossings on `i` to the left of it is with a pseudoline `k > i`. Two simple
arrangements of `n` pseudolines are affinely isomorphic if and only if their matrices are equal. -/
theorem page_139_encoding {f g : Fin n → ℝ → ℝ} (hf : IsPseudolineArrangement f)
    (hfs : IsSimple f) (hg : IsPseudolineArrangement g) (hgs : IsSimple g) :
    (∀ i j, encodingMatrix f i j = true ↔
      ∃ k, i < k ∧ #{l | l ≠ i ∧ crossing f i l < crossing f i k} = (j : ℕ)) ∧
      (AffinelyIsomorphic f g ↔ encodingMatrix f = encodingMatrix g) :=
  ⟨fun _ _ => encodingMatrix_eq_true_iff, affinelyIsomorphic_iff_encodingMatrix_eq hf hfs hg hgs⟩

/-- **The number of arrangements of pseudolines** (p. 139). There are at most `2 ^ ((n - 1) ^ 2)`,
hence at most `2 ^ (n ^ 2)`, affine isomorphism classes of arrangements of `n` pseudolines, simple
or not, and at most `∏_{i < n} C(n - 1, i)` classes of simple arrangements. For `n ≥ 5` there are at
least `2 ^ (n ^ 2 / 81)` classes, already of simple arrangements. So the lower bound of p. 134 has
the right order in the exponent. -/
theorem page_139_number_of_classes :
    (isomorphismClasses n).ncard ≤ 2 ^ (n - 1) ^ 2 ∧
      (isomorphismClasses n).ncard ≤ 2 ^ n ^ 2 ∧
      (simpleClasses n).ncard ≤ ∏ i ∈ range n, (n - 1).choose i ∧
      (5 ≤ n → (2 : ℝ) ^ ((n : ℝ) ^ 2 / 81) ≤ (simpleClasses n).ncard) :=
  ⟨ncard_isomorphismClasses_le n, (ncard_isomorphismClasses_le n).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (Nat.sub_le n 1) 2)),
    ncard_simpleClasses_le_prod_choose n, two_rpow_le_ncard_simpleClasses⟩

end LecturesOnDiscreteGeometry
