module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# The h-vector by a difference table

The entries of the h-vector of a simplicial complex can be computed from the f-vector by a variant
of Pascal's triangle: the numbers of the faces are written on the right side of the triangle, the
number `1` on the left side, and every other entry is the difference of its two upper neighbours.

* `TopComb.differenceTable f`: the table for a sequence `f`.
* `TopComb.differenceTable_augFaceCount`: **the row `d + 1` of the table for the f-vector contains
  the h-vector**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 8.3 (Stanley's trick).
-/

@[expose] public section

namespace TopComb

/-- **The difference table** of a sequence `f`. The last entry of the row `n` is `f n`, the entry
`0` of every row is `f 0`, and every other entry is its upper right neighbour minus its upper left
neighbour. -/
def differenceTable (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => f 0
  | _ + 1, 0 => f 0
  | n + 1, k + 1 =>
    if k = n then f (n + 1) else differenceTable f n (k + 1) - differenceTable f n k

variable {f : ℕ → ℤ} {n k : ℕ}

@[simp] theorem differenceTable_zero_right : differenceTable f n 0 = f 0 := by
  cases n <;> simp [differenceTable]

@[simp] theorem differenceTable_self : differenceTable f n n = f n := by
  cases n <;> simp [differenceTable]

theorem differenceTable_succ_succ (h : k < n) : differenceTable f (n + 1) (k + 1) =
    differenceTable f n (k + 1) - differenceTable f n k := by
  simp [differenceTable, h.ne]

/-- **Stanley's trick.** Without its last entry, the row `d + 1` of the difference table for the
f-vector of a simplicial complex is the h-vector with respect to the size `d` of the facets. -/
theorem differenceTable_augFaceCount {ι : Type*} (K : PreAbstractSimplicialComplex ι) {d : ℕ}
    (hk : k ≤ d) : differenceTable (fun i => (K.augFaceCount i : ℤ)) (d + 1) k = K.hNumber d k := by
  have hrec : ∀ n, K.hPolynomial (n + 1) = K.hPolynomial n * (1 - Polynomial.X) +
      Polynomial.C (K.augFaceCount (n + 1) : ℤ) * Polynomial.X ^ (n + 1) := fun n => by
    rw [K.hPolynomial_def, K.hPolynomial_def, Finset.sum_range_succ, Finset.sum_mul, Nat.sub_self,
      pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show n + 1 - i = n - i + 1 by omega, pow_succ, mul_assoc _ _ (1 - Polynomial.X)]
  have hstep : ∀ n k, K.hNumber (n + 1) (k + 1) = K.hNumber n (k + 1) - K.hNumber n k +
      if k = n then (K.augFaceCount (n + 1) : ℤ) else 0 := fun n k => by
    rw [K.hNumber_def, hrec, Polynomial.coeff_add, mul_sub, mul_one, Polynomial.coeff_sub,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul_X_pow]
    simp only [K.coeff_hPolynomial, Nat.add_right_cancel_iff]
  induction d generalizing k with
  | zero =>
    obtain rfl := Nat.le_zero.1 hk
    simp
  | succ d ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k ≤ d := Nat.succ_le_succ_iff.1 hk
      rw [differenceTable_succ_succ (Nat.lt_succ_of_le hk'), ih hk', hstep]
      rcases hk'.eq_or_lt with rfl | hlt
      · rw [differenceTable_self, K.hNumber_eq_zero_of_lt (Nat.lt_succ_self k), ite_eq_left rfl]
        ring
      · rw [ih hlt, ite_eq_right hlt.ne, add_zero]

end TopComb
