module

public import TopComb.Tverberg.NumberBasic

@[expose] public section

/-!
# Generalized van Kampen–Flores from topological Tverberg

The constraint argument in arXiv:1510.07984, Theorem 3.2, works whenever
topological Tverberg holds in one higher target dimension. No prime-power
assumption is needed for this implication. We use `skelWeight`, which is
continuous and vanishes exactly on the requested skeleton, as the additional
coordinate.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N k : ℕ}

/-- The constraint implication for any simplex satisfying the pigeonhole
bound. A Tverberg theorem in dimension `d + 1` forces coincidence on the
`k`-skeleton in dimension `d`. -/
theorem topPrescribableAt_skel_of_tverbergAt_of_le
    (hN : N + 2 ≤ r * (k + 2)) (h : TverbergAt r (d + 1) N) :
    TopPrescribableAt r d N (fun _ => k) :=
  not_not.1 fun hnot =>
    tverbergAt_iff_not_exists_isAlmostEmb.1 h (exists_isAlmostEmb_of_not_topPrescribableAt hN hnot)

/-- The essential conclusion after Theorem 3.2 of arXiv:1510.07984:
topological Tverberg in dimension `d + 1` implies generalized
van Kampen–Flores in dimension `d`, for the same multiplicity. -/
theorem topPrescribableAt_skel_of_tverbergAt (hr : 1 ≤ r)
    (hk : (r - 1) * d ≤ r * k)
    (h : TverbergAt r (d + 1) ((r - 1) * (d + 2))) :
    TopPrescribableAt r d ((r - 1) * (d + 2)) (fun _ => k) := by
  apply topPrescribableAt_skel_of_tverbergAt_of_le (h := h)
  have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  nlinarith

/-- Generalized van Kampen–Flores in every target dimension (Theorem 3.2).
The integer inequality is equivalent to the paper's ceiling bound for
positive `r`. -/
theorem van_kampen_flores_general (hpp : IsPrimePow r)
    (hk : (r - 1) * d ≤ r * k) :
    TopPrescribableAt r d ((r - 1) * (d + 2)) (fun _ => k) := by
  exact topPrescribableAt_skel_of_tverbergAt (by have := hpp.two_le; omega) hk
    (tverbergAt_of_isPrimePow hpp (by simp [Nat.add_assoc]))

end TopComb
