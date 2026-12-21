module

public import TopComb.HW.Global
public import TopComb.HW.PWZ

@[expose] public section

/-!
# Step A of Weber's theorem, unconditionally

For arXiv:2511.07636, Theorem 3.1: a finite `n`-complex with a
`ℤ/2`-map from its deleted product to `S^{d−1}` has a PL map to `ℝ^d` that is injective on every
face and an almost embedding, for `n ≥ 3` and `3n + 3 ≤ 2d`. It is `nondegAE` with the PWZ step
`pwzStdWR`.
-/

namespace TopComb.HW

/-- Step A of Weber's theorem, with the PWZ step discharged. -/
theorem nondegAEStmt_of_le {n d : ℕ} (hn : 3 ≤ n) (hd : 3 * n + 3 ≤ 2 * d) :
    NondegAEStmt n d :=
  nondegAE pwzStdWR hn hd

end TopComb.HW
