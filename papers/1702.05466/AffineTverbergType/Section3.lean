module

public import AdmissiblePrescribable.Results.Final

@[expose] public section

/-!
# §3: connectivity of symmetric multiple chessboard complexes

**Theorem 3.4**: if `∑ dᵢ = (r-1)d`, some `d_j < (r-1)(d-1)/r` and `r` is a prime power, then
`Σ_{n,r}^{d₁+1, …, d_r+1}` is not `m`-connected, `m = (r-1)(d+1) - 1`; for `n ≥ m + 2` it is pure
of dimension `m + 1` and not shellable.

The complex on `n = N + 1` vertices is `sigmaCx r N dd` (abstract) with realization
`SigmaSet r N dd ⊆ J r N` (library, `Spaces/Chessboard.lean`, `Spaces/Deleted.lean`). The proof
is the paper's: Theorem 2.8 (`Final.theorem_4_1`) shows that `dd` is not prescribable, and
`Final.theorem_8_4` turns this into the statement (via Volovikov's theorem, proved in the
library).
-/

noncomputable section

open Finset

namespace AffineTverbergType
open TopComb AdmissiblePrescribable

variable {r d : ℕ}

/-- **Theorem 3.4**: let `∑ dᵢ = (r-1)d` with `d_j < (r-1)(d-1)/r` for some `j`, and let `r` be a
prime power. Then for every `n = N + 1` the complex `Σ_{n,r}^{d₁+1, …, d_r+1}` is not
`((r-1)(d+1) - 1)`-connected; for `n ≥ (r-1)(d+1) + 1` it is pure of dimension `(r-1)(d+1)` and
not shellable. -/
theorem theorem_3_4 (hr : IsPrimePow r) {dd : Fin r → ℕ} (hsum : ∑ i, dd i = (r - 1) * d)
    (hj : ∃ j, r * dd j < (r - 1) * (d - 1)) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) := by
  obtain ⟨j, hj⟩ := hj
  exact Final.theorem_8_4 hr hsum (fun h => absurd (Final.theorem_4_1 h j) (by omega)) N

end AffineTverbergType

end
