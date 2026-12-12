module

public import TopComb.Combinatorics.Chessboard.SigmaBridge

/-!
# Shellability of balanced symmetric multiple chessboard complexes

Theorem 3.2 of arXiv:1702.05466 concerns the union of the multiple chessboard complexes
over all permutations of a balanced capacity tuple. The tuple is balanced exactly when
`k i ≤ k j + 1` for all column indices `i, j`.
-/

@[expose] public section

open Finset

namespace AffineTverbergType

/-- Theorem 3.2 of arXiv:1702.05466: balanced symmetric multiple chessboard complexes
are shellable if `m ≥ ∑ i, k i + n - 1`. This is Theorem 4.2 of arXiv:1502.05290. -/
theorem theorem_3_2 {m n : ℕ} (k : Fin n → ℕ)
    (hk : ∀ i j, k i ≤ k j + 1) (hbound : (∑ i, k i) + n - 1 ≤ m) :
    (TopComb.symmetricMultiChessCx m k).IsShellable ((∑ i, k i) - 1) :=
  TopComb.isShellable_symmetricMultiChessCx k hk hbound

/-- Theorem 3.2 of arXiv:1702.05466 in the indexed-join model used for Theorem 3.4,
with column capacities `e i + 1` and `N + 1` rows. -/
theorem theorem_3_2_sigmaCx {r N : ℕ} (e : Fin r → ℕ)
    (he : ∀ i j, e i ≤ e j + 1) (hbound : (∑ i, (e i + 1)) + r - 1 ≤ N + 1) :
    (TopComb.sigmaCx r N e).IsShellable ((∑ i, (e i + 1)) - 1) :=
  TopComb.isShellable_sigmaCx e he hbound

end AffineTverbergType
