module

public import TopComb.Combinatorics.Chessboard.Shelling

/-!
# Shellability of multiple chessboard complexes

Theorem 3.1 of arXiv:1702.05466 is the shellability theorem of
Jojić--Vrećica--Živaljević for multiple chessboard complexes. The complex consists of rook
configurations with at most one rook per row and at most `k i` rooks in column `i`.
-/

@[expose] public section

open Finset

namespace AffineTverbergType

/-- Theorem 3.1 of arXiv:1702.05466: the multiple chessboard complex is shellable if
`m ≥ ∑ i, k i + n - 1`. This is Theorem 4.4 of arXiv:1412.0386. -/
theorem theorem_3_1 {m n : ℕ} (k : Fin n → ℕ)
    (hbound : (∑ i, k i) + n - 1 ≤ m) :
    (TopComb.multiChessCx m k).IsShellable ((∑ i, k i) - 1) :=
  TopComb.isShellable_multiChessCx k hbound

end AffineTverbergType
