module

public import FewVertices.Fary

@[expose] public section

/-! # Problem 10: embeddability and linear embeddability on few vertices

Problem 10 of arXiv:2109.04855 asks whether a simplicial complex on `d+4`, or even `d+5`,
vertices that embeds into `ℝ^d` also embeds linearly into `ℝ^d`. `Problem10 k` is the statement
for complexes on `d+k` labels; the paper asks about `k = 4` and `k = 5`. For `k = 3` it is
Theorem 4 (`problem10_three`). For `k = 6` the answer is negative by Brehm's nine-vertex Möbius
strip, which the paper cites and which is not formalized here.
-/

namespace FewVertices

open TopComb

/-- **Problem 10 of arXiv:2109.04855**, for complexes on `d+k` labels: every complex on `d+k`
labels (`N+1 = d+k`) that embeds into Euclidean `d`-space embeds linearly into it. The paper
asks whether this holds for `k = 4` or `k = 5`; it is an open problem. -/
def Problem10 (k : ℕ) : Prop :=
  ∀ d N : ℕ, N + 1 = d + k → ∀ K : Cx N, EmbedsIn K d → EmbedsLinearly K d

/-- For complexes on `d+3` labels, the statement of Problem 10 is Theorem 4 of
arXiv:2109.04855 (`thm4_euclid`). -/
theorem problem10_three : Problem10 3 := by
  intro d N hN K hK
  obtain rfl : N = d + 2 := by omega
  exact (thm4_euclid K).mp hK

end FewVertices
