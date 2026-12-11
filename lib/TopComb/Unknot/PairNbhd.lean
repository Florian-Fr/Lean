module

public import TopComb.Unknot.Pair
public import TopComb.Unknot.NbhdFn

@[expose] public section

/-!
# C4: neighbourhoods of a proper ball in codimension `≥ 3` are standard (statement)

Statement file for C4, a step of the unknotting induction (`TopComb.Unknot.UnknotInduction`;
Zeeman, *Seminar on combinatorial topology*, Ch. IV, proof of Theorem 9 from Lemma 20, the `Bᵢ`
induction).

**The statement.** Let `(P, D)` be a proper `(q, n)` ball pair, `q − n ≥ 3`, and `ψ` a
neighbourhood function of `D` in `P` (`IsNbhdFn`: PL on `P`, `≥ 0`, zero exactly on `D`). Then for
all small `ε > 0` the pair `({x ∈ P | ψ x ≤ ε}, D)` is a standard `(q, n)` ball pair.

**Consumer.** C5 (`Pₙ`): for a proper ball pair `(B, D)` with `B ↘ D` (Lemma 20), C3
(`TopComb.collapseNbhd_of_expansionInv` and its instances) gives `(B, D) ≅ ({ψ ≤ ε}, D)` for every
neighbourhood function `ψ` of `D` in `B` and all small `ε`. C4 makes the right-hand side standard,
for the same `ψ` and the same filter `𝓝[>] 0`; the two `∀ᶠ` combine by `Filter.Eventually.and`.

**Choices.**
* The ambient `P` is a PL `q`-ball and `(P, D)` is proper. This is the setting of C5 (`P = B`, or
  the column `Δ^{q−1} × I` after the transport, which is again a proper ball pair). Local
  flatness of `(P, D)` is not a hypothesis: it follows from `P_{n−1}` and `S_{n−1}`
  (`TopComb.IsProperBallPair.isLocallyFlatPair_of_unknot`, B3).
* The inputs allowed are `UnknotBallStmt (n − 1)`, `UnknotSphereStmt (n − 1)`
  and `BallComplementStmt`; the theorem proving `PairNbhdStmt n` takes them as hypotheses.
* For `n = 0`, `D` is a point and the statement is the standardness of small neighbourhoods of a
  point of `∂P`.

## Main definitions

* `TopComb.PairNbhdStmt n`: C4 in dimension `n`, for every `q ≥ n + 3`.
-/

noncomputable section

open Set Filter Topology

namespace TopComb

/-- **C4** (Zeeman, Seminar Ch. IV, the `Bᵢ` induction in the proof of Theorem 9). For a proper
`(q, n)` ball pair `(P, D)` of codimension `q − n ≥ 3` and any neighbourhood function `ψ` of `D` in
`P`, the small sublevel sets `{x ∈ P | ψ x ≤ ε}` form standard ball pairs with `D`. Proved from
`P_{n−1}`, `S_{n−1}` and `BallComplementStmt`. -/
def PairNbhdStmt (n : ℕ) : Prop :=
  ∀ q : ℕ, n + 3 ≤ q → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P D : Set E) (ψ : E → ℝ), IsProperBallPair q n P D →
    IsNbhdFn P D ψ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsStdBallPair q n {x ∈ P | ψ x ≤ ε} D

end TopComb
