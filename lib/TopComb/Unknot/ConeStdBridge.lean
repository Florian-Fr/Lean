module

public import TopComb.Unknot.ConeBall
public import TopComb.Unknot.LinkBoundary

/-!
# A4 for ball pairs, unconditionally

The body of `ConeStdBallPairStmt` is proved as `TopComb.IsStdBallPair.isStdBallPair_coneSet`
(`ConeBall.lean`). This file records the statement as a theorem and removes the hypothesis from
B3 for proper ball pairs (`isLocallyFlatPair_of_isProperBallPair'`).
-/

@[expose] public section

namespace TopComb

/-- **A4 for ball pairs holds** (`IsStdBallPair.isStdBallPair_coneSet`). -/
theorem coneStdBallPairStmt : ConeStdBallPairStmt :=
  fun _ _ _ _ _ _ _ _ h _ ha => h.isStdBallPair_coneSet ha

/-- **B3 for proper ball pairs**, from `P_{n−1}` and `S_{n−1}` alone. -/
theorem IsProperBallPair.isLocallyFlatPair_of_unknot {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hP : UnknotBallStmt (n - 1))
    (hS : UnknotSphereStmt (n - 1)) {q : ℕ} (hq : n + 3 ≤ q) {B D : Set E}
    (h : IsProperBallPair q n B D) : IsLocallyFlatPair q n B D :=
  isLocallyFlatPair_of_isProperBallPair' coneStdBallPairStmt hP hS hq h

end TopComb
