module

public import TopComb.HW.SBMain
public import TopComb.Unknot.SignedCutPullback

@[expose] public section

/-!
# The PL Haefliger–Weber theorem by the single-ball proof of Step B

The two statements `SignedPullbackStmt` and `SimplicialTriStmt`, proved in
`TopComb/Unknot/SignedCutPullback.lean`
(`TopComb.signedPullback`, `TopComb.simplicialTri`), discharge the hypotheses of the assembly
(`HW/SBMain.lean`):

* `weberProp7Stmt`: `WeberProp7Stmt n d` for `3 ≤ n`, `3n + 3 ≤ 2d`;
* `fktStmt`: Step B, `FKTStmt n d`, in the same range;
* `weberStmt`: `WeberStmt` (Weber's theorem in the PL category), with Step A
  (`nondegAEStmt_of_le`).

The proof of Step B is the single-ball proof, in place of Weber's §6: one PL ball per bad pair
of original faces, a collapsible contact set on its boundary, a relative re-embedding and
relative unknotting. The README of `papers/2511.07636`, section "The proof of Weber's theorem",
describes this route.
-/

namespace TopComb.HW

/-- The pullback of a signed function, in the form used by the assembly. -/
theorem signedPullbackStmt : SignedPullbackStmt := TopComb.signedPullback

/-- The simplicial pullback triangulations, in the form used by the assembly. -/
theorem simplicialTriStmt : SimplicialTriStmt := TopComb.simplicialTri

/-- **Weber's Proposition 7** (`WeberProp7Stmt`) in the range `3 ≤ n`, `3n + 3 ≤ 2d`. -/
theorem weberProp7Stmt {n d : ℕ} (hn : 3 ≤ n) (hd : 3 * n + 3 ≤ 2 * d) : WeberProp7Stmt n d :=
  weberProp7Stmt_of_pullback signedPullbackStmt simplicialTriStmt hn hd

/-- **Step B** (`FKTStmt`): a nondegenerate PL almost embedding of a complex of dimension at most
`n` in `ℝ^d`, `3 ≤ n`, `3n + 3 ≤ 2d`, can be changed into a PL embedding. -/
theorem fktStmt {n d : ℕ} (hn : 3 ≤ n) (hd : 3 * n + 3 ≤ 2 * d) : FKTStmt n d :=
  fktStmt_of_pullback signedPullbackStmt simplicialTriStmt hn hd

/-- **The PL Haefliger–Weber theorem** (`WeberStmt`): a finite complex of dimension at most `n`
has a PL embedding in `ℝ^d` when `3n + 3 ≤ 2d` and there is a continuous odd map
`Conf₂ |K| → S^{d-1}`. -/
theorem weberStmt : WeberStmt :=
  weberStmt_of_pullback signedPullbackStmt simplicialTriStmt

end TopComb.HW
