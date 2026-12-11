module

public import TopComb.MW.Global.Ball.Stmt

@[expose] public section

/-!
# The Ball Lemma interface of the globalization is proved

`TopComb.MW.ballLemmaStmt r d k : BallLemmaStmt r d k` discharges the interface statement
`BallLemmaStmt` of `TopComb.MW.Global.Interfaces` (with its local-injectivity hypothesis). The
proof is `nonempty_ballData` (`TopComb.MW.Global.Ball.Stmt`), whose hypothesis `k + 2 ≤ d`
follows from the interface's `k + 3 ≤ d`.

## References

* [Sk17] A. Skopenkov, arXiv:1704.00143v5, Lemma 4.2.
-/

namespace TopComb.MW

/-- **The Ball Lemma in use-site form holds** ([Sk17, Lem 4.2]; `BallLemmaStmt`). -/
theorem ballLemmaStmt (r d k : ℕ) : BallLemmaStmt r d k :=
  fun _ _ _ hk hr hrange hkd hf hgp _ hσ hdisj hbdry hli =>
    nonempty_ballData hk hr hrange (by omega) hf hgp hσ hdisj hbdry hli

end TopComb.MW
