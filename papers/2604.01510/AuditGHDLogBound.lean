import SignRank.GHDLogBound

/-! # Axiom audit: the logarithmic bound for Gap Hamming Distance and sign rank with margin

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true AuditGHDLogBound.lean`.

Source: H. Hatami, K. Hosseini, X. Meng, *A Borsuk-Ulam lower bound for sign-rank and its
applications*, Proc. 55th ACM Symposium on Theory of Computing (2023). -/

#check SignRank.succ_le_signRank_ghd
#check SignRank.ghd_log_bound
#check SignRank.exists_signRank_margin_eq

/-- info: 'SignRank.succ_le_signRank_ghd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.succ_le_signRank_ghd

/-- info: 'SignRank.ghd_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.ghd_log_bound

/-- info: 'SignRank.exists_signRank_margin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SignRank.exists_signRank_margin_eq
