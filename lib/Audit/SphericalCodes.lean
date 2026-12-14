import TopComb.SphericalCodes.Delsarte
import TopComb.SphericalCodes.FixedAngle
import TopComb.SphericalCodes.KabatianskyLevenshtein

/-! # Axiom audit of the library: spherical codes

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SphericalCodes.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

/-! ## From arXiv:2609.10402, second group

Results of 2609.10402 in the modules of its second group (spherical codes), moved here with their
guards from that paper's `Audit.lean`. -/

-- The Delsarte linear programming bound on the sphere and the Kabatiansky–Levenshtein bound
-- (SphericalCodes/Delsarte.lean, SphericalCodes/KabatianskyLevenshtein.lean,
-- SphericalCodes/FixedAngle.lean).
#check TopComb.Zonal.sphere_lp
#check TopComb.Rips.kabatiansky_levenshtein
#check TopComb.Rips.eventually_card_le_of_code

/-- info: 'TopComb.Zonal.sphere_lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Zonal.sphere_lp

/-- info: 'TopComb.Rips.kabatiansky_levenshtein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.kabatiansky_levenshtein

/-- info: 'TopComb.Rips.eventually_card_le_of_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.eventually_card_le_of_code
