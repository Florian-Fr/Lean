module

import TopComb.GromovHausdorff.Codistortion
import TopComb.OddMaps.IcosahedronCover
import TopComb.OddMaps.Hexacosichoron

/-! # Axiom audit of the library: the codistortion formula and coverings of spheres

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Spheres.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("[2301.00246, ...]"). -/

-- Kalton–Ostrovskii formula [2301.00246, §3].
#check TopComb.ofReal_two_mul_ghDist_eq_iInf_codistortion
/-- info: 'TopComb.ofReal_two_mul_ghDist_eq_iInf_codistortion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReal_two_mul_ghDist_eq_iInf_codistortion
#check TopComb.two_mul_ghDist_eq_toReal_iInf_codistortion
/-- info: 'TopComb.two_mul_ghDist_eq_toReal_iInf_codistortion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_ghDist_eq_toReal_iInf_codistortion
#check TopComb.dist_comp_lt_of_pairECodistortion_lt
/-- info: 'TopComb.dist_comp_lt_of_pairECodistortion_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_comp_lt_of_pairECodistortion_lt

-- Covering radius of the icosahedron [2301.00246, Rem. 5.8].
#check TopComb.OddMaps.icosa_quadratic_le
/-- info: 'TopComb.OddMaps.icosa_quadratic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.icosa_quadratic_le
#check TopComb.OddMaps.exists_icosaRaw_inner_ge
/-- info: 'TopComb.OddMaps.exists_icosaRaw_inner_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_icosaRaw_inner_ge
#check TopComb.OddMaps.exists_abs_inner_icosahedronLines_ge
/-- info: 'TopComb.OddMaps.exists_abs_inner_icosahedronLines_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_abs_inner_icosahedronLines_ge
#check TopComb.OddMaps.exists_sep_icosahedronLines_le
/-- info: 'TopComb.OddMaps.exists_sep_icosahedronLines_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_sep_icosahedronLines_le

-- The 600-cell [2301.00246, Rem. 5.9; 2106.14677, Rem. 4.2].
#check TopComb.OddMaps.Hexacosichoron.norm_toR
/-- info: 'TopComb.OddMaps.Hexacosichoron.norm_toR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.Hexacosichoron.norm_toR
#check TopComb.OddMaps.Hexacosichoron.abs_inner_le
/-- info: 'TopComb.OddMaps.Hexacosichoron.abs_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.Hexacosichoron.abs_inner_le
#check TopComb.OddMaps.Hexacosichoron.pi_div_five_le_angle
/-- info: 'TopComb.OddMaps.Hexacosichoron.pi_div_five_le_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.Hexacosichoron.pi_div_five_le_angle
#check TopComb.OddMaps.Hexacosichoron.inv_goldenRatio_le_dist
/-- info: 'TopComb.OddMaps.Hexacosichoron.inv_goldenRatio_le_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.Hexacosichoron.inv_goldenRatio_le_dist
#check TopComb.OddMaps.Hexacosichoron.pi_div_five_le_projCode
/-- info: 'TopComb.OddMaps.Hexacosichoron.pi_div_five_le_projCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.Hexacosichoron.pi_div_five_le_projCode
#check TopComb.OddMaps.Hexacosichoron.exists_inner_ge
/-- info: 'TopComb.OddMaps.Hexacosichoron.exists_inner_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.Hexacosichoron.exists_inner_ge
#check TopComb.OddMaps.Hexacosichoron.cellCentre_inner_le
/-- info: 'TopComb.OddMaps.Hexacosichoron.cellCentre_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.Hexacosichoron.cellCentre_inner_le
#check TopComb.OddMaps.Hexacosichoron.cellCentre_inner_eq
/-- info: 'TopComb.OddMaps.Hexacosichoron.cellCentre_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.Hexacosichoron.cellCentre_inner_eq
