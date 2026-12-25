module

import TopComb.Covering.UniversalDiscrete
import TopComb.WreathPower.SymmetricGroups

/-! # Axiom audit of the library: detection for wreath products and symmetric groups

Prints the statements on the detection of the cohomology of the wreath product `G ≀ ℤ/p` by `Gᵖ` and
`G × ℤ/p`, on the detection of the cohomology of the symmetric groups by the elementary abelian
`p`-subgroups, by the translations and by products of smaller symmetric groups, for all prime
numbers `p`, and on equivariant maps into the contractible free space of a group. Checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/WreathPower.lean`. -/

/-! ### The group cohomology of a wreath product -/

#check @TopComb.WreathPower.trivialRes
/-- info: 'TopComb.WreathPower.trivialRes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.trivialRes

#check @TopComb.WreathPower.trivialRes_comp
/-- info: 'TopComb.WreathPower.trivialRes_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.trivialRes_comp

#check @TopComb.WreathPower.baseHom
/-- info: 'TopComb.WreathPower.baseHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.baseHom

#check @TopComb.WreathPower.diagonalWreathHom
/-- info: 'TopComb.WreathPower.diagonalWreathHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.diagonalWreathHom

#check @TopComb.WreathPower.eq_zero_of_trivialRes_wreath
/-- info: 'TopComb.WreathPower.eq_zero_of_trivialRes_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.eq_zero_of_trivialRes_wreath

/-! ### Cyclic powers of simplicial sets -/

#check @TopComb.WreathPower.isCob_of_diag
/-- info: 'TopComb.WreathPower.isCob_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.isCob_of_diag

/-! ### Products -/

#check @TopComb.WreathPower.Detects
/-- info: 'TopComb.WreathPower.Detects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.Detects

#check @TopComb.WreathPower.Detects.prod
/-- info: 'TopComb.WreathPower.Detects.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.Detects.prod

/-! ### Classifying spaces -/

#check @TopComb.WreathPower.coeffEquiv_coeffRes
/-- info: 'TopComb.WreathPower.coeffEquiv_coeffRes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.coeffEquiv_coeffRes

#check @TopComb.WreathPower.coeffRes_eq_zero_iff
/-- info: 'TopComb.WreathPower.coeffRes_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.coeffRes_eq_zero_iff

#check @TopComb.WreathPower.eq_zero_of_coeffRes_wreath
/-- info: 'TopComb.WreathPower.eq_zero_of_coeffRes_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.eq_zero_of_coeffRes_wreath

/-! ### Elementary abelian subgroups -/

#check @TopComb.WreathPower.DetectedByElementary
/-- info: 'TopComb.WreathPower.DetectedByElementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.DetectedByElementary

#check @TopComb.WreathPower.DetectedByElementary.prod
/-- info: 'TopComb.WreathPower.DetectedByElementary.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.DetectedByElementary.prod

#check @TopComb.WreathPower.DetectedByElementary.wreath
/-- info: 'TopComb.WreathPower.DetectedByElementary.wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.DetectedByElementary.wreath

#check @TopComb.WreathPower.DetectedByElementary.of_index_ne_zero
/-- info: 'TopComb.WreathPower.DetectedByElementary.of_index_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.DetectedByElementary.of_index_ne_zero

#check @TopComb.WreathPower.detectedByElementary_sylow_perm
/-- info: 'TopComb.WreathPower.detectedByElementary_sylow_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.detectedByElementary_sylow_perm

#check @TopComb.WreathPower.detectedByElementary_perm
/-- info: 'TopComb.WreathPower.detectedByElementary_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.detectedByElementary_perm

#check @TopComb.WreathPower.eq_zero_of_coeffRes_elementary
/-- info: 'TopComb.WreathPower.eq_zero_of_coeffRes_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.eq_zero_of_coeffRes_elementary

/-! ### The translations and the blocks -/

#check @TopComb.WreathPower.blockHom
/-- info: 'TopComb.WreathPower.blockHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.blockHom

#check @TopComb.WreathPower.not_dvd_index_wreathPerm
/-- info: 'TopComb.WreathPower.not_dvd_index_wreathPerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.not_dvd_index_wreathPerm

#check @TopComb.WreathPower.eq_zero_of_trivialRes_translations
/-- info: 'TopComb.WreathPower.eq_zero_of_trivialRes_translations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.eq_zero_of_trivialRes_translations

#check @TopComb.WreathPower.eq_zero_of_coeffRes_translations
/-- info: 'TopComb.WreathPower.eq_zero_of_coeffRes_translations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.eq_zero_of_coeffRes_translations

#check @TopComb.WreathPower.eq_zero_of_coeffRes_cyclic_wreath
/-- info: 'TopComb.WreathPower.eq_zero_of_coeffRes_cyclic_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathPower.eq_zero_of_coeffRes_cyclic_wreath

/-! ### Equivariant maps into the contractible free space -/

#check @TopComb.equivariantHomotopic_universalGSpace
/-- info: 'TopComb.equivariantHomotopic_universalGSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomotopic_universalGSpace
