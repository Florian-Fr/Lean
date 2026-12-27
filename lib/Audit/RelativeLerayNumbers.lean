import TopComb.Leray.RelativeMatroid
import TopComb.Leray.RelativeFlats

/-! # Axiom audit of the library: Relative Leray numbers

Source: G. Kalai, R. Meshulam, *Relative Leray numbers via spectral sequences*, arXiv:2002.06630.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/RelativeLerayNumbers.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Proposition 2.1: relative Leray numbers from links.
#check TopComb.Leray.relativeLerayNumber_eq_iInf_link

/-- info: 'TopComb.Leray.relativeLerayNumber_eq_iInf_link' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.relativeLerayNumber_eq_iInf_link

-- Proposition 2.1 for a given bound.
#check TopComb.Leray.isRelativeLeray_iff_link

/-- info: 'TopComb.Leray.isRelativeLeray_iff_link' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isRelativeLeray_iff_link

-- Proposition 2.3.
#check TopComb.Leray.linkDeletionVanishing_add_one_iff

/-- info: 'TopComb.Leray.linkDeletionVanishing_add_one_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.linkDeletionVanishing_add_one_iff

-- The face-wise lemma for a matroid and a complex.
#check TopComb.Leray.exists_indep_notMem_of_acyc_link

/-- info: 'TopComb.Leray.exists_indep_notMem_of_acyc_link' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_indep_notMem_of_acyc_link

-- Theorem 1.6: the relative topological colorful Helly theorem.
#check TopComb.Leray.exists_eRk_compl_le_relativeLerayNumber

/-- info: 'TopComb.Leray.exists_eRk_compl_le_relativeLerayNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_eRk_compl_le_relativeLerayNumber

-- Theorem 1.6 for a given bound.
#check TopComb.Leray.IsRelativeLeray.exists_eRk_compl_le

/-- info: 'TopComb.Leray.IsRelativeLeray.exists_eRk_compl_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsRelativeLeray.exists_eRk_compl_le

-- Theorem 1.4 as the case of all faces.
#check TopComb.Leray.exists_eRk_compl_le_lerayNumber

/-- info: 'TopComb.Leray.exists_eRk_compl_le_lerayNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_eRk_compl_le_lerayNumber

-- Theorem 1.3.
#check TopComb.Leray.IsLeray.exists_colorClass_mem_of_injOn

/-- info: 'TopComb.Leray.IsLeray.exists_colorClass_mem_of_injOn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.exists_colorClass_mem_of_injOn

-- Corollary 3.3 with an inequality for the degree.
#check TopComb.Leray.exists_not_acyc_of_union_eq_inter

/-- info: 'TopComb.Leray.exists_not_acyc_of_union_eq_inter' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_not_acyc_of_union_eq_inter
