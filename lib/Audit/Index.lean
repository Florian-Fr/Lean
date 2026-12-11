import TopComb.Index.BoxComplex
import TopComb.Index.Sphere
import TopComb.Rips.Coindex
import TopComb.Rips.CoverIndex

/-! # Axiom audit of the library: the Z/2-index, box and Vietoris–Rips complexes

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Index.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

/-! ## From arXiv:2609.10402

General results of the formalization of arXiv:2609.10402 (`papers/2609.10402`), moved here
with their guards from that paper's `Audit.lean`. -/

-- Borsuk–Ulam: the antipodal d-sphere has index d ([2609.10402, §2]; Index/Sphere.lean).
#check TopComb.index_sphere

/-- info: 'TopComb.index_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.index_sphere

-- Box complexes of graphs: χ ≥ ind + 1 ≥ coind + 1 ≥ ω ([2609.10402, §5.4]; Index/BoxComplex.lean).
#check TopComb.BoxComplex.coloring_index
#check TopComb.BoxComplex.index_le_colors
#check TopComb.BoxComplex.clique_coindex
#check TopComb.BoxComplex.cliqueNum_coindex

/-- info: 'TopComb.BoxComplex.coloring_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BoxComplex.coloring_index

/-- info: 'TopComb.BoxComplex.index_le_colors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BoxComplex.index_le_colors

/-- info: 'TopComb.BoxComplex.clique_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BoxComplex.clique_coindex

/-- info: 'TopComb.BoxComplex.cliqueNum_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BoxComplex.cliqueNum_coindex

-- Vietoris–Rips complexes of spheres: the Adams–Bush–Frick bounds ([2609.10402, §5.6];
-- Rips/Coindex.lean, Rips/CoverIndex.lean).
#check TopComb.Rips.packing_coindex
#check TopComb.Rips.packing_covering_sandwich
#check TopComb.Rips.index_le_covering

/-- info: 'TopComb.Rips.packing_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.packing_coindex

/-- info: 'TopComb.Rips.packing_covering_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.packing_covering_sandwich

/-- info: 'TopComb.Rips.index_le_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Rips.index_le_covering
