import TopComb.DiffCochain.Assembly
import TopComb.DiffCochain.Final
import TopComb.Obstruction.ChartDeg
import TopComb.Obstruction.Degree
import TopComb.Obstruction.Equivariant
import TopComb.Obstruction.GenericValues
import TopComb.Obstruction.Homotopy
import TopComb.Obstruction.Input
import TopComb.Obstruction.Lattice
import TopComb.Obstruction.Regular

/-! # Axiom audit of the library: obstruction theory and difference cochains

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Obstruction.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

-- ObstructionStatement (O7): `φ_f(σ)` on a top cell is the Brouwer degree of `(f xᵢ - f x_m)ᵢ`
-- in the edge-vector chart of the open cell.
#check TopComb.Obstruction.brouwerDegree_eq_interNum

/-- info: 'TopComb.Obstruction.brouwerDegree_eq_interNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Obstruction.brouwerDegree_eq_interNum

-- ObstructionStatement (O1): the Kuhn interpolation on `[0,1] × Δ_N^r` is a partition of unity,
-- local (carriers lie in the closed faces of the supports), and equivariant.
#check TopComb.Obstruction.sum_Ψ
#check TopComb.Obstruction.pt_blk_mem_face
#check TopComb.Obstruction.Hint_tupAct

/-- info: 'TopComb.Obstruction.Hint_tupAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Obstruction.Hint_tupAct

/-- info: 'TopComb.Obstruction.pt_blk_mem_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Obstruction.pt_blk_mem_face

-- `ObstructionStatement`, proved: the obstruction cocycle of a map in general position is an
-- equivariant coboundary if `Π` has an `𝔖_r`-map to `S(W_r^{⊕d})`.
#check TopComb.isEqCoboundary_phi_of_exists_srMap

/-- info: 'TopComb.isEqCoboundary_phi_of_exists_srMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isEqCoboundary_phi_of_exists_srMap

-- ObstructionStatement (O6, O7b): the facet zero counts are equivariant; `φ_f = δ c` from a good homotopy.
#check TopComb.Obstruction.cz_tupAct
#check TopComb.Obstruction.isEqCoboundary_phi_of_isGoodH

/-- info: 'TopComb.Obstruction.isEqCoboundary_phi_of_isGoodH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Obstruction.isEqCoboundary_phi_of_isGoodH

-- ObstructionStatement (O2, O3): generic symmetrized values, regular zeros of the interpolation, a good homotopy.
#check TopComb.Obstruction.exists_generic
#check TopComb.Obstruction.isRegZ_Hint
#check TopComb.Obstruction.exists_isGoodH

/-- info: 'TopComb.Obstruction.exists_isGoodH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Obstruction.exists_isGoodH

-- ObstructionStatement (O2, general form): generic equivariant PL approximation of a continuous equivariant
-- homotopy on `[0,1] × Π`; regular zeros at time 1 on the top cells.
#check TopComb.Obstruction.isRegZ_G1

/-- info: 'TopComb.Obstruction.exists_genericApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Obstruction.exists_genericApprox

-- `DifferenceCochainStatement`, proved (tom Dieck II.3.14, crossing form): the difference cochain
-- of a homotopy between general-position maps, as a signed crossing count on `I × τ`.
#check TopComb.exists_difference_cochain

/-- info: 'TopComb.exists_difference_cochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_difference_cochain

-- `DifferenceCochainStatement`: the reduction to a generic PL approximation of equivariant homotopies, and that approximation.
#check TopComb.DiffCochain.differenceCochainInput_of_eqHomApprox
#check TopComb.DiffCochain.eqHomApprox

/-- info: 'TopComb.DiffCochain.differenceCochainInput_of_eqHomApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.DiffCochain.differenceCochainInput_of_eqHomApprox

/-- info: 'TopComb.DiffCochain.eqHomApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.DiffCochain.eqHomApprox
