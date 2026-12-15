import TopComb.AKS.Assembly
import TopComb.AKS.Extension
import TopComb.AKS.General
import TopComb.Basic.PGroupFixed
import TopComb.Cyclic.Map
import TopComb.Cyclic.Slots
import TopComb.Prime.Cyclic
import TopComb.Prime.Ozaydin
import TopComb.Prime.Regular
import TopComb.Prime.TargetComplex
import TopComb.Prime.Volovikov
import TopComb.Spaces.CycleJoin
import TopComb.Volovikov.Assembly
import TopComb.Volovikov.Borel
import TopComb.Volovikov.CharacterFamily
import TopComb.Volovikov.Characters
import TopComb.Volovikov.FreeRepresentation
import TopComb.Volovikov.Kunneth
import TopComb.Volovikov.Ozaydin
import TopComb.Volovikov.Periodicity
import TopComb.Volovikov.Representation

/-! # Axiom audit of the library: equivariant topology

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Equivariant.lean` (`scripts/verify.sh` runs every file of
`Audit/`). The file imports only the modules of the results it checks, not the root `TopComb`.

Comments cite the numbering of the paper a result first served ("Thm. 6.1", "Blueprint" for
arXiv:2612.02152, "[2609.10402, ...]"). -/

-- (OZ) for primes (Blueprint App. C).
#check TopComb.ozaydinInput_of_prime

/-- info: 'TopComb.ozaydinInput_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ozaydinInput_of_prime

-- Lemma 9.6 (Dold), the ℤ/p case used in §9.1; core of ozaydinInput_of_prime.
#check TopComb.lemma_9_6_cyclic

/-- info: 'TopComb.lemma_9_6_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.lemma_9_6_cyclic

-- The regular embedding (Z/p)^a -> S_r (proved).
#check TopComb.exists_regular_subgroup

/-- info: 'TopComb.exists_regular_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_regular_subgroup

-- A transitive subgroup has no fixed point on S(W_r^{D}).
#check TopComb.exists_tupAct_ne_of_transitive

/-- info: 'TopComb.exists_tupAct_ne_of_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_tupAct_ne_of_transitive

-- Reduction to VolovikovStatement: no S_r-map from an m-connected space to W_r^{D} \ 0.
#check TopComb.not_isNConnected_of_map_Wne

/-- info: 'TopComb.not_isNConnected_of_map_Wne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_isNConnected_of_map_Wne

-- Fidelity check: VolovikovStatement holds for r prime (Dold's theorem).
#check TopComb.volovikovInput_prime

/-- info: 'TopComb.volovikovInput_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.volovikovInput_prime

-- Dold's theorem for Z/p acting by cyclic shift on W_p^{D} (arXiv:1411.4417, Lemma 4, form used).
#check TopComb.not_isNConnected_of_cyclic_map_Wne
#check TopComb.exists_eq_zero_of_cyclic_map

/-- info: 'TopComb.not_isNConnected_of_cyclic_map_Wne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_isNConnected_of_cyclic_map_Wne

/-- info: 'TopComb.exists_eq_zero_of_cyclic_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_eq_zero_of_cyclic_map

-- Trivial stabilizers on joins of simplex boundaries on any label type (Blueprint C.2 for `[r]`).
#check TopComb.joinBoundaryCx_trivial_stabilizer

/-- info: 'TopComb.joinBoundaryCx_trivial_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.joinBoundaryCx_trivial_stabilizer

-- The join C_{2r}^{*(m+1)} of cycles in [r]^{*(2m+2)} is 2m-connected, and a proper subset for
-- r ≥ 3 (arXiv:1702.05466, after Theorem 4.4).
#check TopComb.isConnBelow_poly_cycPre

/-- info: 'TopComb.isConnBelow_poly_cycPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConnBelow_poly_cycPre

-- C_{2r}^{*k} * [r] for an odd number of coordinates, and cycles with a permutation conjugate to
-- the rotation in each pair of coordinates (for Theorem 1.7 of arXiv:2310.17065).
#check TopComb.isConnBelow_poly_cycPre_of_le

/-- info: 'TopComb.isConnBelow_poly_cycPre_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConnBelow_poly_cycPre_of_le

#check TopComb.isConnBelow_poly_cycPermPre

/-- info: 'TopComb.isConnBelow_poly_cycPermPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isConnBelow_poly_cycPermPre

-- Volovikov's lemma for linear representation spheres of (Z/p)^n (Lemma 3.3 of arXiv:1702.05466
-- for Y = S(V) and a connectivity hypothesis).
#check TopComb.exists_eq_zero_of_representation

/-- info: 'TopComb.exists_eq_zero_of_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_eq_zero_of_representation

#check TopComb.exists_mem_J_not_mem_CycleJoin

/-- info: 'TopComb.exists_mem_J_not_mem_CycleJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_J_not_mem_CycleJoin

-- Volovikov's theorem (= VolovikovStatement), proved for all r, D.
#check TopComb.Volovikov.not_equivariant_of_isNConnected

/-- info: 'TopComb.Volovikov.not_equivariant_of_isNConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Volovikov.not_equivariant_of_isNConnected

-- Volovikov's theorem for any family of nontrivial characters of an elementary abelian p-group.
#check TopComb.Volovikov.exists_common_zero

/-- info: 'TopComb.Volovikov.exists_common_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Volovikov.exists_common_zero

-- A free real representation of Z/q splits into nontrivial characters, and Dold's theorem for
-- free linear representations (arXiv:1411.4417, Lemma 4, general form).
#check TopComb.Volovikov.exists_family
#check TopComb.exists_eq_zero_of_freeRepresentation

/-- info: 'TopComb.Volovikov.exists_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Volovikov.exists_family

/-- info: 'TopComb.exists_eq_zero_of_freeRepresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_eq_zero_of_freeRepresentation

-- (OZ_{r,D}) from Volovikov's theorem, for every r and D.
#check TopComb.not_exists_srMap_of_isPrimePow

/-- info: 'TopComb.not_exists_srMap_of_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_exists_srMap_of_isPrimePow

-- Özaydin cyclic: independence of the character slots of W_r^{⊕d}.
#check TopComb.Cyclic.slotSum_eq_zero

/-- info: 'TopComb.Cyclic.slotSum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Cyclic.slotSum_eq_zero

-- Özaydin cyclic: the pair value vanishes only at zero weights.
#check TopComb.Cyclic.pval_eq_zero

/-- info: 'TopComb.Cyclic.pval_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Cyclic.pval_eq_zero

-- Özaydin cyclic: assembly of the Z/r-map from slot values.
#check TopComb.Cyclic.exists_map_of_slots

/-- info: 'TopComb.Cyclic.exists_map_of_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Cyclic.exists_map_of_slots

-- Özaydin cyclic: tight block for r even, r ≥ 6.
#check TopComb.Cyclic.exists_map_even

/-- info: 'TopComb.Cyclic.exists_map_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Cyclic.exists_map_even

-- Özaydin cyclic: tight block for r = 4, d ≥ 3.
#check TopComb.Cyclic.exists_map_four

/-- info: 'TopComb.Cyclic.exists_map_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Cyclic.exists_map_four

-- Özaydin cyclic: tight block for r odd composite.
#check TopComb.Cyclic.exists_map_odd

/-- info: 'TopComb.Cyclic.exists_map_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Cyclic.exists_map_odd

-- (OZ^cyc_{r,d}) for every r and d.
#check TopComb.exists_cyclic_equivariant_map_of_not_prime

/-- info: 'TopComb.exists_cyclic_equivariant_map_of_not_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_cyclic_equivariant_map_of_not_prime

-- Volovikov A: character cover of S(W_r^{D}).
#check TopComb.Volovikov.exists_character_cover

/-- info: 'TopComb.Volovikov.exists_character_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Volovikov.exists_character_cover

-- Volovikov D1: cup with e is injective on H*(B(Z/p); F_p).
#check TopComb.Volovikov.exists_injective_singularCup

/-- info: 'TopComb.Volovikov.exists_injective_singularCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Volovikov.exists_injective_singularCup

-- Volovikov D2: Kunneth step for elementary abelian p-groups.
#check TopComb.Volovikov.injective_singularCup_classifyingSpaceMap

/-- info: 'TopComb.Volovikov.injective_singularCup_classifyingSpaceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Volovikov.injective_singularCup_classifyingSpaceMap

-- Volovikov B: products vanish on Borel constructions of covered spaces.
#check TopComb.Volovikov.singularCohomologyMap_borelBaseProj_cupProd_eq_zero

/-- info: 'TopComb.Volovikov.singularCohomologyMap_borelBaseProj_cupProd_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Volovikov.singularCohomologyMap_borelBaseProj_cupProd_eq_zero

-- Volovikov C: injectivity from connectivity.
#check TopComb.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isNConnected

/-- info: 'TopComb.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isNConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isNConnected

-- Kozlov Thm 12.3(2) via PaperLib: shellable (k+1)-dim => k-connected.
#check TopComb.isNConnected_of_isShellable

/-- info: 'TopComb.isNConnected_of_isShellable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isNConnected_of_isShellable

-- (AKS) proved: `AKSStatement r` for every `r`, and the results with it discharged, among them
-- Theorem 1.3 with no hypotheses.
#check TopComb.AKS.exists_srMap_offDiag_of_not_isPrimePow
#check TopComb.AKS.exists_equivariant_of_nullhomotopic
#check TopComb.AKS.aks_of_steps
#check TopComb.AKS.exists_binom_comb

/-- info: 'TopComb.AKS.exists_srMap_offDiag_of_not_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AKS.exists_srMap_offDiag_of_not_isPrimePow

/-- info: 'TopComb.AKS.exists_equivariant_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AKS.exists_equivariant_of_nullhomotopic

/-- info: 'TopComb.AKS.aks_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AKS.aks_of_steps

/-- info: 'TopComb.AKS.exists_binom_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AKS.exists_binom_comb

#check TopComb.exists_fixed_mem_SW_of_isPGroup

/-- info: 'TopComb.exists_fixed_mem_SW_of_isPGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_fixed_mem_SW_of_isPGroup
