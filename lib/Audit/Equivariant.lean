import TopComb.AKS.Assembly
import TopComb.AKS.Extension
import TopComb.AKS.General
import TopComb.Cyclic.Map
import TopComb.Cyclic.Slots
import TopComb.Prime.Ozaydin
import TopComb.Prime.Regular
import TopComb.Prime.Volovikov
import TopComb.Volovikov.Assembly
import TopComb.Volovikov.Borel
import TopComb.Volovikov.Characters
import TopComb.Volovikov.Kunneth
import TopComb.Volovikov.Ozaydin
import TopComb.Volovikov.Periodicity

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

-- Reduction to VolovikovInput: no S_r-map from an m-connected space to W_r^{D} \ 0.
#check TopComb.not_isNConnected_of_map_Wne

/-- info: 'TopComb.not_isNConnected_of_map_Wne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.not_isNConnected_of_map_Wne

-- Fidelity check: VolovikovInput holds for r prime (Dold's theorem).
#check TopComb.volovikovInput_prime

/-- info: 'TopComb.volovikovInput_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.volovikovInput_prime

-- Volovikov's theorem (= VolovikovInput), proved for all r, D.
#check TopComb.Volovikov.volovikovInput

/-- info: 'TopComb.Volovikov.volovikovInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Volovikov.volovikovInput

-- (OZ_{r,D}) from Volovikov's theorem, for every r and D.
#check TopComb.ozaydinInput

/-- info: 'TopComb.ozaydinInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ozaydinInput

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
#check TopComb.ozaydinCyclicInput

/-- info: 'TopComb.ozaydinCyclicInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.ozaydinCyclicInput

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

-- (AKS) proved: `AKSInput r` for every `r`, and the results with it discharged, among them
-- Theorem 1.3 with no hypotheses.
#check TopComb.AKS.aksInput
#check TopComb.AKS.exists_equivariant_of_nullhomotopic
#check TopComb.AKS.aks_of_steps
#check TopComb.AKS.exists_binom_comb

/-- info: 'TopComb.AKS.aksInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AKS.aksInput

/-- info: 'TopComb.AKS.exists_equivariant_of_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AKS.exists_equivariant_of_nullhomotopic

/-- info: 'TopComb.AKS.aks_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AKS.aks_of_steps

/-- info: 'TopComb.AKS.exists_binom_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.AKS.exists_binom_comb
