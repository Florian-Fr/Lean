module

public import TopComb.SubgroupComplexesWebb.CohomologyFormula
public import TopComb.SubgroupComplexesWebb.EquivariantComplementation
public import TopComb.SubgroupComplexesWebb.OrbitSpace
public import TopComb.SubgroupComplexesWebb.ProjectiveDimension
public import TopComb.SubgroupComplexesWebb.QuillenSolvable
public import TopComb.SubgroupComplexesWebb.VirtualProjectivity

/-!
# Webb's theorem, orbit spaces and solvable groups

This module imports the second part of the results on complexes of subgroups. Let `G` be a finite
group and `p` a prime. `S_p(G)` is the poset of the nontrivial `p`-subgroups and `A_p(G)` the poset
of the nontrivial elementary abelian `p`-subgroups; `G` acts on both by conjugation. The results of
the first part are in `TopComb.SubgroupComplexes.Main`.

## The orbit space

* `TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset` (Symonds; conjectured by
  Webb): if `p` divides the order of `G`, then the orbit space of the order complex of `S_p(G)` is
  contractible. The same holds for `A_p(G)`, for the radical `p`-subgroups and for the complex of
  the chains of `p`-subgroups that are normal in their greatest element.

## Webb's theorem

The chains are the bases of permutation modules, and these form the augmented chain complex
`TopComb.SubgroupComplexes.posetChainComplex`.

* `TopComb.SubgroupComplexes.exists_iso_biprod_projective_posetChainComplex` (Webb): over a field of
  characteristic `p`, or over a complete Noetherian local ring with residue characteristic `p`, the
  augmented chain complex of a finite `G`-poset, in which the fixed points of all nontrivial
  `p`-subgroups are contractible, is the direct sum of a complex of projective modules and a
  contractible complex. For `S_p(G)` see
  `TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset`, and
  `TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset_padicInt` for the `p`-adic
  integers.
* `TopComb.SubgroupComplexes.exists_homotopy_map_posetChainComplex_zero` (Webb): an additive functor
  that vanishes on projective modules maps this complex to a contractible complex.
* `TopComb.SubgroupComplexes.exists_projective_iso_even_odd`: the reduced Lefschetz module, also
  known as generalized Steinberg module, is a difference of two projective modules. By construction
  these are direct sums of direct summands of the finitely generated modules of the chain complex.
* `TopComb.SubgroupComplexes.natCard_dvd_eulerChar_sub_one_of_hasContractibleFixedPoints`: K. S.
  Brown's theorem on the Euler characteristic as a corollary, with the divisibility of the
  dimensions of projective modules over a finite field of characteristic `p`,
  `TopComb.SubgroupComplexes.natCard_dvd_finrank_of_projective`.
* `TopComb.SubgroupComplexes.finrank_groupCohomology_eq_sum` (Webb): let `M` be a finite-dimensional
  representation of `G` over a field of characteristic `p`, and let `P` be a finite `G`-poset in
  which the fixed points of all nontrivial `p`-subgroups are contractible. For `n ≥ 1` the dimension
  of `H^n(G; M)` is the alternating sum of the dimensions of the groups `H^n(G_σ; M)` for the
  stabilizers `G_σ` of representatives of the orbits of the nonempty chains of `P`.

## Solvable groups

* `TopComb.SubgroupComplexes.hasNonzeroHomology_elementaryPSubgroupPoset` (Quillen): if `G` is
  solvable and has no normal `p`-subgroup except `1`, then the reduced homology of `A_p(G)` in the
  top degree is not zero, with coefficients in every nontrivial commutative ring.
* `TopComb.SubgroupComplexes.contractibleSpace_pSubgroupPoset_iff` (Quillen): for a solvable group
  `S_p(G)` is contractible if and only if `G` has a normal `p`-subgroup different from `1`.

## Complements

* `TopComb.nonempty_homotopyEquiv_fixedPoints_wedge_isCompl`: the homotopy complementation formula
  for the fixed points of a group that acts on a lattice.
* `TopComb.SubgroupComplexes.isEquivariantlyContractible_subgroupLattice`: if a normal subgroup has
  no complement, then the poset of the subgroups different from `1` and `G` is equivariantly
  contractible.

## Example

The order complex of the `2`-subgroups of the symmetric group on three letters consists of three
points. It is not contractible, and its orbit space is a point:
`TopComb.SubgroupComplexes.not_contractibleSpace_pSubgroupPoset_perm_three` and
`TopComb.SubgroupComplexes.contractibleSpace_orbitSpace_pSubgroupPoset_perm`.
-/

@[expose] public section

open MulAction TauCeti.AbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.SubgroupComplexes

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

/-- For a prime number `p ≤ n` the orbit space of the complex of the `p`-subgroups of the symmetric
group on `n` letters is contractible. -/
theorem contractibleSpace_orbitSpace_pSubgroupPoset_perm (p n : ℕ) [Fact p.Prime] (h : p ≤ n) :
    ContractibleSpace (orbitRel.Quotient (Equiv.Perm (Fin n))
      (orderComplex (PSubgroupPoset p (Equiv.Perm (Fin n)))).Realization) := by
  refine contractibleSpace_orbitSpace_pSubgroupPoset p _ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact Nat.dvd_factorial (Fact.out : p.Prime).pos h

/-- The symmetric group on three letters is solvable. -/
theorem isSolvable_perm_three : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have h : Group.IsSolvable (Equiv.Perm.sign (α := Fin 3)).ker :=
    Group.isSolvable_of_comm (by decide)
  exact Group.isSolvable_of_ker_le_range (Equiv.Perm.sign (α := Fin 3)).ker.subtype
    (Equiv.Perm.sign (α := Fin 3)) (by simp)

set_option maxRecDepth 4000 in
/-- The complex of the `2`-subgroups of the symmetric group on three letters is not contractible. -/
theorem not_contractibleSpace_pSubgroupPoset_perm_three :
    ¬ ContractibleSpace (orderComplex (PSubgroupPoset 2 (Equiv.Perm (Fin 3)))).Realization := by
  have := isSolvable_perm_three
  rw [contractibleSpace_pSubgroupPoset_iff]
  rintro ⟨P, hPn, hP, hne⟩
  obtain ⟨⟨g, hg⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
  obtain ⟨h, h1, h3⟩ := (by decide : ∀ g : Equiv.Perm (Fin 3), g ≠ 1 →
    ∃ h, h * g * h⁻¹ * g ≠ 1 ∧ (h * g * h⁻¹ * g) ^ 3 = 1) g fun h => hg1 (Subtype.ext h)
  obtain ⟨m, hm⟩ := hP ⟨_, P.mul_mem (hPn.conj_mem g hg h) hg⟩
  have h2 : orderOf (h * g * h⁻¹ * g) ∣ 2 ^ m := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hm)
  have h4 := Nat.dvd_gcd h2 (orderOf_dvd_of_pow_eq_one h3)
  rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_left m (by norm_num)), Nat.dvd_one,
    orderOf_eq_one_iff] at h4
  exact h1 h4

end TopComb.SubgroupComplexes
