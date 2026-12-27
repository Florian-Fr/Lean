module

public import TopComb.ConfigurationCohomology.InducedCohomology

/-!
# The cohomology of configuration spaces and its symmetries: main results

This module collects the results on the cohomology of the configuration space `F(V, ι)` of the
injective families `ι → V` in a real vector space `V` of dimension `d ≥ 2` with the action of the
permutations of the finite set `ι`, after Section 3 of P. V. M. Blagojević, W. Lück and G. M.
Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8 (2015), 414–456,
arXiv:1207.2852. The coefficients are an arbitrary commutative ring `R`, and `n` is the number of
elements of `ι`.

## Main results

* `blockConfigurationHomeomorph`: the space `F_π` of the families that are injective on the blocks
  of a partition `π` is the product of the configuration spaces of the blocks.
* `free_cohomology_blockConfiguration`, `subsingleton_cohomology_blockConfiguration`: the cohomology
  of `F_π` is free, and it vanishes above the degree `(d - 1) (n - |π|)`.
* `bijective_toModule_blockInclusion`: the restrictions form an isomorphism from the direct sum of
  the groups `H^{(d-1)(n-j)}(F_π; R)` over the partitions `π` with `j` blocks to
  `H^{(d-1)(n-j)}(F(V, ι); R)`.
* `nontrivial_cohomology_injTuple_iff`: these are exactly the degrees with nonzero cohomology.
* `map_permuteRep_partitionSummand`: a permutation `σ` carries the summand of `π` onto that of
  `σ • π`.
* `forall_smul_setoid_eq_iff_exists_subgroup`: the invariant partitions of a transitive commutative
  group are the partitions into the orbits of the subgroups.
* `exists_isInternal_permuted_summands`, `isProperlyInduced_permuteRep`: for a transitive finite
  `p`-group on `p ^ k` points no summand is invariant in the degrees between `0` and
  `(d - 1) (p ^ k - p ^ (k - 1))`.

## Method

The spaces `F_π` are complements of finitely many disjoint sections of a projection, one for each
point that is added. The Mayer–Vietoris sequence shows that the products of the classes of the edges
of forests are a basis of the cohomology (`exists_basis_forestClass`). A forest with `n - j` edges
has `j` components, and it contributes to exactly one partition with `j` blocks.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace TopComb.ConfigurationCohomology

/-! ### Worked examples -/

/-- For three points in the plane the first cohomology group is the sum of the contributions of the
three partitions into two blocks, that is, of the three pairs of points. -/
example [DecidableEq (Setoid (Fin 3))] : DirectSum.IsInternal fun π : Blocks (Fin 3) 2 =>
    partitionSummand ℤ (EuclideanSpace ℝ (Fin 2)) π.1 1 := by
  have h (i : ℕ) (hi : (2 - 1) * (Nat.card (Fin 3) - 2) = i) :
      DirectSum.IsInternal fun π : Blocks (Fin 3) 2 =>
        partitionSummand ℤ (EuclideanSpace ℝ (Fin 2)) π.1 i := by
    subst hi
    exact isInternal_partitionSummand ℤ le_rfl (by simp) (by simp)
  exact h 1 (by simp)

/-- The group `(ℤ/p)^k` acts by translations on itself. In the degrees between `0` and
`(d - 1) (p ^ k - p ^ (k - 1))` the cohomology of the configuration space of `p ^ k` points in `ℝᵈ`
is a sum of representations induced from proper subgroups. -/
example (p k d i : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hi : 0 < i)
    (hi' : i < (d - 1) * (p ^ k - p ^ (k - 1))) :
    IsProperlyInduced ((permuteRep (ZMod p) (EuclideanSpace ℝ (Fin d))
      (Multiplicative (Fin k → ZMod p)) i).comp
        (MulAction.toPermHom (Multiplicative (Fin k → ZMod p)) _)) := by
  have hc : Nat.card (Multiplicative (Fin k → ZMod p)) = p ^ k := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  exact isProperlyInduced_permuteRep _ (IsPGroup.of_card hc) hc hd (by simp) hi hi'

end TopComb.ConfigurationCohomology
