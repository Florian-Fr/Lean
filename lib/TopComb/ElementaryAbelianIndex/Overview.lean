module

public import TopComb.ElementaryAbelianIndex.Dold
public import TopComb.ElementaryAbelianIndex.InducedCriterion

/-!
# Serre spectral sequences for elementary abelian groups

Let `p` be a prime, `G` a finite elementary abelian `p`-group and `X` a path connected `G`-space. If
the representations of `G` on `H^q(X; 𝔽_p)` for `1 ≤ q ≤ n` are built by extensions from
representations induced from proper subgroups, then the row zero of the Leray–Serre spectral
sequence of the Borel construction `X → X_G → BG` does not change from `E₂` to `E_{n + 2}`, the map
`H^j(BG; 𝔽_p) → H^j(X_G; 𝔽_p)` is injective for `j ≤ n + 1`, and there is no `G`-map from `X` to a
`G`-space `Y` for which this map is not injective in some degree `j ≤ n + 1`. This is Section 4 of
P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
J. Topology 8 (2015), 414–456. This module collects the results.

## Main results

* `IsProperlyInduced`, `IsFilteredInduced`: the two classes of representations;
  `IsProperlyInduced.of_isInternal` for a decomposition into permuted summands,
  `isProperlyInduced_iff_exists_ind` for the description by induced representations,
  `IsFilteredInduced.extension` for extensions.
* `ElementaryLocalization.exists_restriction_eq_zero`: a product of classes of nontrivial characters
  with trivial restriction to all proper subgroups; the multiplication by it is injective.
* `JoinBorel.exists_isKilledBy`: such a class operates nilpotently on `H^*(BG; M)` for a filtered
  induced representation `M`.
* `ElementaryLocalization.page_d_eq_zero`, `ElementaryLocalization.bijective_rowZeroMap`: the
  differentials into the row zero and the row zero of the pages `E₂, …, E_{n + 2}`.
* `JoinBorel.partialIndex`, `JoinBorel.partialIndex_anti`: the partial Fadell–Husseini index and its
  monotonicity.
* `Volovikov.le_volovikovIndex_of_isFilteredInduced`,
  `Volovikov.isEmpty_equivariantMap_of_isFilteredInduced`: the index and the generalized Dold
  theorem.

## Method

The class `ξ` of the second item operates on all pages, the differentials commute with this
operation up to sign, and a power of `ξ` annihilates the rows `1, …, n`. A differential with values
in the row zero therefore takes values that are annihilated by a power of `ξ`. As the row zero is
`H^*(BG; 𝔽_p)`, on which the multiplication by `ξ` is injective, the differential is zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology

namespace TopComb

/-! ### Worked examples -/

/-- The functions on a finite `G`-set without fixed points form a properly induced
representation. -/
example {k G ι W : Type} [CommRing k] [Group G] [Fintype ι] [DecidableEq ι] [MulAction G ι]
    [AddCommGroup W] [Module k W] (hf : ∀ i : ι, ∃ g : G, g • i ≠ i)
    (ρ : Representation k G (ι → W)) (hρ : ∀ g f i, ρ g f i = f (g⁻¹ • i)) :
    IsProperlyInduced ρ :=
  PermutedProjections.isProperlyInduced
    { proj := fun i ↦ LinearMap.single k (fun _ ↦ W) i ∘ₗ LinearMap.proj i
      sum_proj := fun f ↦ Finset.univ_sum_single f
      proj_proj := fun i f ↦ by simp
      proj_proj_of_ne := fun i j f h ↦ by simp [Pi.single_eq_of_ne h]
      proj_smul := fun g i f ↦ funext fun j ↦ by
        rw [hρ]
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply, hρ,
          inv_smul_smul, LinearMap.coe_single, Pi.single_apply]
        simp only [inv_smul_eq_iff] } hf

/-- The theorem of Dold: let `G` be a finite elementary abelian `p`-group, `X` a path connected
`G`-space with `H^q(X; 𝔽_p) = 0` for `1 ≤ q ≤ n` and `Y` a `G`-space with `i_G(Y) ≤ n + 1`, for
example a free `G`-space for `G = ℤ/p` whose orbit space has dimension at most `n`. Then there is no
`G`-map `X → Y`. -/
example {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Finite G] (hexp : ∀ g : G, g ^ p = 1)
    {X Y : Type} [TopologicalSpace X] [PathConnectedSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y] {n : ℕ}
    (hX : ∀ q, 1 ≤ q → q ≤ n → Subsingleton (CohomologyGroup (ZMod p) (TopCat.of X) q))
    (hY : Volovikov.volovikovIndex p G Y ≤ ((n + 1 : ℕ) : ℕ∞)) :
    IsEmpty (EquivariantMap G X Y) := by
  refine ⟨fun f ↦ ?_⟩
  have h := (Volovikov.le_volovikovIndex_of_isFilteredInduced (X := X) hexp fun q hq hq' ↦
    have := hX q hq hq'
    isFilteredInduced_of_subsingleton).trans ((Volovikov.volovikovIndex_anti f).trans hY)
  have := Nat.cast_le.1 h
  omega

end TopComb
