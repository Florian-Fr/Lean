module

public import TopComb.Arrangement.HyperplaneOverview
public import TopComb.Arrangement.OrlikSolomonAlgebra.BrokenCircuitComplex
public import TopComb.Arrangement.OrlikSolomonAlgebra.Configuration
public import TopComb.Arrangement.OrlikSolomonAlgebra.FlatPieces
public import TopComb.Arrangement.OrlikSolomonAlgebra.GenericArrangement
public import TopComb.Arrangement.OrlikSolomonAlgebra.Projectivized

/-!
# Orlik–Solomon algebras and complements of complex hyperplane arrangements

This is the entry module of the folder `TopComb/Arrangement/OrlikSolomonAlgebra/`.

## Broken circuits

Let `M` be a finite matroid on a linearly ordered set. A broken circuit is a circuit without its
least element, and an nbc set (`TopComb.IsNBC`) is a set of elements that contains no broken
circuit.

* `TopComb.brokenCircuitComplex`: the complex of the nbc sets. It is pure and shellable
  (`isPure_brokenCircuitComplex`, `isShellable_brokenCircuitComplex`). For a matroid without loops
  with a nonempty ground set it is a cone (`isCone_brokenCircuitComplex`).
* `TopComb.coeff_matroidCharPoly`: the theorem of H. Whitney and G.-C. Rota on the coefficients of
  the characteristic polynomial, with the application to colorings of graphs
  `TopComb.AffineArrangement.card_coloring_eq_sum_nbcSets`.

## The Orlik–Solomon algebra

`TopComb.OrlikSolomonAlgebra M R` has one generator for each flat of rank one. The algebra
`TopComb.OrlikSolomon.ElementAlgebra M R` has one generator for each element; the two algebras agree
for a matroid without loops (`elementAlgebraEquiv`). The matroids are finite in the theorems, and
all statements hold over every commutative ring, those on ranks over every nontrivial one.

* `nbcBasis`: for a matroid without loops the products for the nbc sets are a basis;
  `finrank_orlikSolomonPiece`: the ranks of the graded parts are the absolute values of the
  coefficients of the characteristic polynomial.
* `isInternal_flatPiece`, `natAbs_mu_eq_finrank`: the decomposition by flats of E. Brieskorn, for a
  matroid without loops.
* `injective_deletionHom`, `exact_deletionHom_restrictionMap`, `surjective_restrictionMap`: the
  exact sequence of deletion and restriction.
* `derivation_eq_zero_iff`: if the ground set is nonempty, the algebra with the operator `∂` is
  acyclic; `reducedAlgebra` and `reducedProdEquiv`: the reduced algebra.

## The cohomology ring of the complement

* `complementRingEquiv`, `hyperplaneRingEquiv`: the cohomology ring of the complement of a finite
  family of hyperplanes in a finite-dimensional complex vector space is the Orlik–Solomon algebra,
  over every commutative ring `R : Type`.
* `intersectionLatticeRingEquiv`: the ring is determined by the lattice of intersections.
* `projectivizedRingEquiv`: the ring of the projectivized complement of a nonempty family is the
  reduced algebra.
* `arnoldRingEquiv`: the theorem of V. I. Arnold on the ordered configurations of `n` points of the
  plane.
* `booleanRingEquiv`, `genericRingEquiv`: Boolean and generic arrangements.

## The method

For an nbc set `S` with `k` elements there is a map from the torus `(S¹) ^ k` to the complement,
near a flag of flats that is defined by `S`. The restrictions of the products of `k` classes of
hyperplanes to these tori form a unitriangular matrix. The formula of M. Goresky and R. MacPherson
gives the module `Hᵏ(M; R)` up to a free summand of finite rank. By an argument with surjective
endomorphisms of finitely generated modules the restriction to the tori is an isomorphism. The
relations hold in the cohomology ring, because they hold on the tori. No exact sequence for the
deletion and restriction of spaces is used.

## An example

For three points of the plane the cohomology ring has three generators `ω₀₁`, `ω₁₂`, `ω₀₂` and one
relation. The cohomology groups are free of the ranks `1`, `3`, `2`.
-/

@[expose] public section

open TauCeti Module

namespace TopComb.OrlikSolomon

variable (R : Type) [CommRing R]

/-- The relation for three points of the plane. -/
example : pairClass R (n := 3) ⟨(0, 1), by decide⟩ * pairClass R ⟨(1, 2), by decide⟩ +
    pairClass R (n := 3) ⟨(1, 2), by decide⟩ * pairClass R ⟨(0, 2), by decide⟩ +
      pairClass R (n := 3) ⟨(0, 2), by decide⟩ * pairClass R ⟨(0, 1), by decide⟩ = 0 :=
  pairClass_relation R _ _

/-- **The cohomology of the space of three different points in the plane** over a commutative ring:
the groups in the degrees `0`, `1`, `2` are free of the ranks `1`, `3`, `2`. -/
theorem finrank_cohomologyGroup_orderedConfiguration_three [Nontrivial R] :
    finrank R (CohomologyGroup R (TopCat.of (InverseBundle.OrderedConfiguration ℂ 3)) 0) = 1 ∧
      finrank R (CohomologyGroup R (TopCat.of (InverseBundle.OrderedConfiguration ℂ 3)) 1) = 3 ∧
      finrank R (CohomologyGroup R (TopCat.of (InverseBundle.OrderedConfiguration ℂ 3)) 2) = 2 := by
  have h0 := finrank_cohomologyGroup_orderedConfiguration R 3 (i := 0) (j := 3) rfl
  have h1 := finrank_cohomologyGroup_orderedConfiguration R 3 (i := 1) (j := 2) rfl
  have h2 := finrank_cohomologyGroup_orderedConfiguration R 3 (i := 2) (j := 1) rfl
  have hb := bettiNumber_braidArrangement_three ℚ
  have g0 := bettiNumber_braidArrangement_eq_coeff ℚ (i := 0) (j := 3) (d := 3) rfl
  have g1 := bettiNumber_braidArrangement_eq_coeff ℚ (i := 1) (j := 2) (d := 3) rfl
  have g2 := bettiNumber_braidArrangement_eq_coeff ℚ (i := 2) (j := 1) (d := 3) rfl
  rw [← g0, hb.1] at h0
  rw [← g1, hb.2.1] at h1
  rw [← g2, hb.2.2] at h2
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Four lines through the origin of the plane `ℂ²`, any two of them different: the cohomology of
the complement has the ranks `4` and `3` in the degrees `1` and `2`. -/
example [Nontrivial R] {l : Fin 4 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ} (hl : IsGenericFamily l) :
    finrank R (CohomologyGroup R
      (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) 1) = 4 ∧
    finrank R (CohomologyGroup R
      (TopCat.of (arrangementComplement fun i => LinearMap.ker (l i))) 2) = 3 := by
  have h : finrank ℂ (Fin 2 → ℂ) = 2 := finrank_fin_fun ℂ
  rw [finrank_cohomologyGroup_generic_of_lt hl R (by rw [h]; decide),
    finrank_cohomologyGroup_generic hl R (r := 1) h, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

end TopComb.OrlikSolomon
