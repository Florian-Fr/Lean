module

public import TopComb.Arrangement.Poincare.ComplexComplement
public import TopComb.Arrangement.Salvetti.Complex
public import TopComb.Arrangement.Salvetti.Configuration
public import TopComb.Arrangement.Salvetti.OrientedMatroid
public import TopComb.Arrangement.Salvetti.SphereCells
public import TopComb.Arrangement.Zaslavsky.GeneralPosition
public import TopComb.Arrangement.Zaslavsky.Graphic
public import TopComb.Arrangement.Zaslavsky.Topology

/-!
# Hyperplane arrangements: an overview

A finite hyperplane arrangement is given by a family of affine forms `f : ι → V →ᵃ[K] K`; the
hyperplanes are the sets of zeros. A central arrangement is given by linear forms `l i`, with
`AffineArrangement.centralForms l` as the affine forms. This module imports the main results.

## Counting faces and regions

* `AffineArrangement.charPoly f` is the characteristic polynomial. It satisfies the
  deletion–restriction recursion `AffineArrangement.charPolyOn_insert`. If no form is identically
  zero, it is the sum of `μ(⊥, X) t ^ dim X` over the intersection poset
  (`AffineArrangement.charPoly_eq_sum_mu`).
* `AffineArrangement.faces f` and `AffineArrangement.regions f` are the sets of the sign vectors of
  all points, and of the points on no hyperplane. For arrangements in `ℝ ^ n` the regions are the
  components of the complement (`AffineArrangement.bijective_regionOfComponent`).
* **Zaslavsky's theorem**: `AffineArrangement.ncard_regions_eq_natAbs` (the number of regions is
  `|χ(-1)|`), `AffineArrangement.ncard_boundedRegions_eq_natAbs` (the number of relatively bounded
  regions is `|χ(1)|`) and `AffineArrangement.ncard_faces_dim` (the number of faces of every
  dimension).
* Examples: `AffineArrangement.IsGeneralPosition.ncard_regions`,
  `AffineArrangement.ncard_regions_braidForm`, and `AffineArrangement.eval_charPoly_graphForm`, the
  chromatic polynomial of a graph.

## The poset of the faces

* `AffineArrangement.Face f` is the poset of the faces. Its order complex is contractible
  (`AffineArrangement.contractibleSpace_orderComplex_face`), and the order complex of an upper set
  of faces is homotopy equivalent to the union of these faces
  (`AffineArrangement.nonempty_homotopyEquiv_of_isUpperSet`).
* For an essential central arrangement the faces give a regular cell decomposition of the unit
  sphere: `AffineArrangement.exists_homeomorph_sphere` and
  `AffineArrangement.exists_homeomorph_closedCell`.
* `AffineArrangement.faceOrderIsoCovector`: the faces of a central arrangement are the covectors of
  the oriented matroid of the forms.

## The complement of the complexification

* `AffineArrangement.nonempty_homotopyEquiv_salvettiPoset`: **Salvetti's theorem**, for affine
  arrangements, and `AffineArrangement.nonempty_homotopyEquiv_salvettiPoset_complexify` in `ℂ ^ κ`.
* `AffineArrangement.nonempty_homotopyEquiv_leadingStratum`: the theorem of A. Björner and
  G. M. Ziegler for the complement of an arrangement of affine subspaces.
* `nonempty_homotopyEquiv_configurationCell_euclidean`,
  `nonempty_homotopyEquiv_configurationCell_complex`: finite models of the ordered configuration
  spaces of `ℝ ^ d` and of the plane.
* `AffineArrangement.bettiNumber_eq_coeff_charPoly`: the Betti numbers of the complement of a
  central arrangement of complex hyperplanes, given by nonzero linear forms, are the absolute values
  of the coefficients of the characteristic polynomial. In this theorem the index set, the vector
  space and the field of coefficients are in `Type`, the universe of singular homology.

## An example

For three points the characteristic polynomial of the braid arrangement is
`t (t - 1) (t - 2) = t ^ 3 - 3 t ^ 2 + 2 t`. The real arrangement has `6 = 1 + 3 + 2` regions, and
the space of three different points in the plane has the Betti numbers `1`, `3`, `2`.
-/

@[expose] public section

open Polynomial TauCeti
open scoped ContinuousMap

namespace TopComb

/-- Four planes in general position divide the space into `15` regions, and one of these regions is
bounded. -/
example {f : Fin 4 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hf : AffineArrangement.IsGeneralPosition f) :
    (AffineArrangement.regions f).ncard = 15 ∧
      (AffineArrangement.boundedRegions f).ncard = 1 := by
  rw [hf.ncard_regions, hf.ncard_boundedRegions, Module.finrank_fin_fun, Fintype.card_fin]
  decide

/-- The real braid arrangement for three points has `6` regions. -/
example : (AffineArrangement.regions
    (AffineArrangement.pairForm ℝ (AffineArrangement.braidPairs (Fin 3)))).ncard = 6 := by
  rw [AffineArrangement.ncard_regions_braidForm]
  rfl

/-- The coefficients of `t (t - 1) (t - 2)`. -/
theorem descPochhammer_three : descPochhammer ℤ 3 =
    Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
  rw [descPochhammer_succ_right, descPochhammer_succ_right, descPochhammer_one]
  push_cast
  ring

/-- **The Betti numbers of the space of three different points in the plane** are `1`, `3` and `2`.
-/
theorem bettiNumber_braidArrangement_three (F : Type) [Field F] :
    bettiNumber F (arrangementComplement (braidArrangement ℂ (Fin 3))) 0 = 1 ∧
      bettiNumber F (arrangementComplement (braidArrangement ℂ (Fin 3))) 1 = 3 ∧
      bettiNumber F (arrangementComplement (braidArrangement ℂ (Fin 3))) 2 = 2 := by
  have h0 := bettiNumber_braidArrangement_eq_coeff F (i := 0) (j := 3) (d := 3) rfl
  have h1 := bettiNumber_braidArrangement_eq_coeff F (i := 1) (j := 2) (d := 3) rfl
  have h2 := bettiNumber_braidArrangement_eq_coeff F (i := 2) (j := 1) (d := 3) rfl
  have h : (3 : ℤ[X]) = C 3 ∧ (2 : ℤ[X]) = C 2 := ⟨rfl, rfl⟩
  rw [descPochhammer_three, h.1, h.2] at h0 h1 h2
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The space of three different points in the plane is homotopy equivalent to a finite simplicial
complex: the order complex of the pairs of an ordered partition of `{0, 1, 2}` and a linear order
that refines it. -/
example : Nonempty ((AbstractSimplicialComplex.orderComplex
    (ConfigurationCell (Fin 2) (Fin 3))).Realization ≃ₕ
      {z : Fin 3 → ℂ // Function.Injective z}) :=
  nonempty_homotopyEquiv_configurationCell_complex

end TopComb
