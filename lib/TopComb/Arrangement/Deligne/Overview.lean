module

public import TopComb.Arrangement.Deligne.NormalForm
public import TopComb.Arrangement.Deligne.PureBraidGroup
public import TopComb.Arrangement.Deligne.ReflectionGroup

/-!
# Simplicial arrangements and Deligne's theorem: an overview

A central arrangement of hyperplanes in a real vector space is given by linear forms `l i`. It is
*simplicial* if every region is a simplicial cone, that is, if the forms of the walls of every
region are linearly independent. P. Deligne proved that the complement of the complexification of a
finite simplicial arrangement is aspherical. This module imports the main results.

## Simplicial arrangements

* `AffineArrangement.IsSimplicial` is the definition, and `AffineArrangement.Region l` is the set of
  the regions with the metric that counts the separating hyperplanes.
* Examples: linearly independent forms (`AffineArrangement.isSimplicial_of_linearIndependent`),
  forms on a space of dimension at most two (`AffineArrangement.isSimplicial_of_finrank_le_two`),
  the braid arrangement (`AffineArrangement.isSimplicial_pairForm_braidPairs`) and the arrangements
  of all finite reflection groups (`AffineArrangement.isSimplicial_reflectionGroup`).
* Localizations and restrictions to flats are simplicial
  (`AffineArrangement.IsSimplicial.localization`, `AffineArrangement.IsSimplicial.restrict`).

## Galleries

* `Gallery.Positive R` is the category of positive galleries of a set `R` with a metric `d` in the
  natural numbers, and `Gallery.Gal R` is the groupoid of galleries. The theorems need two
  properties of the metric: local joins (`Gallery.HasLocalJoins`) and an antipodal map
  (`Gallery.HasAntipode`). The regions of a simplicial arrangement and the chambers of a finite
  Coxeter group have both.
* Positive galleries can be cancelled on both sides (`Gallery.cancel_right`, `Gallery.cancel_left`),
  the category embeds in the groupoid (`Gallery.gmk_injective`), and every morphism of the groupoid
  is a quotient of positive galleries (`Gallery.exists_comp_eq_gmk`).
* The regions, the positive galleries and the morphisms of the groupoid with a fixed source form
  lattices (`Gallery.BasedAt.instLattice`, `Gallery.PosFrom.instLattice`,
  `Gallery.GalFrom.instLattice`). For the regions this is a theorem of A. Björner, P. Edelman and
  G. M. Ziegler.
* `Gallery.existsUnique_isNormal`: the greedy normal form of a positive gallery. For a finite set
  with decidable equality it decides the equality of positive galleries.
* The vertex groups of the groupoid are torsion-free (`Gallery.isMulTorsionFree_vertexGroup`).

## Deligne's theorem

* `AffineArrangement.IsSimplicial.isAspherical` and
  `AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne`: the complement of the
  complexification of a finite simplicial arrangement is a space of type `K(π, 1)`, where `π` is a
  vertex group of the groupoid of galleries. The version in `ℂ ^ κ` is
  `AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne_complexify`.
* `isEilenbergMacLaneSpaceOne_of_contractible_arrowPoset`: the general method. A functor from a
  poset to a groupoid defines a covering of the order complex.

## Artin groups

* `Gallery.Chambers.pureArtinEquiv`: for every Coxeter system the kernel of the homomorphism from
  the Artin group to the Coxeter group is a vertex group of the groupoid of galleries.
* For finite Coxeter groups the positive words embed in the Artin group
  (`Gallery.Chambers.prod_gen_eq_iff_braidEquivalent`), and the Artin group is torsion-free
  (`Gallery.Chambers.isMulTorsionFree_artinGroup`).
* `AffineArrangement.IsRootFamily.coxeterSystem`: finite reflection groups are Coxeter groups.
* `AffineArrangement.IsRootFamily.isEilenbergMacLaneSpaceOne_ker_toCoxeterGroup`: the complement of
  the complexified arrangement of a finite reflection group is a `K(π, 1)` for the pure Artin group.

## Configuration spaces of the plane

* `AffineArrangement.isAspherical_orderedConfiguration`,
  `AffineArrangement.isAspherical_unorderedConfiguration`: the configuration spaces of the plane are
  aspherical.
* `AffineArrangement.isEilenbergMacLaneSpaceOne_pureSubgroup`: the fundamental group of the space of
  the ordered configurations is the pure braid group.
* `AffineArrangement.isMulTorsionFree_braidGroup`: the braid groups are torsion-free.

## An example

Three lines through a point divide the plane into six regions, which are numbered by `0, …, 5` in
cyclic order. The distance is the one in the hexagon. The two galleries `0, 1, 2, 3` and
`0, 5, 4, 3` from a region to the opposite one are minimal, so their classes are equal. A gallery
that crosses a line and returns is different from the one that crosses another line and returns.
The normal form of `0, 1, 2, 3, 2` is `0, 3, 2`: a half turn, followed by a step.
-/

@[expose] public section

namespace TopComb.Gallery.HexagonExample

/-- The distance in the hexagon. -/
def hexagonDist (a b : Fin 6) : ℕ := min (a - b : Fin 6).val (b - a : Fin 6).val

/-- The regions of three lines in the plane as a metric space. -/
@[instance_reducible] def hexagonMetric : GalleryMetric (Fin 6) where
  d := hexagonDist
  d_self := by decide
  eq_of_d_eq_zero := by decide
  d_comm := by decide
  d_triangle := by decide

attribute [local instance] hexagonMetric

/-- The opposite region. -/
@[instance_reducible] def hexagonAntipode : HasAntipode (Fin 6) where
  opp C := C + 3
  d_opp := by decide
  btw_opp := by decide

attribute [local instance] hexagonAntipode

theorem hexagonDist_of_adj : ∀ a b : Fin 6, Adj a b → hexagonDist a b = 1 := by
  change ∀ a b : Fin 6, (a ≠ b ∧ ∀ E, hexagonDist a E + hexagonDist E b = hexagonDist a b →
    E = a ∨ E = b) → _
  decide

set_option maxRecDepth 100000 in
private theorem exists_join_hexagon : ∀ F X Y Z : Fin 6, hexagonDist X F = 1 →
    hexagonDist Y F = 1 → Btw Z X F → Btw Z Y F →
      ∃ H, Btw Z H F ∧ Btw H X F ∧ Btw H Y F ∧ ∀ W, Btw X F W → Btw Y F W → Btw H F W := by
  decide

theorem hasLocalJoins_hexagon : HasLocalJoins (Fin 6) where
  exists_join h1 h2 :=
    exists_join_hexagon _ _ _ _ (hexagonDist_of_adj _ _ h1) (hexagonDist_of_adj _ _ h2)

attribute [local instance] hasLocalJoins_hexagon

/-- The two minimal galleries to the opposite region, continued by a step, are equal. -/
example : evalList (0 : Fin 6) [1, 2, 3, 2] = evalList 0 [5, 4, 3, 2] := by decide

/-- To cross a line and to return is different for different lines. -/
example : evalList (0 : Fin 6) [1, 0] ≠ evalList 0 [5, 0] := by decide

/-- The normal form is a half turn, followed by a step. -/
example : normalize (0 : Fin 6) [1, 2, 3, 2] = [3, 2] := by decide

end TopComb.Gallery.HexagonExample

namespace TopComb.AffineArrangement

/-- The fundamental group of the space of three different points in the plane is the pure braid
group with three strands, and the braid group with three strands is torsion-free. -/
example (z : InverseBundle.OrderedConfiguration ℂ 3) :
    Nonempty (FundamentalGroup (InverseBundle.OrderedConfiguration ℂ 3) z ≃*
      TauCeti.BraidGroup.pureSubgroup 3) ∧ IsMulTorsionFree (TauCeti.BraidGroup 3) :=
  ⟨nonempty_fundamentalGroup_mulEquiv_pureSubgroup z, isMulTorsionFree_braidGroup⟩

end TopComb.AffineArrangement
