module

public import TopComb.Incidences.ErdosSzekeresExamples
public import TopComb.Incidences.KSets
public import TopComb.Incidences.SumProduct
public import TopComb.Incidences.SzemerediTrotter
public import TopComb.Incidences.UnitDistances

@[expose] public section

/-!
# Crossings and incidences in the plane

The number of crossings in a drawing of a graph with many edges is large. This gives bounds for the
incidences of points and lines, for the number of times that a distance occurs, for sums and
products of real numbers and for the number of `k`-sets. The modules in this directory prove these
theorems, and the theorem of Erdős and Szekeres on points in convex position.

## Statements

* `TopComb.Incidences.CrossingDrawing`: drawings of multigraphs in which edges may cross.
  `TopComb.Incidences.CrossingDrawing.crossingPairs` is the set of the unordered pairs of edges
  whose interiors have a common point. The drawings in the theorems are *proper*: edges with a
  common end do not cross. `TopComb.Incidences.segmentDrawing` is the drawing with straight edges,
  and `TopComb.Incidences.ncard_crossingPairs_affMap` compares the crossing pairs with those of
  affine maps of simplicial complexes in `TopComb.EmbeddedComplexes.crossingPairs`.
* `TopComb.Incidences.CrossingDrawing.card_pow_three_le`,
  `TopComb.Incidences.CrossingDrawing.card_pow_three_le_of_multiplicity`: **the crossing lemma** of
  M. Ajtai, V. Chvátal, M. Newborn, E. Szemerédi and F. T. Leighton: `cr ≥ e³ / (64 v²)` for a
  simple graph with `e ≥ 4 v` edges, and `cr ≥ e³ / (64 m v²)` for a multigraph with at most `m`
  parallel edges and `e ≥ 4 m v`.
* `TopComb.Incidences.szemeredi_trotter`: **the theorem of Szemerédi and Trotter**: `n` points and
  `m` lines in the plane have at most `2^(5/3) (n m)^(2/3) + 4 n + m` incidences;
  `TopComb.Incidences.card_richLines_le` and
  `TopComb.Incidences.card_le_of_forall_le_card_lines` bound the number of lines with at least `k`
  of the points, and the number of points on at least `k` of the lines.
  `TopComb.Incidences.card_incidences_curves_le` is the theorem for curves that meet at most once.
* `TopComb.Incidences.card_distPairs_le`: **unit distances** (J. Spencer, E. Szemerédi,
  W. T. Trotter), and `TopComb.Incidences.card_sub_one_le_card_distances_mul`: a lower bound of
  order `n^(2/3)` for the number of different distances.
* `TopComb.Incidences.card_pow_five_le`: **sums and products** (G. Elekes): one of `A + A` and `A *
  A` has at least a constant times `|A|^(5/4)` elements.
* `TopComb.Incidences.card_directedKEdges_le`, `TopComb.Incidences.card_kSets_le`: **the bound of
  Dey** of order `k^(1/3) n` for halving lines, `k`-edges and `k`-sets.
* `TopComb.Incidences.erdos_szekeres`: **the theorem of Erdős and Szekeres**: among
  `C(2 n - 4, n - 2) + 1` points in general position there are `n` points in convex position;
  `TopComb.Incidences.exists_card_eq_two_pow_forall_card_lt`: the example of `2^(n - 2)` points
  without `n` points in convex position.
* `TopComb.Incidences.exists_convexIndependent_five`,
  `TopComb.Incidences.exists_eight_points_no_five`: an example.

## References

* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. 6 (1997), 353–358.
* E. Szemerédi, W. T. Trotter, *Extremal problems in discrete geometry*, Combinatorica 3 (1983),
  381–392.
* T. K. Dey, *Improved bounds for planar k-sets and related problems*, Discrete Comput. Geom. 19
  (1998), 373–382.
* P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2 (1935), 463–470.
-/

open Finset

namespace TopComb.Incidences

/-- **Example.** Among `21` points in the plane, no three on a line, there are five points in convex
position. -/
theorem exists_convexIndependent_five (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hc : #X = 21) :
    ∃ Y ⊆ X, #Y = 5 ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) :=
  erdos_szekeres (by norm_num) X hX (by rw [hc]; decide)

/-- **Example.** Among eight points in the plane, no three on a line, there need not be five points
in convex position. -/
theorem exists_eight_points_no_five :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), #P = 8 ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
      ∀ Y ⊆ P, ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin 2)) → #Y < 5 :=
  exists_card_eq_two_pow_forall_card_lt (n := 5) (by norm_num)

end TopComb.Incidences
