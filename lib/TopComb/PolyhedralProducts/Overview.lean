module

public import TopComb.PolyhedralProducts.ConeJoin
public import TopComb.PolyhedralProducts.DavisJanuszkiewicz
public import TopComb.PolyhedralProducts.EulerCharacteristic
public import TopComb.PolyhedralProducts.HomotopyInvariance
public import TopComb.PolyhedralProducts.IntegralSplitting

/-!
# Polyhedral products and moment-angle complexes

Let `K` be a simplicial complex on a set `ι` and let `(X i, A i)` be pairs of spaces. The polyhedral
product `(X, A)^K` (`polyhedralProduct K A`) is the space of the points `x` of `∏ X i` such that the
set of the `i` with `x i ∉ A i` is a face of `K` or empty. All names below are in the namespace
`TopComb.PolyhedralProducts`.

## Constructions

* Functoriality in the pairs and in `K`: `map`, `map_comp`, `polyhedralProduct_mono`.
* Homotopy invariance: `homotopyEquivOfPairs` for homotopy equivalences of pairs, and
  `exists_homotopyEquiv_map` for closed cofibrations.
* Joins of complexes give products: `joinHomeomorph`. Full subcomplexes give retracts:
  `restrictMap_extendMap`.
* The boundary of the simplex: `(CX, X)^{∂Δ}` is the join of the `X i` (`coneBoundaryHomeomorph`).
  The cones and the join have the Milnor topology, the coarsest one with continuous coordinates; for
  nonempty compact Hausdorff spaces this is the quotient topology.

## Moment-angle complexes

* `momentAngleComplex K`, `Z_K = (D², S¹)^K`, with the action of the torus, and
  `realMomentAngleComplex K`, `(D¹, S⁰)^K`, with the action of `{1, -1}^ι`.
* The complements of the coordinate subspaces of the nonfaces in `ℂ^ι` and `ℝ^ι` are equivariantly
  homotopy equivalent to them: `momentAngleComplementEquiv`, `realMomentAngleComplementEquiv`.
* The boundary of the simplex with `n` vertices gives the sphere `S^{2n-1}`
  (`momentAngleBoundaryHomeomorph`), the square gives `S³ × S³` (`squareHomeomorph`).
* If the polyhedron of `K` is a sphere of dimension `d - 1`, then `Z_K` is a manifold of dimension
  `|ι| + d`, and the real moment-angle complex is a manifold of dimension `d`:
  `nonempty_chartedSpace_momentAngleComplex`, `nonempty_chartedSpace_realMomentAngleComplex`.

## Cohomology

* `Hⁱ(Z_K; R) ≅ ⨁_J H̃^{i - |J| - 1}(K_J; R)` for a principal ideal domain `R`:
  `nonempty_momentAngleComplex_cohomology_equiv`; for spheres and balls of other dimensions
  `nonempty_diskSphereProduct_cohomology_equiv`. Over a field, the same formula in terms of
  dimensions is `bettiNumber_momentAngleComplex`.
* The sum of the Betti numbers of `Z_K` is the sum of the dimensions of the Koszul homology of the
  face ring: `sum_bettiNumber_momentAngleComplex`.
* The Euler characteristic of the real moment-angle complex:
  `singularEulerChar_realMomentAngleComplex`.
* The cohomology ring of the Davis–Januszkiewicz space `(ℂP^∞, *)^K` is the face ring of `K`, for
  every commutative ring of coefficients: `davisJanuszkiewiczRingEquiv`. The model of `ℂP^∞` is
  Milnor's classifying space of the circle. The general form for pointed spaces such that the
  product has a polynomial cohomology ring is `faceRingEquiv`.

In this section the set of vertices and the ring of coefficients are in `Type`, the universe of
singular cohomology.

The examples below are about the pentagon.
-/

public section

open Metric TopComb.Smith

namespace TopComb.PolyhedralProducts

/-- The real moment-angle complex of the pentagon is a closed surface with the Euler characteristic
`-8`, that of the orientable surface of genus five. -/
example : CompactSpace (realMomentAngleComplex (polygon 2)) ∧
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (realMomentAngleComplex (polygon 2))) ∧
      singularEulerChar ℚ (realMomentAngleComplex (polygon 2)) = -8 := by
  refine ⟨?_, nonempty_chartedSpace_realMomentAngleComplex_polygon 2, ?_⟩
  · have : ProperSpace (Fin 5 → ℝ) := inferInstance
    refine isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded
      isClosed_diskSphereProduct (isBounded_iff_forall_norm_le.mpr ⟨1, fun z hz => ?_⟩))
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (mem_diskSphereProduct.mp hz).1
  · rw [singularEulerChar_realMomentAngleComplex_polygon]
    norm_num

/-- The moment-angle complex of the pentagon is a manifold of dimension seven. -/
example : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 7)) (momentAngleComplex (polygon 2))) :=
  nonempty_chartedSpace_momentAngleComplex_polygon 2

/-- The integral cohomology ring of the Davis–Januszkiewicz space of the pentagon is the integral
face ring of the pentagon. -/
example : Nonempty ((polygon 2).StanleyReisnerRing ℤ ≃ₐ[ℤ]
    CohomologyRing ℤ (TopCat.of (davisJanuszkiewiczSpace (polygon 2)))) :=
  ⟨davisJanuszkiewiczRingEquiv _ ℤ⟩

end TopComb.PolyhedralProducts
