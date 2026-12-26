module

public import TopComb.MomentAngleRing.Criterion
public import TopComb.MomentAngleRing.DavisCovering
public import TopComb.MomentAngleRing.ReducedProducts
public import TopComb.MomentAngleRing.SphericalCosets
public import TopComb.MomentAngleRing.TensorProducts

/-!
# The cohomology ring of moment-angle complexes, and flag complexes

Let `K` be a simplicial complex on a finite set `ι`, let `Z_K` be its moment-angle complex
(`momentAngleComplex K`), and let `ℝZ_K` be the real one (`realMomentAngleComplex K`). For a set `J`
of vertices, `K_J` is the full subcomplex (`fullSubcomplexOn K J`). The names below are in the
namespace `TopComb.MomentAngleRing`. The basic properties of moment-angle complexes are in
`TopComb.PolyhedralProducts.Overview`.

## The additive structure, for every commutative ring of coefficients

* The replacement of coordinates by the base point grades the cohomology ring of `Z_K` and of `ℝZ_K`
  by the sets `J ⊆ ι`: `cohomologyPart`, `isInternal_cohomologyPart`.
* The part for `J` in the degree `j + |J|` for `Z_K`, and in the degree `j` for `ℝZ_K`, is the
  reduced cohomology of the polyhedron of `K_J` in the degree `j - 1`, naturally in `K`:
  `momentAnglePartEquiv`, `realMomentAnglePartEquiv`, `momentAnglePartEquiv_restrictPart`,
  `realMomentAnglePartEquiv_restrictPart`. The sums over `J` are
  `nonempty_momentAngleComplex_splitting` and `nonempty_realMomentAngleComplex_splitting`.
  The reduced cohomology in degree `j - 1` is `AugmentedCohomology`, with the convention that the
  empty complex has the ring of coefficients in degree `-1`.

## The multiplication

* The product of the parts for `I` and `J` lies in the part for `I ∪ J` (`mul_mem_cohomologyPart`),
  and it vanishes if `I` and `J` are not disjoint: `mul_eq_zero_of_not_disjoint`.
* For disjoint sets the product is a bilinear map of reduced cohomology groups
  (`reducedProduct`, `cohomologyOf_mul_cohomologyOf_eq`). It is natural in `K`
  (`augmentedMap_reducedProduct`), and it is the product for the join of `K_I` and `K_J` followed by
  the restriction to `K_{I ∪ J}`: `reducedProduct_eq_partialJoin`.
* Over a field, the product for the join is an isomorphism on the tensor product
  (`joinTensorEquiv`, `ringPull_joinTensorEquiv`), and the products of the parts for disjoint `I`
  and `J` vanish if and only if the restriction from the join to `K_{I ∪ J}` is zero:
  `cohomologyPart_mul_eq_bot_iff`. All products of classes of positive degree vanish if and only if
  this holds for all nonempty disjoint `I` and `J`: `forall_mul_eq_zero_iff`.

## Examples

* For the boundary of a polygon with at least four vertices there are classes of the degrees `3` and
  `m + 2` with a nonzero product, over every field: `exists_mul_ne_zero_polygon`.
* The products of classes of positive degree vanish for the skeleta of a simplex, over every
  principal ideal domain: `mul_eq_zero_skeleton_top`, and more generally
  `mul_eq_zero_of_concentrated`.

## Flag complexes

* If `K` is a flag complex, then the higher homotopy groups of `ℝZ_K` vanish and its fundamental
  group is torsion-free: `subsingleton_homotopyGroup_realMomentAngleComplex`,
  `eq_one_of_isOfFinOrder_realMomentAngleComplex`. So `ℝZ_K` is aspherical if it is path-connected:
  `isAspherical_realMomentAngleComplex`.
* Let `K` be a flag complex in which every element of `ι` is a vertex. By
  `commutingComplex_edgeMatrix` it is the complex of commuting reflections of a right-angled Coxeter
  group. The space `ℝZ_K` is an Eilenberg–Mac Lane space for the commutator subgroup of this group:
  `isEilenbergMacLaneSpaceOne_commutator`, `nonempty_fundamentalGroup_equiv_commutator`. The
  covering space is the Davis complex (`isQuotientCoveringMap_davis`), whose cells are the spherical
  cosets of the Coxeter group: `davisCellOrderIso`.
* The commutator subgroup of a finitely generated right-angled Coxeter group has finite index and is
  torsion-free: `finiteIndex_and_torsionFree_commutator`.

In the sections on cohomology, the set of vertices and the ring of coefficients are in `Type`, the
universe of singular cohomology. The examples below are about the triangle, the square and the
pentagon.
-/

public section

open CategoryTheory TauCeti TopComb.PolyhedralProducts

namespace TopComb.MomentAngleRing

/-- For the square, the moment-angle complex `S³ × S³` has two classes of degree `3` with a nonzero
product, over every field. -/
example (F : Type) [Field F] :
    ∃ y z : CohomologyGroup F (TopCat.of (momentAngleComplex (polygon 1))) 3,
      cohomologyOf 3 y * cohomologyOf 3 z ≠ 0 :=
  exists_mul_ne_zero_polygon F one_pos

/-- For the pentagon, there are classes of the degrees `3` and `4` with a nonzero product. -/
example (F : Type) [Field F] :
    ∃ (y : CohomologyGroup F (TopCat.of (momentAngleComplex (polygon 2))) 3)
      (z : CohomologyGroup F (TopCat.of (momentAngleComplex (polygon 2))) 4),
        cohomologyOf 3 y * cohomologyOf 4 z ≠ 0 :=
  exists_mul_ne_zero_polygon F two_pos

/-- For the triangle, the products of integral classes of positive degree vanish. -/
example {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (y : CohomologyGroup ℤ (TopCat.of (momentAngleComplex (polygon 0))) p)
    (z : CohomologyGroup ℤ (TopCat.of (momentAngleComplex (polygon 0))) q) :
    cohomologyOf p y * cohomologyOf q z = 0 :=
  mul_eq_zero_triangle hp hq y z

/-- The real moment-angle complex of a polygon with at least four vertices is aspherical, and its
fundamental group is torsion-free. For the pentagon it is a closed surface with the Euler
characteristic `-8`. -/
example {m : ℕ} (hm : 0 < m) (z : realMomentAngleComplex (polygon m)) :
    IsAspherical (realMomentAngleComplex (polygon m)) z ∧
      ∀ g : FundamentalGroup (realMomentAngleComplex (polygon m)) z, IsOfFinOrder g → g = 1 :=
  have := pathConnectedSpace_realMomentAngleComplex (K := polygon m) singleton_mem_polygon
  ⟨isAspherical_realMomentAngleComplex (isFlag_polygon hm) z,
    fun _ => eq_one_of_isOfFinOrder_realMomentAngleComplex (isFlag_polygon hm)⟩

end TopComb.MomentAngleRing
