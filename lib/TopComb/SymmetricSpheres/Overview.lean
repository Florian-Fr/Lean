module

public import TopComb.PolyhedralProducts.EulerCharacteristic
public import TopComb.SymmetricSpheres.Involutions

/-!
# Face numbers of centrally symmetric spheres: overview

This is the entry module of the folder `TopComb.SymmetricSpheres`. Let `K` be a triangulation of the
sphere of dimension `d`, let `D = d + 1`, and let `s` be an involution of the vertices that maps
faces to faces. It is *separated* if no vertex is joined or equal to both a vertex `v` and its image
`s v` (`TopComb.SymmetricSpheres.IsSeparatedInvolution`). Then the quotient `K/s` is a simplicial
complex, and the g-theorem for homology manifolds in characteristic two applies to it.

## The main theorems

* `TopComb.SymmetricSpheres.exists_map_link_quotient_eq`,
  `TopComb.SymmetricSpheres.isHomologyManifold_quotient`: the links of the quotient of a complex by
  a free action with Bredon's edge condition; the quotient of a homology manifold is one.
* `TopComb.SymmetricSpheres.card_mul_hNumber_quotient`: the `h`-numbers of the quotient.
* `TopComb.SymmetricSpheres.finrank_homologyOfCard_quotient`: the Betti numbers of the quotient of a
  homology sphere by a free action of a group of prime order.
* `TopComb.SymmetricSpheres.two_mul_novikSwartzNumber_quotient`: `2 h''_i(K/s) = h_i(K) - binom D i`
  for `1 ≤ i ≤ d`.
* `TopComb.SymmetricSpheres.choose_sub_choose_le_of_homeomorph_sphere`,
  `TopComb.SymmetricSpheres.choose_sub_choose_le_boundaryComplex`: for spheres with a separated
  involution, and for the centrally symmetric simplicial polytopes of dimension `D` in which
  `v ↦ -v` is separated, `h_{i+1} - h_i ≥ binom D (i + 1) - binom D i` for `i + 1 ≤ D / 2`. The
  numbers `TopComb.SymmetricSpheres.exists_isMSequence_of_homeomorph_sphere` form an M-sequence.

R. P. Stanley (1987) proved the bounds for all centrally symmetric simplicial polytopes. Polytopes
with a vertex that is joined to two opposite vertices, for example the cross-polytopes, are not
covered by the theorems of this folder.

## An example

The rotation by four steps is a separated involution of the boundary of the octagon
(`isSeparatedInvolution_octagon`), and its `h`-numbers satisfy the bound.

## References

* R. P. Stanley, *On the number of faces of centrally-symmetric simplicial polytopes*, Graphs and
  Combinatorics 3 (1987), 55–66.
* I. Novik, E. Swartz, *Gorenstein rings through face rings of manifolds*, arXiv:0806.1017.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Chapter III.
-/

public section

open PreAbstractSimplicialComplex TopComb.PolyhedralProducts

namespace TopComb.SymmetricSpheres

/-- The rotation by four steps permutes the edges of the octagon. -/
theorem polygonEdge_add_four (j : Fin 8) :
    (polygonEdge 5 j).image (fun v => v + 4) = polygonEdge 5 (j + 4) := by
  revert j
  decide

/-- No vertex of the octagon is joined to two opposite vertices. -/
theorem separated_octagon (u v : Fin 8) (h : ∃ j, {u, v} ⊆ polygonEdge 5 j) :
    ¬ ∃ j, {u, v + 4} ⊆ polygonEdge 5 j := by
  revert u v
  decide

/-- The rotation by four steps is a separated involution of the boundary of the octagon. -/
theorem isSeparatedInvolution_octagon :
    IsSeparatedInvolution (polygon 5) (fun v : Fin 8 => v + 4) where
  apply_apply v _ := (by decide : ∀ v : Fin 8, v + 4 + 4 = v) v
  image_mem σ hσ := by
    obtain ⟨hne, j, hj⟩ := mem_polygon.mp hσ
    exact mem_polygon.mpr ⟨hne.image _, j + 4,
      (Finset.image_subset_image hj).trans (polygonEdge_add_four j).subset⟩
  notMem u v h h' := separated_octagon u v (mem_polygon.mp h).2 (mem_polygon.mp h').2

/-- The first bound for the octagon. -/
theorem one_le_hNumber_octagon :
    (1 : ℤ) ≤ (polygon 5).hNumber 2 1 - (polygon 5).hNumber 2 0 := by
  obtain ⟨e⟩ := FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere
    (isCombinatorialSphere_polygon 5)
  exact choose_sub_choose_le_of_homeomorph_sphere (d := 1) isSeparatedInvolution_octagon
    (Set.toFinite _) e (i := 0) (by omega)

end TopComb.SymmetricSpheres
