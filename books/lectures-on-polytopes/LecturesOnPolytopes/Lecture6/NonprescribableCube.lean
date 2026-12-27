module

public import TopComb.Polytopes.PrescribedVertexFigure
public import TopComb.Polytopes.SquarePyramidDiagrams

/-!
# Lecture 6: a cube that cannot be prescribed as a facet

G. M. Ziegler, *Lectures on Polytopes*, Example 6.22, pp. 173–175.

The polytope `P` is the prism `TopComb.Polytopes.squarePyramidPrism` over a square pyramid, and its
facet is a cube. In every polytope that is combinatorially equivalent to `P` the lines of four edges
of this facet have a common point or are parallel. The polytope `TopComb.Polytopes.skewCube` is
combinatorially a cube without this property.

The polar polytope is the bipyramid `TopComb.Polytopes.pyramidBipyramid` over a square pyramid. Its
vertices have the numbers `0, …, 6` instead of `1, …, 7`. In the vertex figures at the vertex `4`
four vertices lie in a plane. The polytope `TopComb.Polytopes.skewOctahedron` is combinatorially an
octahedron without this property.
-/

@[expose] public section

open Set Convex TopComb TopComb.Polytope TopComb.OrientedMatroid TopComb.Polytopes

namespace LecturesOnPolytopes

/-- **Example 6.22** (p. 174). There is a polytope of dimension four with seven facets for which the
shape of a facet `F` cannot be prescribed: there is a polytope `H` that is combinatorially
equivalent to `F` and to the cube such that in no polytope `P'` with an isomorphism `e` of the face
lattices the facet `e F` is the image of `H` under an admissible projective map that is injective on
`H`. -/
theorem example_6_22 :
    ∃ (P : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (F : FaceLattice P)
      (H : Set (EuclideanSpace ℝ (Fin 3))),
      IsPolytope P ∧ affineDim P = 4 ∧ {G | IsFacet P G}.ncard = 7 ∧ IsFacet P F.1 ∧
      IsPolytope H ∧ Nonempty (FaceLattice F.1 ≃o FaceLattice H) ∧
      Nonempty (FaceLattice regularCube ≃o FaceLattice H) ∧
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (P' : Set E),
        IsPolytope P' → ∀ (e : FaceLattice P ≃o FaceLattice P')
          (T : EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E × ℝ), H ⊆ projectiveDomain T →
            InjOn (projectiveMap T) H → projectiveMap T '' H ≠ (e F).1 :=
  ⟨squarePyramidPrism, squarePyramidPrismCube, skewCube, isPolytope_squarePyramidPrism,
    affineDim_squarePyramidPrism, squarePyramidPrism_numbers.2.1, isFacet_squarePyramidPrismCube,
    isPolytope_skewCube, nonempty_orderIso_cube_skewCube, nonempty_orderIso_regularCube_skewCube,
    fun _ _ _ _ _ hP' e _ hT hinj => image_projectiveMap_skewCube_ne hP' e hT hinj⟩

/-- **Example 6.22** for affine maps: the facet is not affinely isomorphic to the skew cube. -/
theorem example_6_22_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P' : Set E} (hP' : IsPolytope P')
    (e : FaceLattice squarePyramidPrism ≃o FaceLattice P')
    {f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] E} (hf : InjOn f skewCube) :
    f '' skewCube ≠ (e squarePyramidPrismCube).1 :=
  image_affineMap_skewCube_ne hP' e hf

/-- **The square pyramid is isomorphic to its polar** (p. 174), as a statement about face
lattices. -/
theorem page_174_self_polar : IsCombinatoriallyPolar squarePyramid squarePyramid :=
  isCombinatoriallyPolar_squarePyramid

/-- **The polar polytope** (p. 174). The seven printed points are the vertices of a bipyramid over a
square pyramid. This polytope has dimension four and seven vertices and is combinatorially polar to
the prism over a square pyramid. -/
theorem page_174_bipyramid :
    ConvexIndependent ℝ pyramidBipyramidPoints ∧
      convexHull ℝ (range pyramidBipyramidPoints) = pyramidBipyramid ∧
      IsBipyramidPair (pyramidEmbedding '' squarePyramid) (pyramidBipyramidPoints 5)
        (pyramidBipyramidPoints 6) ∧
      pyramidBipyramid = bipyramid (pyramidEmbedding '' squarePyramid) (pyramidBipyramidPoints 5)
        (pyramidBipyramidPoints 6) ∧
      affineDim pyramidBipyramid = 4 ∧ (pyramidBipyramid.extremePoints ℝ).ncard = 7 ∧
      IsCombinatoriallyPolar pyramidBipyramid squarePyramidPrism :=
  ⟨convexIndependent_pyramidBipyramid, rfl, isBipyramidPair_pyramidBipyramid, pyramidBipyramid_eq,
    pyramidBipyramid_numbers⟩

/-- **The Gale diagram** (p. 174). The printed vectors are a Gale diagram of the seven points. -/
theorem example_6_22_gale : IsGaleDiagram pyramidBipyramidPoints pyramidBipyramidGale :=
  isGaleDiagram_pyramidBipyramid

/-- **The Gale diagrams of the vertex figures** (p. 174). Let the points `y` be combinatorially
equivalent to the seven points. In each Gale diagram of `y`, and in each Gale diagram of a vertex
figure at the vertex `4`, the vectors of the vertices `5` and `6` have the same direction, so the
two points of the affine diagram coincide. An octahedron with labelled vertices without this
property is not the vertex figure. -/
theorem example_6_22_vertex_figure_gale {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W] {y : Fin 7 → E}
    (h : LabelledEquivalent pyramidBipyramidPoints y) :
    (∀ g : Fin 7 → W, IsGaleDiagram y g → ∃ r : ℝ, 0 < r ∧ g 6 = r • g 5) ∧
      ∀ (l : E →ᵃ[ℝ] ℝ) (c : ℝ), c < l (y 4) → (∀ j, j ≠ 4 → l (y j) < c) →
        ∀ g : ↥({4}ᶜ : Set (Fin 7)) → W, IsGaleDiagram (vertexFigurePoint y 4 l c) g →
          ∃ r : ℝ, 0 < r ∧ g ⟨6, by simp⟩ = r • g ⟨5, by simp⟩ :=
  ⟨fun _ hg => exists_pos_smul_of_labelledEquivalent h hg, fun _ _ h0 hj _ hg =>
    exists_pos_smul_vertexFigurePoint h0 hj h hg⟩

/-- **The vertex figure cannot be prescribed** (pp. 174–175). Let `P'` be a polytope that is
combinatorially equivalent to the bipyramid, and let `v` be the vertex that corresponds to the apex
of the square pyramid. Every vertex figure at `v` is combinatorially equivalent to the skew
octahedron, but it is not the image of the skew octahedron under an admissible projective map that
is injective on it. The statement does not depend on a labelling of the octahedron. -/
theorem example_6_22_vertex_figure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P' : Set E} (hP' : IsPolytope P')
    (e : FaceLattice pyramidBipyramid ≃o FaceLattice P') {v : E} {Q : Set E}
    (hv : (e pyramidBipyramidApex).1 = {v}) (hQ : IsVertexFigure P' v Q) :
    Nonempty (FaceLattice Q ≃o FaceLattice skewOctahedron) ∧
      ∀ T : EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E × ℝ, skewOctahedron ⊆ projectiveDomain T →
        InjOn (projectiveMap T) skewOctahedron → projectiveMap T '' skewOctahedron ≠ Q :=
  ⟨nonempty_orderIso_vertexFigure hP' e hv hQ, fun _ hT hinj =>
    image_projectiveMap_skewOctahedron_ne hP' e hv hQ hT hinj⟩

end LecturesOnPolytopes
