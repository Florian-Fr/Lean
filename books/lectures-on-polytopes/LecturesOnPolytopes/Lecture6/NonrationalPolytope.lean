module

public import TopComb.Polytopes.IrrationalDiagrams

/-!
# Lecture 6: a polytope without rational coordinates

G. M. Ziegler, *Lectures on Polytopes*, Example 6.21, pp. 172–173.

The Gale diagram is `TopComb.Polytopes.perlesGale`, twelve vectors in `ℝ³` with coordinates in
`ℚ(√5)`; the corresponding points of the plane with signs are `TopComb.Polytopes.perlesPoint` and
`TopComb.Polytopes.perlesSign`. The first eight points are positive, the last four are negative; the
points `8`, `9`, `10` coincide with the points `5`, `6`, `7`. The numbers `0, …, 11` replace the
numbers `1, …, 12` of the book.
-/

@[expose] public section

open Set Convex TopComb TopComb.Polytope TopComb.OrientedMatroid TopComb.Polytopes
  TopComb.VectorConfiguration Module

namespace LecturesOnPolytopes

/-- **Example 6.21** (p. 172). There is a polytope of dimension eight with twelve vertices such that
no polytope with an isomorphic face lattice, in a space of any dimension, has rational
vertices. -/
theorem example_6_21 : ∃ P : Set (EuclideanSpace ℝ (Fin 8)), IsPolytope P ∧ affineDim P = 8 ∧
    (P.extremePoints ℝ).ncard = 12 ∧
      ∀ (n : ℕ) (P' : Set (EuclideanSpace ℝ (Fin n))), IsPolytope P' →
        Nonempty (FaceLattice P ≃o FaceLattice P') → ¬ HasRationalVertices P' := by
  obtain ⟨x, -, -, hg⟩ := exists_perles
  exact ⟨convexHull ℝ (range x), isPolytope_convexHull_range x, affineDim_perles hg,
    ncard_extremePoints_perles hg, fun _ _ hP' ⟨e⟩ => not_hasRationalVertices_of_orderIso hg hP' e⟩

/-- **Example 6.21, the field** (p. 172). Let `P` be a polytope with the Gale diagram. If a polytope
that is combinatorially equivalent to `P` has vertices with coordinates in a field `K` in the real
numbers, then `K` contains a square root of five. -/
theorem example_6_21_field {K E : Type*} [Field K] [Algebra K ℝ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : Fin 12 → E} (hg : IsGaleDiagram x perlesGale)
    {n : ℕ} {P' : Set (EuclideanSpace ℝ (Fin n))} (hP' : IsPolytope P')
    (e : FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice P')
    (hK : ∀ v ∈ P'.extremePoints ℝ, ∀ j, ∃ q : K, v j = algebraMap K ℝ q) :
    ∃ s : K, s ^ 2 = 5 :=
  exists_sq_eq_five_of_sq_add_eq_one (exists_sq_add_eq_one_of_coordinates hg hP' e hK)

/-- **Example 6.21, property 1** (p. 172). No twelve points of the plane with rational coordinates
coincide in the same pairs and are collinear in the same triples as the points of the diagram. The
same holds for each field that does not contain a square root of five. -/
theorem example_6_21_property_1 :
    (¬ ∃ p : Fin 12 → Fin 2 → ℚ, (∀ i j, p i = p j ↔ perlesPoint i = perlesPoint j) ∧
      ∀ i j l, Collinear ℚ {p i, p j, p l} ↔
        Collinear ℝ {perlesPoint i, perlesPoint j, perlesPoint l}) ∧
      ∀ (K : Type*) [Field K] (p : Fin 12 → Fin 2 → K),
        (∀ i j, p i = p j ↔ perlesPoint i = perlesPoint j) →
        (∀ i j l, Collinear K {p i, p j, p l} ↔
          Collinear ℝ {perlesPoint i, perlesPoint j, perlesPoint l}) → ∃ s : K, s ^ 2 = 5 := by
  refine ⟨fun ⟨p, h2, h3⟩ => ?_, fun K _ p h2 h3 =>
    exists_sq_eq_five_of_sq_add_eq_one (exists_sq_add_eq_one_of_collinear h2 h3)⟩
  obtain ⟨s, hs⟩ := exists_sq_add_eq_one_of_collinear h2 h3
  exact rat_sq_add_ne_one s hs

/-- **Example 6.21, property 2** (p. 173). The points with signs are an affine Gale diagram of
twelve points in `ℝ⁸`, and for all points with this diagram the convex hull is a polytope of
dimension eight with twelve vertices. -/
theorem example_6_21_property_2 :
    (∃ x : Fin 12 → EuclideanSpace ℝ (Fin 8), IsAffineGaleDiagram x perlesSign perlesPoint) ∧
      ∀ x : Fin 12 → EuclideanSpace ℝ (Fin 8), IsAffineGaleDiagram x perlesSign perlesPoint →
        ConvexIndependent ℝ x ∧ affineDim (convexHull ℝ (range x)) = 8 ∧
          ((convexHull ℝ (range x)).extremePoints ℝ).ncard = 12 := by
  refine ⟨?_, fun x hx => ?_⟩
  · obtain ⟨x, -, -, hg⟩ := exists_perles
    exact ⟨x, isAffineGaleDiagram_perles.2 hg⟩
  · have hg := isAffineGaleDiagram_perles.1 hx
    exact ⟨convexIndependent_perles hg, affineDim_perles hg, ncard_extremePoints_perles hg⟩

/-- **Example 6.21, property 3** (p. 173). Let `h` be a configuration of vectors that has the
nonnegative circuits of the diagram. Then the vectors of the three pairs are opposite, so the points
coincide, and the vectors of the nine lines span spaces of dimension at most two, so the points are
collinear. -/
theorem example_6_21_property_3 {W : Type*} [AddCommGroup W] [Module ℝ W] {h : Fin 12 → W}
    (H : ∀ C ∈ (ofVectors ℝ perlesGale).circuits, (∀ i, 0 ≤ C i) → C ∈ (ofVectors ℝ h).circuits) :
    ((∃ r : ℝ, 0 < r ∧ h 8 = -(r • h 5)) ∧ (∃ r : ℝ, 0 < r ∧ h 9 = -(r • h 6)) ∧
      ∃ r : ℝ, 0 < r ∧ h 10 = -(r • h 7)) ∧
      ∀ l, finrank ℝ (Submodule.span ℝ (h '' perlesLines l)) ≤ 2 :=
  ⟨perles_coincidences H, perles_lines H⟩

/-- **Example 6.21, the conclusion of property 3** (p. 173). A configuration of vectors of dimension
at least three with the nonnegative circuits of the diagram does not have rational coordinates. -/
theorem example_6_21_configurations {n : ℕ} {h : Fin 12 → Fin n → ℝ}
    (hrank : 3 ≤ finrank ℝ (Submodule.span ℝ (range h)))
    (H : ∀ C ∈ (ofVectors ℝ perlesGale).circuits, (∀ i, 0 ≤ C i) → C ∈ (ofVectors ℝ h).circuits) :
    ¬ ∀ i j, ∃ q : ℚ, h i j = q := fun hK => by
  obtain ⟨s, hs⟩ := exists_sq_add_eq_one_of_circuits (K := ℚ) hrank H hK
  exact rat_sq_add_ne_one s hs

end LecturesOnPolytopes
