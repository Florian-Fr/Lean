module

public import TopComb.Polytopes.PascalPolar
public import TopComb.Polytopes.PrescribedHexagon

/-!
# Lecture 6: a hexagon that cannot be prescribed

G. M. Ziegler, *Lectures on Polytopes*, Example 6.23, pp. 175–177.

The polytope `P` is `TopComb.Polytopes.pascalPolytope`, given by its twelve vertices and by ten
inequalities, and the face of dimension two is the hexagon `TopComb.Polytopes.pascalHexagon`. In
every polytope that is combinatorially equivalent to `P` the vertices of this face lie on a conic,
by Pascal's theorem. So a hexagon whose vertices are not on a conic is not projectively equivalent
to the face.

The vectors of the Gale diagram on p. 175 and the points of the polar polytope have the numbers
`0, …, 9` instead of `1, …, 10`.
-/

@[expose] public section

open Set Convex TopComb TopComb.OrientedMatroid TopComb.Polytopes TopComb.VectorConfiguration

namespace LecturesOnPolytopes

/-- **Example 6.23** (p. 175): the numbers of the polytope and of its face. -/
theorem example_6_23_numbers :
    IsPolytope pascalPolytope ∧ affineDim pascalPolytope = 5 ∧
      {F | IsFacet pascalPolytope F}.ncard = 10 ∧ (pascalPolytope.extremePoints ℝ).ncard = 12 ∧
      affineDim pascalHexagon.1 = 2 ∧ (pascalHexagon.1.extremePoints ℝ).ncard = 6 :=
  ⟨isPolytope_pascalPolytope, affineDim_pascalPolytope, ncard_facets_pascalPolytope,
    ncard_extremePoints_pascalPolytope, affineDim_pascalHexagon, ncard_extremePoints_pascalHexagon⟩

/-- **Example 6.23** (p. 175). There is a polytope of dimension five with ten facets and twelve
vertices for which the shape of a face `F` of dimension two cannot be prescribed: there is a polygon
`H` that is combinatorially equivalent to `F` such that in no polytope `P'` with an isomorphism `e`
of the face lattices the face `e F` is the image of `H` under an admissible projective map that is
injective on `H`. -/
theorem example_6_23 :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 5))) (F : FaceLattice P) (H : Set (EuclideanSpace ℝ (Fin 2))),
      IsPolytope P ∧ affineDim P = 5 ∧ {G | IsFacet P G}.ncard = 10 ∧
      (P.extremePoints ℝ).ncard = 12 ∧ affineDim F.1 = 2 ∧ IsPolytope H ∧
      Nonempty (FaceLattice F.1 ≃o FaceLattice H) ∧
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (P' : Set E),
        IsPolytope P' → ∀ (e : FaceLattice P ≃o FaceLattice P')
          (T : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E × ℝ), H ⊆ projectiveDomain T →
            InjOn (projectiveMap T) H → projectiveMap T '' H ≠ (e F).1 :=
  ⟨pascalPolytope, pascalHexagon, skewHexagon, isPolytope_pascalPolytope, affineDim_pascalPolytope,
    ncard_facets_pascalPolytope, ncard_extremePoints_pascalPolytope, affineDim_pascalHexagon,
    isPolytope_skewHexagon, nonempty_orderIso_skewHexagon, fun _ _ _ _ _ hP' e _ hT hinj =>
      image_projectiveMap_skewHexagon_ne hP' e hT hinj⟩

/-- **Example 6.23** for affine maps: the face is not affinely isomorphic to the hexagon. -/
theorem example_6_23_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P' : Set E} (hP' : IsPolytope P')
    (e : FaceLattice pascalPolytope ≃o FaceLattice P') {f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E}
    (hf : InjOn f skewHexagon) : f '' skewHexagon ≠ (e pascalHexagon).1 :=
  image_affineMap_skewHexagon_ne hP' e hf

/-- **The condition on the hexagon** (pp. 175–176, in the polar form): in every polytope with the
face lattice of `P` the vertices of the face lie on a conic. -/
theorem example_6_23_conic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P' : Set E} (hP' : IsPolytope P')
    (e : FaceLattice pascalPolytope ≃o FaceLattice P') :
    LiesOnConic ((e pascalHexagon).1.extremePoints ℝ) :=
  liesOnConic_of_orderIso hP' e

/-- **The Gale diagram** (p. 175 and fact 1 on p. 176). The printed vectors are a Gale diagram of
the ten vertices of the polar polytope `Q` of `P`, which has dimension five; by fact 4 it has twelve
facets. -/
theorem page_175_gale :
    IsGaleDiagram pascalPolar pascalGale ∧ ConvexIndependent ℝ pascalPolar ∧
      affineSpan ℝ (range pascalPolar) = ⊤ ∧
      InnerProductSpace.oneSidedPolar pascalPolytope = convexHull ℝ (range pascalPolar) ∧
      {G | IsFacet (convexHull ℝ (range pascalPolar)) G}.ncard = 12 :=
  ⟨isGaleDiagram_pascalPolar, convexIndependent_pascalPolar, affineSpan_pascalPolar,
    oneSidedPolar_pascalPolytope, ncard_facets_pascalPolar⟩

/-- **Fact 2** (p. 176). The vertices with the numbers `7`, `8`, `9` of `Q` are the vertices of a
face, and this face is a triangle. -/
theorem page_176_triangle :
    (∃ F, IsFace (convexHull ℝ (range pascalPolar)) F ∧ pascalPolar ⁻¹' F = {7, 8, 9}) ∧
      affineDim (convexHull ℝ (pascalPolar '' {7, 8, 9})) = 2 :=
  ⟨isFaceSet_pointMatroid_iff.1 isFaceSet_pascalPolar_triangle, affineDim_pascalPolar_triangle⟩

/-- The six points of `pascalHexagonPoints` other than the point `0` are the vertices of a hexagon.
-/
private theorem convexIndependent_hexagon :
    ConvexIndependent ℝ fun j : Fin 6 => pascalHexagonPoints j.succ := by
  -- a linear form that is larger at one point than at all others
  let a : Fin 6 → Fin 2 → ℝ := ![![-1, -2], ![-1, 1], ![2, 1], ![1, 2], ![1, -1], ![-2, -1]]
  have h1 : ∀ i j : Fin 6, i ≠ j → a i 0 * pascalHexagonPoints j.succ 0 +
      a i 1 * pascalHexagonPoints j.succ 1 ≤ 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | norm_num [a, pascalHexagonPoints]
  have h2 : ∀ i : Fin 6, 1 < a i 0 * pascalHexagonPoints i.succ 0 +
      a i 1 * pascalHexagonPoints i.succ 1 := by
    intro i
    fin_cases i <;> norm_num [a, pascalHexagonPoints]
  refine convexIndependent_iff_notMem_convexHull_sdiff.2 fun i s h => ?_
  have h3 : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | a i 0 * x 0 + a i 1 * x 1 ≤ 1} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]
  refine (h2 i).not_ge (convexHull_min ?_ h3 h)
  rintro _ ⟨j, hj, rfl⟩
  exact h1 i j fun h => hj.2 h.symm

/-- **Fact 3** (p. 176). Without the vectors `7`, `8`, `9` one gets a Gale diagram of the vertices
of a hexagon in the plane together with a point `0`, in which the three long diagonals cross. -/
theorem page_176_hexagon :
    IsGaleDiagram pascalHexagonPoints (fun j : Fin 7 => pascalGale (Fin.castLE (by decide) j)) ∧
      ConvexIndependent ℝ (fun j : Fin 6 => pascalHexagonPoints j.succ) ∧
      pascalHexagonPoints 0 ∈ openSegment ℝ (pascalHexagonPoints 1) (pascalHexagonPoints 4) ∧
      pascalHexagonPoints 0 ∈ openSegment ℝ (pascalHexagonPoints 5) (pascalHexagonPoints 2) ∧
      pascalHexagonPoints 0 ∈ openSegment ℝ (pascalHexagonPoints 3) (pascalHexagonPoints 6) := by
  refine ⟨isGaleDiagram_pascalHexagonPoints, convexIndependent_hexagon, ?_, ?_, ?_⟩ <;>
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;> ext i <;>
      fin_cases i <;> simp [pascalHexagonPoints]

/-- The twelve sets of p. 176, with the numbers `0, …, 9`. -/
def positiveCircuits : Fin 12 → Finset (Fin 10) :=
  ![{0, 1, 2, 4, 6}, {0, 1, 2, 5, 6}, {0, 1, 3, 5, 6}, {0, 1, 3, 4, 5},
    {0, 2, 3, 4, 5}, {0, 2, 3, 4, 6}, {1, 5, 7}, {2, 4, 7},
    {2, 6, 8}, {3, 5, 8}, {1, 6, 9}, {3, 4, 9}]

private theorem mem_positiveCircuits : ∀ a j, pascalSlack j a ≠ 0 ↔ j ∈ positiveCircuits a := by
  decide +kernel

/-- **Fact 4** (p. 176). The supports of the positive circuits of the Gale diagram, which are the
complements of the facets of `Q`: six sets with three elements and six sets with five elements. -/
theorem page_176_circuits :
    {J | ∃ C ∈ (ofVectors ℝ pascalGale).circuits, (∀ j, 0 ≤ C j) ∧ {j | C j ≠ 0} = J} =
      range fun a => (positiveCircuits a : Set (Fin 10)) := by
  rw [nonneg_circuits_pascalGale]
  exact congrArg range (funext fun a => Set.ext fun j => mem_positiveCircuits a j)

end LecturesOnPolytopes
