module

public import TopComb.Polytopes.FewVerticesDimensionThree
public import TopComb.Polytopes.FewVerticesTypes
public import TopComb.Polytopes.SimplexFaces

/-!
# Lecture 6: polytopes with few vertices

G. M. Ziegler, *Lectures on Polytopes*, Section 6.5, p. 171.

A polytope of dimension `d` with `d + 1` vertices is a simplex, and its Gale diagrams are zero. The
combinatorial types of the polytopes of dimension `d` with `d + 2` vertices are the elements of
`TopComb.Polytopes.CombinatorialTypes d (d + 2)`. A polytope of this kind has a one-dimensional
Gale diagram, so a family of real numbers; the positive, negative and zero numbers are the black,
white and grey points of the book.
-/

@[expose] public section

open Set Convex TopComb TopComb.Polytope TopComb.Polytopes TopComb.VectorConfiguration

namespace LecturesOnPolytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **`d + 1` vertices** (p. 171). A nonempty polytope is a simplex if and only if the number of its
vertices is its dimension plus one. -/
theorem page_171_simplex_vertices {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    IsSimplex P ↔ (P.extremePoints ℝ).ncard = affineDim P + 1 :=
  (isSimplex_tfae hP hne).out 1 2

omit [FiniteDimensional ℝ E] in
/-- **`d + 1` vertices, the Gale diagram** (p. 171). The Gale diagrams of the vertices of a simplex
consist of zero vectors. -/
theorem page_171_simplex_gale {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W] {x : ι → E}
    (hx : AffineIndependent ℝ x) {g : ι → W} (hg : IsGaleDiagram x g) : g = 0 := by
  obtain ⟨c, hc, h⟩ := hg
  funext i
  by_contra hi
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun _ : Unit => g i)
    fun _ => hi
  have h1 : (fun j => φ (c j • g j)) ∈ dependences ℝ fun j => ((1 : ℝ), x j) :=
    h ▸ mem_values.2 ⟨φ, fun _ => rfl⟩
  obtain ⟨h2, h3⟩ := mem_dependences_one_prod.1 h1
  have h4 := affineIndependent_iff.1 hx Finset.univ _ h2 h3 i (Finset.mem_univ i)
  rw [map_smul, smul_eq_mul] at h4
  exact hφ () ((mul_eq_zero.1 h4).resolve_left (hc i).ne')

/-- **`d + 2` vertices, the number of types** (p. 171). There are `⌊d² / 4⌋` combinatorial types of
polytopes of dimension `d` with `d + 2` vertices, and `⌊d / 2⌋` of them are the types of simplicial
polytopes. -/
theorem page_171_number_of_types (d : ℕ) :
    Nat.card (CombinatorialTypes d (d + 2)) = d ^ 2 / 4 ∧
      {T | ∃ P : PolytopesWithVertices d (d + 2), P.type = T ∧ IsSimplicial P.1}.ncard = d / 2 :=
  ⟨natCard_combinatorialTypes d, ncard_simplicial_combinatorialTypes d⟩

/-- **`d + 2` vertices, pyramids** (p. 171). Every polytope `P` of dimension `d` with `d + 2`
vertices is a `k`-fold pyramid over a simplicial polytope whose number `m` of vertices is its
dimension plus two; `k = 0` if and only if `P` is simplicial. -/
theorem page_171_iterated_pyramids {P : Set E} (hP : IsPolytope P)
    (hn : (P.extremePoints ℝ).ncard = affineDim P + 2) :
    ∃ (k m : ℕ) (y : Fin m ⊕ Fin k → E), ConvexIndependent ℝ y ∧ convexHull ℝ (range y) = P ∧
      IsIteratedPyramid y ∧ IsSimplicial (convexHull ℝ (range (y ∘ Sum.inl))) ∧
      affineDim (convexHull ℝ (range (y ∘ Sum.inl))) + 2 = m ∧
      affineDim (convexHull ℝ (range (y ∘ Sum.inl))) + k = affineDim P ∧
      (k = 0 ↔ IsSimplicial P) :=
  exists_isIteratedPyramid_isSimplicial hP hn

omit [FiniteDimensional ℝ E] in
/-- **`d + 2` vertices, the diagrams** (p. 171). The vertices of a polytope of dimension `d` with
`d + 2` vertices have a Gale diagram of real numbers with at least two positive and at least two
negative numbers; every family of `d + 2` numbers with this property is a Gale diagram of the
vertices of a polytope of dimension `d`. -/
theorem page_171_diagrams :
    (∀ P : Set E, IsPolytope P → (P.extremePoints ℝ).ncard = affineDim P + 2 →
      ∃ (x : Fin (affineDim P + 2) → E) (g : Fin (affineDim P + 2) → ℝ), ConvexIndependent ℝ x ∧
        convexHull ℝ (range x) = P ∧ IsGaleDiagram x g ∧ 2 ≤ {i | 0 < g i}.ncard ∧
          2 ≤ {i | g i < 0}.ncard) ∧
      ∀ (d : ℕ) (g : Fin (d + 2) → ℝ), 2 ≤ {i | 0 < g i}.ncard → 2 ≤ {i | g i < 0}.ncard →
        ∃ x : Fin (d + 2) → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧
          affineSpan ℝ (range x) = ⊤ ∧ IsGaleDiagram x g :=
  ⟨fun _ hP hn => exists_real_isGaleDiagram hP hn, fun _ _ hp hn =>
    exists_convexIndependent_real (Fintype.card_fin _) hp hn⟩

/-- **`d + 2` vertices, equivalence** (p. 171). Two polytopes with the same number of vertices and
one-dimensional Gale diagrams are combinatorially equivalent if and only if the numbers of positive
and negative elements of the diagrams agree, or agree after the interchange of the signs. -/
theorem page_171_equivalence {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → E} {y : κ → E'}
    {g : ι → ℝ} {h : κ → ℝ} (hg : IsGaleDiagram x g) (hh : IsGaleDiagram y h)
    (hx : ConvexIndependent ℝ x) (hy : ConvexIndependent ℝ y)
    (hc : Fintype.card ι = Fintype.card κ) :
    Nonempty (FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice (convexHull ℝ (range y))) ↔
      ({i | 0 < g i}.ncard = {i | 0 < h i}.ncard ∧ {i | g i < 0}.ncard = {i | h i < 0}.ncard) ∨
        ({i | 0 < g i}.ncard = {i | h i < 0}.ncard ∧
          {i | g i < 0}.ncard = {i | 0 < h i}.ncard) :=
  nonempty_orderIso_iff_ncard_real hg hh hx hy hc

/-- **The enumeration for `d = 3`, `n = 5`** (p. 171). A polytope of dimension three with five
vertices is simplicial and equivalent to the bipyramid over a triangle, or it is not simplicial and
equivalent to the square pyramid. -/
theorem page_171_dimension_three {P : Set E} (hP : IsPolytope P) (hd : affineDim P = 3)
    (hn : (P.extremePoints ℝ).ncard = 5) :
    (IsSimplicial P ∧ Nonempty (FaceLattice P ≃o FaceLattice triangularBipyramid)) ∨
      (¬ IsSimplicial P ∧ Nonempty (FaceLattice P ≃o FaceLattice squarePyramid)) :=
  orderIso_triangularBipyramid_or_squarePyramid hP hd hn

/-- **The two polytopes for `d = 3`, `n = 5`** (p. 171). The bipyramid over a triangle is simplicial
and has six facets, and the square pyramid is not simplicial and has five facets. -/
theorem page_171_two_polytopes :
    (affineDim triangularBipyramid = 3 ∧ (triangularBipyramid.extremePoints ℝ).ncard = 5 ∧
      {F | IsFacet triangularBipyramid F}.ncard = 6 ∧ IsSimplicial triangularBipyramid) ∧
      affineDim squarePyramid = 3 ∧ (squarePyramid.extremePoints ℝ).ncard = 5 ∧
        {F | IsFacet squarePyramid F}.ncard = 5 ∧ ¬ IsSimplicial squarePyramid :=
  ⟨triangularBipyramid_numbers, affineDim_squarePyramid, ncard_extremePoints_squarePyramid,
    ncard_facets_squarePyramid, not_isSimplicial_squarePyramid⟩

end LecturesOnPolytopes
