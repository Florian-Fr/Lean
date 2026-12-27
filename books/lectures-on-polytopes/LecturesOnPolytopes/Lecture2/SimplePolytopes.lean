module

public import TopComb.Polytopes.SimpleForms

/-!
# Lecture 2: simplicial and simple polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 2.5, pp. 65–67.

`TopComb.Polytope.IsSimplicial P` says that the vertices of each proper face of `P` are affinely
independent, and `TopComb.Polytopes.IsSimple P` that every vertex of `P` has `dim P` neighbors. Both
are equivalent to the definitions in the book, see `proposition_2_16_simplicial` and
`proposition_2_16_simple`. `IsSimplex P` says that `P` is a polytope with affinely independent
vertices, and `IsBooleanPoset X` that `X` is isomorphic to the set of all subsets of a finite set.
-/

public section

open Set Convex OrderDual TopComb.Polytope TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ}

/-- **Proposition 2.16, simplicial polytopes** (p. 65). For a polytope `P` of dimension `d` the
following conditions are equivalent, and they say that `P` is simplicial.
(i) Every facet is a simplex.
(ii) Every proper face is a simplex.
(iii) Every facet has `d` vertices.
(iv) Every face of dimension `k ≤ d - 1` has `k + 1` vertices.
(v) Every lower interval `[∅, F]` of the face lattice with `F ≠ P` is boolean. -/
theorem proposition_2_16_simplicial (hP : IsPolytope P) (hd : affineDim P = d) :
    [∀ F, IsFacet P F → IsSimplex F, ∀ F, IsFace P F → F ≠ P → IsSimplex F,
      ∀ F, IsFacet P F → (F.extremePoints ℝ).ncard = d,
      ∀ k < d, ∀ F, IsKFace P k F → (F.extremePoints ℝ).ncard = k + 1,
      ∀ F : FaceLattice P, F ≠ ⊤ → IsBooleanPoset (Set.Icc ⊥ F)].TFAE ∧
    (IsSimplicial P ↔ ∀ F, IsFacet P F → IsSimplex F) := by
  subst hd
  have h : ∀ F : FaceLattice P, IsBooleanPoset (Set.Icc ⊥ F) ↔ IsBooleanPoset (Set.Iic F) :=
    fun _ => isBooleanPoset_congr (orderIsoOfEq _ _ Icc_bot)
  simp only [h]
  exact ⟨(List.tfae_cons_cons.1 (isSimplicial_tfae hP)).2, (isSimplicial_tfae hP).out 1 2⟩

/-- **Proposition 2.16, simple polytopes** (p. 66). For a polytope `P` of dimension `d` the
following conditions are equivalent, and they say that `P` is simple.
(i) Every vertex figure is a simplex.
(ii) Every iterated vertex figure is a simplex.
(iii) Every vertex is in `d` facets.
(iv) Every face of dimension `k` is contained in `d - k` facets.
(v) Every upper interval `[F, P]` of the face lattice with `F ≠ ∅` is boolean. -/
theorem proposition_2_16_simple (hP : IsPolytope P) (hd : affineDim P = d) :
    [∀ v Q, IsVertexFigure P v Q → IsSimplex Q, ∀ Q, IsIteratedVertexFigure P Q → IsSimplex Q,
      ∀ v ∈ P.extremePoints ℝ, {H | IsFacet P H ∧ v ∈ H}.ncard = d,
      ∀ k F, IsKFace P k F → {H | IsFacet P H ∧ F ⊆ H}.ncard = d - k,
      ∀ F : FaceLattice P, F ≠ ⊥ → IsBooleanPoset (Set.Icc F ⊤)].TFAE ∧
    (IsSimple P ↔ ∀ v Q, IsVertexFigure P v Q → IsSimplex Q) := by
  subst hd
  have h0 : ∀ F : FaceLattice P, IsBooleanPoset (Set.Icc F ⊤) ↔ IsBooleanPoset (Set.Ici F) :=
    fun _ => isBooleanPoset_congr (orderIsoOfEq _ _ Icc_top)
  simp only [h0]
  have h := isSimple_tfae hP
  refine ⟨?_, h.out 1 2⟩
  tfae_have 1 ↔ 2 := h.out 2 3
  tfae_have 1 ↔ 3 := h.out 2 5
  tfae_have 1 ↔ 4 := h.out 2 6
  tfae_have 1 ↔ 5 := h.out 2 7
  tfae_finish

/-- **Proposition 2.16, polarity** (p. 66). For combinatorially polar polytopes `P` and `R`, the
polytope `P` is simplicial if and only if `R` is simple, and `P` is simple if and only if `R` is
simplicial. -/
theorem proposition_2_16_polar (hP : IsPolytope P) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {R : Set E'} (hR : IsPolytope R)
    (h : IsCombinatoriallyPolar P R) :
    (IsSimplicial P ↔ IsSimple R) ∧ (IsSimple P ↔ IsSimplicial R) :=
  ⟨h.isSimplicial_iff hP hR, h.isSimple_iff hP hR⟩

/-- **The polar polytope** (Example 0.4, p. 8, and Proposition 2.16, p. 66). For `0` in the interior
of `P`, the polar polytope is simplicial if and only if `P` is simple, and it is simple if and only
if `P` is simplicial. -/
theorem page_8_polar (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    (IsSimple P ↔ IsSimplicial (StrongDual.oneSidedPolar P)) ∧
      (IsSimplicial P ↔ IsSimple (StrongDual.oneSidedPolar P)) :=
  ⟨(StrongDual.isSimplicial_oneSidedPolar_iff hP h0).symm,
    (StrongDual.isSimple_oneSidedPolar_iff hP h0).symm⟩

/-- **Combinatorial invariance** (used on p. 66). Combinatorially equivalent polytopes, possibly in
different spaces, are both simple or both not simple, and the same holds for "simplicial". -/
theorem page_66_invariance (hP : IsPolytope P) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {R : Set E'} (hR : IsPolytope R)
    (h : Nonempty (FaceLattice P ≃o FaceLattice R)) :
    (IsSimple P ↔ IsSimple R) ∧ (IsSimplicial P ↔ IsSimplicial R) := by
  obtain ⟨e⟩ := h
  exact ⟨isSimple_iff_of_orderIso hP hR e, isSimplicial_iff_of_orderIso hP hR e⟩

/-- **The edges at a vertex of a simple polytope** (addition to p. 66). For a vertex `v`
of a simple polytope and a set `T` of `k` neighbors of `v`, the set `P ∩ aff ({v} ∪ T)` is a face
of dimension `k`. It is the only face that contains `v` and `T` and no other neighbor of `v`. -/
theorem page_66_edges_span_face (hP : IsPolytope P) (hs : IsSimple P) {v : E}
    (hv : v ∈ P.extremePoints ℝ) {T : Set E} (hT : T ⊆ neighbors P v) :
    IsKFace P T.ncard (P ∩ affineSpan ℝ (insert v T)) ∧
      ∀ F, IsFace P F → v ∈ F → neighbors P v ∩ F = T → F = P ∩ affineSpan ℝ (insert v T) := by
  have hv' := hs.isSimpleVertex hv
  obtain ⟨h1, h2, h3⟩ := hv'.isFace_span hP hT
  have h4 : v ∈ P ∩ affineSpan ℝ (insert v T) := ⟨hv.1, mem_affineSpan ℝ (mem_insert v T)⟩
  exact ⟨⟨h1, ⟨v, h4⟩, h2⟩, fun F hF hvF hFT =>
    (hv'.existsUnique_face hP hT).unique ⟨hF, hvF, hFT⟩ ⟨h1, h4, h3⟩⟩

/-- **Polytopes that are simple and simplicial** (p. 67). A polytope of dimension at least three
that is simple and simplicial is a simplex. -/
theorem page_67_simple_and_simplicial (hP : IsPolytope P) (hd : 3 ≤ affineDim P)
    (hs : IsSimple P) (ht : IsSimplicial P) : IsSimplex P :=
  hs.isSimplex_of_isSimplicial hP ht hd

/-- **Exercise 0.1, first part** (p. 23, also p. 67). A polytope is simple and simplicial if and
only if it is a simplex or has dimension at most two. -/
theorem exercise_0_1_simple_and_simplicial (hP : IsPolytope P) :
    IsSimple P ∧ IsSimplicial P ↔ IsSimplex P ∨ affineDim P ≤ 2 :=
  isSimple_and_isSimplicial_iff hP

end LecturesOnPolytopes
