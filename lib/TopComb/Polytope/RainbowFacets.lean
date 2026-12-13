module

public import TopComb.Polytope.BoundarySphere
public import TopComb.Combinatorics.Pseudomanifold.Rainbow

/-!
# Rainbow facets of Sperner colored triangulations of simplicial polytopes

Let `P` be a simplicial polytope whose affine span has dimension `n + 1 ≥ 2`, `T` a finite
triangulation of `P`, and `c` a Sperner coloring of `T` (every vertex of `T` gets the color of a
vertex of each face of `P` containing it). With `f` the number of facets of `P` and `N` the
number of distinct color sets of rainbow facets of `T`:

* `numFacets_le_rainbowColorSets`: `f ≤ n N + 2`, and `f + 1 ≤ n N + 2` unless the boundary
  complex of `P` is stacked. This is Theorem 4.4 of arXiv:1701.04955 without its hypothesis on
  stacking vertices, derived from the pseudomanifold version (Theorem 4.7 of arXiv:1701.04955,
  `TopComb.Pseudomanifold.numFacets_le_of_carriedSubdivision`): the boundary complex of `P` is a
  closed `n`-pseudomanifold (`isClosedPseudomanifold_boundaryComplex`) and the boundary of `T`
  is a carried subdivision of it (`isCarriedSubdivision_boundaryComplex`).
* `numFacets_succ_le_rainbowColorSets`: if moreover the boundary complex has no stacking vertex
  and `P` is not a simplex, then `f + 1 ≤ n N + 2`.
* `numFacets_le_mul_rainbowColorSets`: `f ≤ (n + 2) N` (multiple counting).
-/

@[expose] public section

noncomputable section

open Set TopComb.Pseudomanifold PreAbstractSimplicialComplex

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {P : Set E} {T : Geometry.SimplicialComplex ℝ E} {n : ℕ}

/-- **Rainbow facets of triangulations of simplicial polytopes** (Theorem 4.4 of
arXiv:1701.04955, with the unnumbered remark that its hypothesis on stacking vertices is not
needed). Let `P` be a simplicial polytope whose affine span has dimension `n + 1 ≥ 2`, `T` a
finite triangulation of `P` and `c` a Sperner coloring of `T`. Then the number `f` of facets of
the boundary complex of `P` and the number `N` of color sets of rainbow facets of `T` satisfy
`f ≤ n N + 2`, and `f + 1 ≤ n N + 2` unless the boundary complex is stacked. -/
theorem numFacets_le_rainbowColorSets (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hfin : T.faces.Finite) (hspace : T.space = P) (hn : 1 ≤ n)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = n + 1) {c : E → E}
    (hc : ∀ v ∈ T.vertices, ∀ F, Convex.IsFace P F → v ∈ F → c v ∈ F.extremePoints ℝ) :
    numFacets (boundaryComplex P) n ≤
        n * (rainbowColorSets T.toPreAbstractSimplicialComplex (n + 1) c).ncard + 2 ∧
      (¬ IsStacked n (boundaryComplex P) → numFacets (boundaryComplex P) n + 1 ≤
        n * (rainbowColorSets T.toPreAbstractSimplicialComplex (n + 1) c).ncard + 2) := by
  have hB := isClosedPseudomanifold_boundaryComplex hP hsimp (by omega) hd
  rw [Nat.add_sub_cancel] at hB
  exact numFacets_le_of_carriedSubdivision hn
    (isWeakPseudomanifold_of_space hP hfin hspace hd) hfin hB
    (isCarriedSubdivision_boundaryComplex hP hsimp hfin hspace hd)
    (isSpernerColoringWrt_of_faces hP hfin hspace hd hc)

omit [DecidableEq E] in
/-- If the boundary complex of a polytope of dimension at least one is the boundary of the simplex
on `V`, then `V` is the vertex set of `P`. -/
theorem extremePoints_eq_of_boundaryComplex_eq (hP : Convex.IsPolytope P)
    (hd : 1 ≤ Module.finrank ℝ (vectorSpan ℝ P)) {V : Finset E} (hV : 2 ≤ V.card)
    (h : boundaryComplex P = simplexBoundary V) : P.extremePoints ℝ = V := by
  ext x
  constructor
  · intro hx
    have hface : Convex.IsFace P {x} :=
      (hP.isFace_iff_convex_and_isExtreme).mpr
        ⟨convex_singleton x, isExtreme_singleton.mpr hx⟩
    have hne : ({x} : Set E) ≠ P := by
      intro hxP
      rw [← hxP, vectorSpan_singleton, finrank_bot] at hd
      omega
    have hmem : ({x} : Finset E) ∈ boundaryComplex P :=
      ⟨Finset.singleton_nonempty x, by simpa using hx, {x}, hface, hne, by simp⟩
    rw [h] at hmem
    exact Finset.mem_coe.mpr ((singleton_mem_simplexBoundary hV).mp hmem)
  · intro hx
    have hmem : ({x} : Finset E) ∈ boundaryComplex P := by
      rw [h]
      exact (singleton_mem_simplexBoundary hV).mpr (Finset.mem_coe.mp hx)
    simpa using hmem.2.1

/-- In the setting of `numFacets_le_rainbowColorSets`, if the boundary complex of `P` has no
stacking vertex and `P` is not a simplex (it has more than `n + 2` vertices), then
`f + 1 ≤ n N + 2`. -/
theorem numFacets_succ_le_rainbowColorSets (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hfin : T.faces.Finite) (hspace : T.space = P) (hn : 1 ≤ n)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = n + 1) {c : E → E}
    (hc : ∀ v ∈ T.vertices, ∀ F, Convex.IsFace P F → v ∈ F → c v ∈ F.extremePoints ℝ)
    (hstack : ∀ v, ¬ IsStackingVertex (boundaryComplex P) n v)
    (hsimplex : (P.extremePoints ℝ).ncard ≠ n + 2) :
    numFacets (boundaryComplex P) n + 1 ≤
      n * (rainbowColorSets T.toPreAbstractSimplicialComplex (n + 1) c).ncard + 2 := by
  refine (numFacets_le_rainbowColorSets hP hsimp hfin hspace hn hd hc).2 fun h => ?_
  rcases h.exists_isStackingVertex with ⟨V, hVc, hV⟩ | ⟨v, hv⟩
  · apply hsimplex
    rw [extremePoints_eq_of_boundaryComplex_eq hP (by omega) (by omega) hV, Set.ncard_coe_finset,
      hVc]
  · exact hstack v hv

/-- **Multiple counting** (the remark after Theorem 4.2 of arXiv:1701.04955). In the setting of
`numFacets_le_rainbowColorSets`, `f ≤ (n + 2) N`: every facet of `P` is exhibited by a rainbow
facet. -/
theorem numFacets_le_mul_rainbowColorSets (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hfin : T.faces.Finite) (hspace : T.space = P) (hn : 1 ≤ n)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = n + 1) {c : E → E}
    (hc : ∀ v ∈ T.vertices, ∀ F, Convex.IsFace P F → v ∈ F → c v ∈ F.extremePoints ℝ) :
    numFacets (boundaryComplex P) n ≤
      (n + 2) * (rainbowColorSets T.toPreAbstractSimplicialComplex (n + 1) c).ncard := by
  have h1 := (numFacets_le_rainbowColorSets hP hsimp hfin hspace hn hd hc).1
  set N := (rainbowColorSets T.toPreAbstractSimplicialComplex (n + 1) c).ncard
  by_cases h0 : numFacets (boundaryComplex P) n = 0
  · rw [h0]
    exact Nat.zero_le _
  obtain ⟨σ, hσ, hσc⟩ := Set.nonempty_of_ncard_ne_zero h0
  have hB := isClosedPseudomanifold_boundaryComplex hP hsimp (by omega) hd
  rw [Nat.add_sub_cancel] at hB
  obtain ⟨F, hF, -⟩ := exists_rainbowFacet_superset
    (isWeakPseudomanifold_of_space hP hfin hspace hd) hfin hB.isWeakPseudomanifold.isPure
    (isCarriedSubdivision_boundaryComplex hP hsimp hfin hspace hd)
    (isSpernerColoringWrt_of_faces hP hfin hspace hd hc) hσ hσc
  have hN : 1 ≤ N := (Set.ncard_pos (finite_rainbowColorSets hfin c)).mpr ⟨_, F, hF, rfl⟩
  nlinarith

end TopComb.Polytope
