module

public import TopComb.Polytopes.DeltaToWyeCuts
public import TopComb.Polytopes.WyeToDeltaCuts
public import TopComb.Polytopes.PlanarGraphs
public import TopComb.Polytopes.CompleteGraphs
public import TopComb.Polytopes.GraphDiameter
public import TopComb.Planar.SimpleDeltaWye

/-!
# Steinitz' theorem on the graphs of polytopes of dimension three

A finite graph is the graph of a polytope of dimension three if and only if it is planar and
3-connected. For the construction of the polytope the graph is reduced to the complete graph with
four vertices by simple Delta-Wye transformations; each of them is reversed by cutting off a vertex
of the polytope or of its polar. All cuts can be made through rational points.

* `TopComb.Polytopes.exists_isSimplex_hasRationalVertices`: the standard simplex in `ℝ^d`.
* `TopComb.Polytopes.exists_graph_iso_of_isPlanarGraph`: **every finite planar 3-connected graph is
  the graph of a polytope of dimension three with rational vertices**.
* `TopComb.Polytopes.exists_graph_iso_iff`: **Steinitz' theorem**.
* `TopComb.Polytopes.exists_facetGraph_iso_graph`: the facet graph of a polytope of dimension three
  is the graph of a combinatorially polar polytope.
* `TopComb.Polytopes.isPlanarGraph_facetGraph`,
  `TopComb.Polytopes.isVertexConnected_facetGraph`: the facet graph of a polytope of dimension
  three is planar and 3-connected.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Theorem 4.1 and Lemma 4.3.
* E. Steinitz, H. Rademacher, *Vorlesungen über die Theorie der Polyeder*, Springer, 1934.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **The standard simplex**: in `ℝ^d` there is a simplex of dimension `d` with rational
vertices. -/
theorem exists_isSimplex_hasRationalVertices (d : ℕ) : ∃ P : Set (EuclideanSpace ℝ (Fin d)),
    IsSimplex P ∧ affineDim P = d ∧ HasRationalVertices P := by
  classical
  let p : Option (Fin d) → EuclideanSpace ℝ (Fin d) := fun o => o.elim 0 (EuclideanSpace.single · 1)
  have hp : IsPolytope (convexHull ℝ (range p)) := isPolytope_convexHull_range p
  have hne : (convexHull ℝ (range p)).Nonempty :=
    (range_nonempty p).mono (subset_convexHull ℝ _)
  have htop : vectorSpan ℝ (range p) = ⊤ := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have h := vsub_mem_vectorSpan ℝ (mem_range_self (f := p) (some i)) (mem_range_self none)
    simpa [p] using h
  have hdim : affineDim (convexHull ℝ (range p)) = d := by
    rw [affineDim_def, Polytope.vectorSpan_convexHull, htop, finrank_top,
      finrank_euclideanSpace_fin]
  refine ⟨_, ?_, hdim, fun v hv i => ?_⟩
  · rw [isSimplex_iff_ncard_extremePoints hp]
    refine le_antisymm ?_ (faceRank_le_ncard_extremePoints hp)
    refine (ncard_le_ncard extremePoints_convexHull_subset (toFinite _)).trans ?_
    rw [faceRank_of_nonempty hne, hdim, ← image_univ]
    refine (ncard_image_le (toFinite _)).trans_eq ?_
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  · obtain ⟨_ | j, rfl⟩ := extremePoints_convexHull_subset hv
    · exact ⟨0, by simp [p]⟩
    · by_cases h : i = j
      · exact ⟨1, by simp [p, h]⟩
      · exact ⟨0, by simp [p, h]⟩

/-- **The construction in Steinitz' theorem** (G. M. Ziegler, *Lectures on Polytopes*, Theorem 4.1):
every finite planar 3-connected graph is the graph of a polytope of dimension three all of whose
vertices have rational coordinates. -/
theorem exists_graph_iso_of_isPlanarGraph {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : IsPlanarGraph G) (h3 : G.IsVertexConnected 3) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      HasRationalVertices P ∧ Nonempty (G ≃g graph P) := by
  refine hG.induction_isVertexConnected_three (P := fun W H =>
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      HasRationalVertices P ∧ Nonempty (H ≃g graph P)) ?_ ?_ ?_ h3
  · -- the complete graph with four vertices
    intro W hW
    obtain ⟨P, hP, hd, hr⟩ := exists_isSimplex_hasRationalVertices 3
    refine ⟨P, hP.1, hd, hr, ?_⟩
    have hne : P.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hd
    have hc := (isSimplex_iff_ncard_extremePoints hP.1).1 hP
    rw [faceRank_of_nonempty hne, hd] at hc
    have : Finite W := Nat.finite_of_card_ne_zero (by omega)
    have : Finite (P.extremePoints ℝ) := hP.1.extremePoints_finite
    rw [graph_eq_top_of_isSimplex hP]
    exact ⟨SimpleGraph.Iso.completeGraph (Finite.card_eq.1 (hW.trans hc.symm)).some⟩
  · -- a vertex of degree three
    rintro W _ H w - h3 - hw hconn - ⟨Q, hQ, hd, hr, ⟨e⟩⟩
    obtain ⟨P, hP, hPd, hPr, h⟩ := exists_graph_iso_of_eliminateVertex
      (le_encard_neighborSet_of_isVertexConnected h3) hw hconn hQ hd e
    exact ⟨P, hP, hPd, hPr hr, h⟩
  · -- a triangle
    rintro W _ H T - h5 hT - - ⟨Q, hQ, hd, hr, ⟨e⟩⟩
    have hV : ∃ x, x ∉ T := by
      by_contra! h
      have h1 : Nat.card W ≤ T.card := by
        rw [← Nat.card_eq_finsetCard]
        exact Nat.card_le_card_of_injective (fun x => (⟨x, h x⟩ : T))
          fun x y hxy => congrArg Subtype.val hxy
      rw [hT.card_eq] at h1
      omega
    obtain ⟨P, hP, hPd, hPr, h⟩ := exists_graph_iso_of_simpleDeltaToWye hT hV hQ hd e
    exact ⟨P, hP, hPd, hPr hr, h⟩

/-- **The conditions in Steinitz' theorem** are satisfied by the graph of every polytope of
dimension three. -/
theorem isPlanarGraph_of_graph_iso {V : Type*} {G : SimpleGraph V} (hP : IsPolytope P)
    (hd : affineDim P = 3) (e : G ≃g graph P) :
    Finite V ∧ IsPlanarGraph G ∧ G.IsVertexConnected 3 := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  refine ⟨Finite.of_equiv _ e.toEquiv.symm,
    (isPlanarGraph_graph hP hd).of_hom e.toHom e.injective, e.isVertexConnected_iff.1 ?_⟩
  have h := isVertexConnected_graph hP hne
  rwa [hd] at h

/-- **Steinitz' theorem** (G. M. Ziegler, *Lectures on Polytopes*, Theorem 4.1). A simple graph is
the graph of a polytope of dimension three if and only if it is finite, planar and 3-connected. -/
theorem exists_graph_iso_iff {V : Type*} {G : SimpleGraph V} :
    (∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ affineDim P = 3 ∧
      Nonempty (G ≃g graph P)) ↔ Finite V ∧ IsPlanarGraph G ∧ G.IsVertexConnected 3 := by
  constructor
  · rintro ⟨P, hP, hd, ⟨e⟩⟩
    exact isPlanarGraph_of_graph_iso hP hd e
  · rintro ⟨_, hG, h3⟩
    obtain ⟨P, hP, hd, -, h⟩ := exists_graph_iso_of_isPlanarGraph hG h3
    exact ⟨P, hP, hd, h⟩

/-! ### Spatial realizations and the facet graph -/

/-- **Polytopes of dimension three in `ℝ^3`**: every polytope of dimension three is combinatorially
equivalent to a polytope in `ℝ^3`. -/
theorem exists_orderIso_euclideanSpace_three (hP : IsPolytope P) (hd : affineDim P = 3) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope Q ∧ affineDim Q = 3 ∧
      Nonempty (FaceLattice P ≃o FaceLattice Q) := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  obtain ⟨Q, hQ, -, -, ⟨e⟩⟩ := exists_centered hP hne
  have hQd := (affineDim_eq_of_orderIso hP hQ e).symm
  revert Q
  rw [hd]
  exact fun Q hQ e hQd => ⟨Q, hQ, hQd, ⟨e⟩⟩

/-- **A polar polytope in `ℝ^3`**: the facet graph of a polytope of dimension three is the graph of
a combinatorially polar polytope of dimension three. -/
theorem exists_facetGraph_iso_graph (hP : IsPolytope P) (hd : affineDim P = 3) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope Q ∧ affineDim Q = 3 ∧
      IsCombinatoriallyPolar P Q ∧ Nonempty (facetGraph P ≃g graph Q) := by
  obtain ⟨P₀, hP₀, hd₀, ⟨e⟩⟩ := exists_orderIso_euclideanSpace_three hP hd
  have hne₀ : P₀.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd₀
  obtain ⟨Q, hQ, hQd, -, ⟨L⟩⟩ := exists_polar_realization hP₀ hne₀ hd₀
  have h : IsCombinatoriallyPolar P Q := ⟨e.trans L⟩
  exact ⟨Q, hQ, hQd, h,
    (h.symm.nonempty_graph_iso_facetGraph hQ hP (by omega)).map RelIso.symm⟩

/-- The facet graph of a polytope of dimension three is planar. -/
theorem isPlanarGraph_facetGraph (hP : IsPolytope P) (hd : affineDim P = 3) :
    IsPlanarGraph (facetGraph P) := by
  obtain ⟨Q, hQ, hQd, -, ⟨e⟩⟩ := exists_facetGraph_iso_graph hP hd
  exact (isPlanarGraph_of_graph_iso hQ hQd e).2.1

/-- The facet graph of a polytope of dimension three is 3-connected. -/
theorem isVertexConnected_facetGraph (hP : IsPolytope P) (hd : affineDim P = 3) :
    (facetGraph P).IsVertexConnected 3 := by
  obtain ⟨Q, hQ, hQd, -, ⟨e⟩⟩ := exists_facetGraph_iso_graph hP hd
  exact (isPlanarGraph_of_graph_iso hQ hQd e).2.2

end TopComb.Polytopes
