module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TopComb.FacetPaths.NormalComplexes
public import TopComb.Polytope.RainbowDegree
public import TopComb.Rigidity.LowerBound
public import TopComb.Rigidity.Manifolds

/-!
# The Hirsch bound for flag manifolds and flag polytopes

Triangulated manifolds and the boundary complexes of simplicial polytopes are normal complexes.
Hence they have the non-revisiting path property if they are flag complexes.

* `TopComb.FacetPaths.isNormalComplex_of_isNormalPseudomanifold`,
  `TopComb.FacetPaths.isNormalComplex_of_isBuchsbaum`: normal pseudomanifolds and connected
  Buchsbaum complexes, for instance Cohen–Macaulay complexes, are normal.
* `TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace`: **flag triangulations of connected
  manifolds have the non-revisiting path property**, with the Hirsch bound. For manifolds with
  boundary see `TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace_halfSpace`.
* `TopComb.FacetPaths.hasNonRevisitingPaths_boundaryComplex`: **flag polytopes have the
  non-revisiting path property**. A flag polytope of dimension `d` with `N` vertices satisfies the
  Hirsch bound: the diameter of the facet-ridge graph is at most `N - d`.
* `TopComb.FacetPaths.hasNonRevisitingPaths_barycentricSubdivision`: the barycentric subdivision of
  every triangulation of a connected manifold satisfies the Hirsch bound.

## References

* K. A. Adiprasito, B. Benedetti, *The Hirsch conjecture holds for normal flag complexes*,
  arXiv:1303.3598.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.Pseudomanifold

namespace TopComb.FacetPaths

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}

theorem ne_bot_of_isConnectedComplex (hK : IsConnectedComplex K) : K ≠ ⊥ := by
  rintro rfl
  obtain ⟨⟨x, hx⟩, -⟩ := hK
  exact hx

/-- A pure connected complex in which the links of the faces of codimension at least two are
connected is normal. -/
theorem isNormalComplex_of_hasConnectedLinks (hpure : K.IsPure n) (hK : IsConnectedComplex K)
    (hlink : HasConnectedLinks K n) : IsNormalComplex K n := by
  refine (isNormalComplex_iff (ne_bot_of_isConnectedComplex hK)).mpr ⟨hpure, fun σ hσ hc => ?_⟩
  rcases hσ with rfl | hσ
  · rwa [link_empty]
  · exact hlink σ hσ hc

/-- Normal pseudomanifolds are normal complexes. -/
theorem isNormalComplex_of_isNormalPseudomanifold (hK : IsNormalPseudomanifold K n) :
    IsNormalComplex K n :=
  isNormalComplex_of_hasConnectedLinks hK.isWeakPseudomanifold.isPure hK.isConnectedComplex
    hK.hasConnectedLinks

/-- Connected Buchsbaum complexes are normal. In particular this holds for Cohen–Macaulay complexes
of positive dimension. -/
theorem isNormalComplex_of_isBuchsbaum {R : Type*} [CommRing R] [Nontrivial R] (hpure : K.IsPure n)
    (hK : IsConnectedComplex K) (hB : IsBuchsbaum R K) : IsNormalComplex K n :=
  isNormalComplex_of_hasConnectedLinks hpure hK fun σ hσ hc => isAcyclicBelow_two_iff.mp
    (((isBuchsbaum_iff_of_isPure hpure (ne_bot_of_isConnectedComplex hK)).mp hB σ hσ).mono
      (by omega))

/-! ### Manifolds -/

section Manifolds

variable [Finite ι] {X : Type} [TopologicalSpace X] [T1Space X] [ConnectedSpace X]

/-- Triangulations of connected manifolds without boundary are normal complexes. -/
theorem isNormalComplex_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (e : Nerve.Poly K ≃ₜ X) : IsNormalComplex K n :=
  isNormalComplex_of_isBuchsbaum (R := ZMod 2)
    (ManifoldFaceNumbers.isHomologyManifold_of_chartedSpace (k := ZMod 2) (d := n) e).isPure
    (ComplexClasses.connectedSpace_poly_iff.1 (e.symm.surjective.connectedSpace e.symm.continuous))
    (LocalHomology.isBuchsbaum_of_chartedSpace (R := ZMod 2) n e)

/-- **Flag triangulations of connected manifolds** (K. A. Adiprasito, B. Benedetti, Corollary 1.5 of
arXiv:1303.3598). Let `K` be a flag complex that triangulates a connected manifold without boundary
of dimension `n`. Then `K` has the non-revisiting path property, and the diameter of its dual graph
is at most `N - (n + 1)`, where `N` is the number of vertices. -/
theorem hasNonRevisitingPaths_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (e : Nerve.Poly K ≃ₜ X) (hflag : K.IsFlag) : HasNonRevisitingPaths K n ∧
      (dualGraph K n).ediam ≤ (((Rigidity.vertices K).ncard - (n + 1) : ℕ) : ℕ∞) :=
  have h := isNormalComplex_of_chartedSpace e
  ⟨h.hasNonRevisitingPaths hflag, h.ediam_dualGraph_le hflag (Set.toFinite _)⟩

/-- **Flag triangulations of connected manifolds with boundary** (Corollary 1.5 of
arXiv:1303.3598). The number `n` is the dimension of `K`. -/
theorem hasNonRevisitingPaths_of_chartedSpace_halfSpace {d : ℕ} [NeZero d]
    [ChartedSpace (EuclideanHalfSpace d) X] (e : Nerve.Poly K ≃ₜ X) (hflag : K.IsFlag) :
    ∃ n, K.IsPure n ∧ HasNonRevisitingPaths K n ∧
      (dualGraph K n).ediam ≤ (((Rigidity.vertices K).ncard - (n + 1) : ℕ) : ℕ∞) := by
  have hB := LocalHomology.isBuchsbaum_of_chartedSpace_halfSpace (R := ZMod 2) d e
  obtain ⟨n, hn⟩ := hB.1
  have h := isNormalComplex_of_isBuchsbaum hn (ComplexClasses.connectedSpace_poly_iff.1
    (e.symm.surjective.connectedSpace e.symm.continuous)) hB
  exact ⟨n, hn, h.hasNonRevisitingPaths hflag, h.ediam_dualGraph_le hflag (Set.toFinite _)⟩

omit [DecidableEq ι] [Finite ι] in
/-- Barycentric subdivisions are flag complexes. -/
theorem isFlag_barycentricSubdivision (K : PreAbstractSimplicialComplex ι) :
    (barycentricSubdivision K).toPreAbstractSimplicialComplex.IsFlag := by
  classical
  refine isFlag_iff.mpr fun s hs h => ?_
  refine AbstractSimplicialComplex.mem_orderComplex_iff'.mpr ⟨hs, fun p hp q hq => ?_⟩
  have h1 := h (insert_nonempty p {q}) (insert_subset hp (singleton_subset_iff.mpr hq))
    card_le_two
  exact (AbstractSimplicialComplex.mem_orderComplex_iff'.mp h1).2 p (mem_insert_self _ _) q
    (mem_insert_of_mem (mem_singleton_self q))

omit [DecidableEq ι] in
/-- **Barycentric subdivisions of triangulated manifolds** (K. A. Adiprasito, B. Benedetti,
Corollary 1.9 of arXiv:1303.3598). The barycentric subdivision of a triangulation of a connected
manifold without boundary of dimension `n` has the non-revisiting path property, and the diameter of
its dual graph is at most `N - (n + 1)`, where `N` is the number of vertices of the subdivision. -/
theorem hasNonRevisitingPaths_barycentricSubdivision {L : AbstractSimplicialComplex ι}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [DecidableEq (SetLike.Face L.toPreAbstractSimplicialComplex)]
    (e : Nerve.Poly L.toPreAbstractSimplicialComplex ≃ₜ X) :
    HasNonRevisitingPaths (barycentricSubdivision
        L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex n ∧
      (dualGraph (barycentricSubdivision
        L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex n).ediam ≤
          (((Rigidity.vertices (barycentricSubdivision
            L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex).ncard - (n + 1) : ℕ) :
              ℕ∞) := by
  have : Finite (SetLike.Face L.toPreAbstractSimplicialComplex) := Subtype.finite
  let e' := (Nerve.realizationHomeomorph (barycentricSubdivision
    L.toPreAbstractSimplicialComplex)).symm.trans
      (L.barycentricSubdivisionRealizationHomeomorph.trans (Nerve.realizationHomeomorph L))
  exact hasNonRevisitingPaths_of_chartedSpace (e'.trans e) (isFlag_barycentricSubdivision _)

omit [DecidableEq ι] in
/-- **Barycentric subdivisions of triangulated manifolds with boundary** (Corollary 1.9 of
arXiv:1303.3598). The number `n` is the dimension of the subdivision. -/
theorem hasNonRevisitingPaths_barycentricSubdivision_halfSpace {L : AbstractSimplicialComplex ι}
    {d : ℕ} [NeZero d] [ChartedSpace (EuclideanHalfSpace d) X]
    [DecidableEq (SetLike.Face L.toPreAbstractSimplicialComplex)]
    (e : Nerve.Poly L.toPreAbstractSimplicialComplex ≃ₜ X) :
    ∃ n, (barycentricSubdivision
        L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex.IsPure n ∧
      HasNonRevisitingPaths (barycentricSubdivision
        L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex n ∧
      (dualGraph (barycentricSubdivision
        L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex n).ediam ≤
          (((Rigidity.vertices (barycentricSubdivision
            L.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex).ncard - (n + 1) : ℕ) :
              ℕ∞) := by
  have : Finite (SetLike.Face L.toPreAbstractSimplicialComplex) := Subtype.finite
  let e' := (Nerve.realizationHomeomorph (barycentricSubdivision
    L.toPreAbstractSimplicialComplex)).symm.trans
      (L.barycentricSubdivisionRealizationHomeomorph.trans (Nerve.realizationHomeomorph L))
  exact hasNonRevisitingPaths_of_chartedSpace_halfSpace (d := d) (e'.trans e)
    (isFlag_barycentricSubdivision _)

end Manifolds

/-! ### Polytopes -/

/-- The boundary complex of a simplicial polytope is a normal complex. -/
theorem isNormalComplex_boundaryComplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {P : Set E} (hP : Convex.IsPolytope P)
    (hsimp : Polytope.IsSimplicial P) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) :
    IsNormalComplex (Polytope.boundaryComplex P) (d - 1) := by
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hK := Polytope.isClosedPseudomanifold_boundaryComplex hP hsimp hd1 hd
  have hne := FaceNumbers.boundaryComplex_ne_bot hP hsimp hd
  refine (isNormalComplex_iff hne).mpr ⟨hK.isWeakPseudomanifold.isPure, fun σ hσ hc => ?_⟩
  rcases hσ with rfl | hσ
  · obtain ⟨x, hx⟩ := exists_singleton_mem_of_ne_bot hne
    rw [link_empty]
    exact isConnectedComplex_of_isPseudomanifold (by omega) hK.isPseudomanifold hx
  · exact hK.hasConnectedLinks σ hσ hc

/-- **Flag polytopes** (K. A. Adiprasito, B. Benedetti, Corollary 1.6 of arXiv:1303.3598). Let `P`
be a simplicial polytope of dimension `d ≥ 1` with `N` vertices whose boundary complex is a flag
complex. Then the boundary complex has the non-revisiting path property, and the diameter of its
dual graph is at most `N - d`. -/
theorem hasNonRevisitingPaths_boundaryComplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {P : Set E}
    (hP : Convex.IsPolytope P) (hsimp : Polytope.IsSimplicial P) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) (hflag : (Polytope.boundaryComplex P).IsFlag) :
    HasNonRevisitingPaths (Polytope.boundaryComplex P) (d - 1) ∧
      (dualGraph (Polytope.boundaryComplex P) (d - 1)).ediam ≤
        (((P.extremePoints ℝ).ncard - d : ℕ) : ℕ∞) := by
  have h := isNormalComplex_boundaryComplex hP hsimp hd1 hd
  have hV : Rigidity.vertices (Polytope.boundaryComplex P) = P.extremePoints ℝ :=
    Set.ext fun x => Polytope.singleton_mem_boundaryComplex hP (by omega)
  rw [← hV]
  refine ⟨h.hasNonRevisitingPaths hflag,
    (h.ediam_dualGraph_le hflag (Polytope.finite_boundaryComplex hP)).trans (Nat.cast_le.mpr ?_)⟩
  omega

end TopComb.FacetPaths
