module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import TopComb.Hocolim.NerveDiagram
public import TopComb.LocalHomology.GorensteinStar

/-!
# Triangulated balls and subdivisions

* `TopComb.LocalHomology.isCohenMacaulay_of_homologyManifold`: a triangulation of a homology
  manifold of dimension `d`, with or without boundary, is Cohen–Macaulay if the reduced homology of
  the manifold vanishes below the degree `d`.
* `TopComb.LocalHomology.isZero_closedBall`: the local homology of a closed ball vanishes outside
  the dimension, and at the boundary points it vanishes in all degrees.
* `TopComb.LocalHomology.isCohenMacaulay_of_homeomorph_closedBall`: **every triangulation of a ball
  is Cohen–Macaulay** over every commutative ring. The triangulation need not be a combinatorial
  ball. The statement for spheres is `TopComb.FaceNumbers.isCohenMacaulay_of_homeomorph_sphere`.
* `TopComb.LocalHomology.isCohenMacaulay_subdivision_iff`,
  `TopComb.LocalHomology.isBuchsbaum_subdivision_iff`,
  `TopComb.LocalHomology.isGorensteinStar_subdivision_iff`: the barycentric subdivision of a
  complex, the order complex of its face poset, has the same properties as the complex.

The first three results are in J. Munkres, *Topological results in combinatorics*, Michigan Math. J.
31 (1984), 113–128.
-/

public section

open CategoryTheory Limits Metric Topology TauCeti PreAbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.LocalHomology

section Manifolds

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {d : ℕ} {ι : Type*} [Finite ι]
  [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- Let `X` be a homology manifold of dimension `d` over `R`, with or without boundary, whose
reduced homology vanishes below the degree `d`. Then every triangulation of `X` is Cohen–Macaulay.
-/
theorem isCohenMacaulay_of_homologyManifold
    (h : ∀ x : X, ∀ i, i ≠ d → IsZero (localHomology (ModuleCat.of R R) {x} i))
    (h' : IsHomologyAcyclicBelow R X d) (e : Nerve.Poly K ≃ₜ X) : IsCohenMacaulay R K := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact isCohenMacaulay_of_subsingleton
  by_cases hK : K = ⊥
  · subst hK
    exact isCohenMacaulay_bot
  have := Fintype.ofFinite ι
  obtain ⟨d', hd', hσ'⟩ := (FaceRing.eq_bot_or_exists_card_eq K).resolve_left hK
  obtain ⟨x, hx⟩ := (localHomology_dimension (R := R) hd' hσ' e).2
  obtain rfl : d' = d := by
    by_contra hne
    exact hx (h x d' hne)
  exact (isCohenMacaulay_iff_of_homeomorph hd' hσ' e).mpr ⟨h', fun x i hi => h x i hi.ne⟩

/-- **The local homology of a closed ball** vanishes outside the dimension. -/
theorem isZero_closedBall (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) {i : ℕ} (hi : i ≠ d) :
    IsZero (localHomology (ModuleCat.of R R) {x} i) := by
  rcases (mem_closedBall_zero_iff.mp x.2).lt_or_eq with hx | hx
  · let j : ball (0 : EuclideanSpace ℝ (Fin d)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Set.inclusion ball_subset_closedBall
    have hr : Set.range j = Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Set.range_inclusion _
    have hj : IsOpenEmbedding j :=
      ⟨.inclusion ball_subset_closedBall, hr ▸ isOpen_ball.preimage continuous_subtype_val⟩
    exact isZero_of_isOpenEmbedding finrank_euclideanSpace_fin hj
      isOpen_ball.isOpenEmbedding_subtypeVal ⟨x.1, mem_ball_zero_iff.mpr hx⟩ hi
  · -- The ball without a point of the boundary is convex.
    let P := TopPair.ofSubset
      ({x}ᶜ : Set (TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)))
    have : ContractibleSpace P.fst :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).contractibleSpace ⟨0, by simp⟩
    have hconv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 \ {x.1}) := by
      refine convex_iff_openSegment_subset.mpr fun y hy z hz w hw => ?_
      have hw1 := (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).openSegment_subset
        hy.1 hz.1 hw
      refine ⟨hw1, fun hwx => ?_⟩
      by_cases hyz : y = z
      · subst hyz
        rw [openSegment_same] at hw
        exact hy.2 (hw.symm.trans hwx)
      · have := (strictConvex_closedBall ℝ (0 : EuclideanSpace ℝ (Fin d)) 1).openSegment_subset
          hy.1 hz.1 hyz hw
        rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hwx, hx] at this
        exact lt_irrefl _ this
    have : ContractibleSpace P.snd :=
      ((IsEmbedding.subtypeVal.homeomorphImage ({x}ᶜ : Set _)).trans
        (.setCongr (by rw [Set.image_val_compl, Set.image_singleton]))).contractibleSpace_iff.2
          (hconv.contractibleSpace ⟨0, by simp, fun h => by
            rw [Set.mem_singleton_iff] at h
            rw [← h, norm_zero] at hx
            exact zero_ne_one hx⟩)
    rcases i with _ | i
    · exact TopPair.isZero_singularHomology_zero P (ModuleCat.of R R)
    · exact (isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ P.snd i).of_iso
        (asIso (P.reducedSingularHomologyδ (ModuleCat.of R R) i))

end Manifolds

/-- **Triangulated balls are Cohen–Macaulay** over every commutative ring. -/
theorem isCohenMacaulay_of_homeomorph_closedBall {R : Type*} [CommRing R] {d : ℕ} {ι : Type*}
    [Finite ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (e : Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : IsCohenMacaulay R K := by
  refine IsCohenMacaulay.of_int (isCohenMacaulay_of_homologyManifold
    (fun x _ => isZero_closedBall x) (fun i _ => ?_) e)
  have : ContractibleSpace (TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).contractibleSpace ⟨0, by simp⟩
  exact isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ i

/-! ### Subdivisions -/

section Subdivision

variable {ι : Type*} [Finite ι] [DecidableEq ι] (K : AbstractSimplicialComplex ι)

/-- The polyhedra of a complex and of its barycentric subdivision are homeomorphic. -/
noncomputable def subdivisionHomeomorph :
    Nerve.Poly (orderComplex (TauCeti.SetLike.Face K)).toPreAbstractSimplicialComplex ≃ₜ
      Nerve.Poly K.toPreAbstractSimplicialComplex :=
  ((Nerve.realizationHomeomorph _).symm.trans (faceSubdivision K)).trans
    (Nerve.realizationHomeomorph K)

variable [DecidableEq (TauCeti.SetLike.Face K)]

/-- The barycentric subdivision is Cohen–Macaulay if and only if the complex is. -/
theorem isCohenMacaulay_subdivision_iff {R : Type} [CommRing R] :
    IsCohenMacaulay R (orderComplex (TauCeti.SetLike.Face K)).toPreAbstractSimplicialComplex ↔
      IsCohenMacaulay R K.toPreAbstractSimplicialComplex :=
  isCohenMacaulay_congr (subdivisionHomeomorph K)

/-- The barycentric subdivision is Buchsbaum if and only if the complex is. -/
theorem isBuchsbaum_subdivision_iff {R : Type} [CommRing R] [Nontrivial R] :
    IsBuchsbaum R (orderComplex (TauCeti.SetLike.Face K)).toPreAbstractSimplicialComplex ↔
      IsBuchsbaum R K.toPreAbstractSimplicialComplex :=
  isBuchsbaum_congr (subdivisionHomeomorph K)

/-- The barycentric subdivision is Gorenstein* if and only if the complex is. -/
theorem isGorensteinStar_subdivision_iff {k : Type} [Field k] {d : ℕ} :
    IsGorensteinStar k (orderComplex (TauCeti.SetLike.Face K)).toPreAbstractSimplicialComplex d ↔
      IsGorensteinStar k K.toPreAbstractSimplicialComplex d :=
  isGorensteinStar_congr (subdivisionHomeomorph K)

end Subdivision

end TopComb.LocalHomology
