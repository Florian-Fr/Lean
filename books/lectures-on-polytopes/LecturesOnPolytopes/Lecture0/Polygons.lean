module

public import TopComb.Polytopes.PolygonTypes

/-!
# Lecture 0: affine isomorphisms, segments, polygons and simplices

G. M. Ziegler, *Lectures on Polytopes*, p. 5, Example 0.2, pp. 5–6, and Example 0.3, p. 7.

`AffinelyIsomorphic P Q` means that an affine map between the surrounding spaces restricts to a
bijection from `P` to `Q`. `FaceLattice P` is the set of the faces of `P`, ordered by inclusion; the
empty set and `P` are faces. Two polytopes are combinatorially equivalent if their face lattices are
isomorphic; the polytopes may lie in different spaces.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {P : Set E} {Q : Set F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Affine isomorphism** (p. 5): `P` and `Q` are affinely isomorphic if an affine map of the
surrounding spaces is a bijection between the points of `P` and the points of `Q`. The map does not
have to be injective or surjective on the surrounding spaces. -/
theorem page_5_affinelyIsomorphic_iff :
    AffinelyIsomorphic P Q ↔ ∃ f : E →ᵃ[ℝ] F, BijOn f P Q := Iff.rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Affine isomorphism is an equivalence relation on polytopes (p. 5). The inverse of the bijection
is again the restriction of an affine map. -/
theorem page_5_affinelyIsomorphic_equivalence (hP : IsPolytope P) {R : Set G} :
    AffinelyIsomorphic P P ∧ (AffinelyIsomorphic P Q → AffinelyIsomorphic Q P) ∧
      (AffinelyIsomorphic P Q → AffinelyIsomorphic Q R → AffinelyIsomorphic P R) :=
  ⟨.refl P, fun h => h.symm hP.convex, fun h h' => h.trans h'⟩

/-- Affinely isomorphic polytopes have the same dimension and are combinatorially equivalent
(p. 5). -/
theorem page_5_affinelyIsomorphic_invariants (hP : IsPolytope P) (h : AffinelyIsomorphic P Q) :
    affineDim P = affineDim Q ∧ Nonempty (FaceLattice P ≃o FaceLattice Q) :=
  ⟨h.affineDim_eq hP.convex, h.nonempty_orderIso hP.convex⟩

/-- **Polytopes of dimension zero and one** (Example 0.2, p. 5): a nonempty polytope of dimension
zero is a point, and a polytope of dimension one is a segment with two different end points. -/
theorem example_0_2_points_segments (hP : IsPolytope P) :
    (P.Nonempty → affineDim P = 0 → ∃ x, P = {x}) ∧
      (affineDim P = 1 → ∃ x y, x ≠ y ∧ P = segment ℝ x y) :=
  ⟨exists_eq_singleton_of_affineDim_eq_zero, exists_eq_segment_of_affineDim_eq_one hP⟩

/-- Two nonempty polytopes of the same dimension at most one are affinely isomorphic (Example 0.2,
p. 5). -/
theorem example_0_2_affinelyIsomorphic (hP : IsPolytope P) (hQ : IsPolytope Q) (hPne : P.Nonempty)
    (hQne : Q.Nonempty) (hd : affineDim P ≤ 1) (h : affineDim P = affineDim Q) :
    AffinelyIsomorphic P Q :=
  affinelyIsomorphic_of_affineDim_le_one hP hQ hd (by
    rw [faceRank_of_nonempty hPne, faceRank_of_nonempty hQne, h])

/-- **Polygons** (Example 0.2, p. 6): two polytopes of dimension two are combinatorially equivalent
if and only if they have the same number of vertices. -/
theorem example_0_2 (hP : IsPolytope P) (hd : affineDim P = 2) (hQ : IsPolytope Q)
    (hd' : affineDim Q = 2) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔
      (P.extremePoints ℝ).ncard = (Q.extremePoints ℝ).ncard :=
  nonempty_orderIso_iff_of_affineDim_eq_two hP hd hQ hd'

/-- **Regular polygons** (Example 0.2, p. 6): for `n ≥ 3` the convex hull of the points
`(cos (2 π k / n), sin (2 π k / n))`, `0 ≤ k < n`, is a polytope of dimension two with `n`
vertices. -/
theorem example_0_2_regularPolygon {n : ℕ} (hn : 3 ≤ n) :
    let p : Fin n → Fin 2 → ℝ :=
      fun k => ![Real.cos (2 * Real.pi * k / n), Real.sin (2 * Real.pi * k / n)]
    IsPolytope (convexHull ℝ (range p)) ∧ affineDim (convexHull ℝ (range p)) = 2 ∧
      (convexHull ℝ (range p)).extremePoints ℝ = range p ∧ Function.Injective p :=
  ⟨isPolytope_regularPolygon n, affineDim_regularPolygon hn, extremePoints_regularPolygon n,
    injective_regularPolygonVertex n⟩

/-- Every polygon is combinatorially equivalent to the regular polygon with the same number of
vertices, and this number is at least three (Example 0.2, p. 6). -/
theorem example_0_2_representative (hP : IsPolytope P) (hd : affineDim P = 2) :
    3 ≤ (P.extremePoints ℝ).ncard ∧
      Nonempty (FaceLattice P ≃o FaceLattice (regularPolygon (P.extremePoints ℝ).ncard)) :=
  ⟨(nonempty_graph_iso_cycleGraph hP hd).1, nonempty_orderIso_regularPolygon hP hd⟩

/-- The vertices of a polygon can be numbered cyclically such that the edges join the vertices with
consecutive numbers (Example 0.2, p. 6). -/
theorem example_0_2_cyclic_order (hP : IsPolytope P) (hd : affineDim P = 2) :
    ∃ (m : ℕ) (v : Fin (m + 3) → E), Function.Injective v ∧ range v = P.extremePoints ℝ ∧
      ∀ i j, i ≠ j → (IsFace P (segment ℝ (v i) (v j)) ↔ j = i + 1 ∨ i = j + 1) :=
  exists_cyclic_labelling hP hd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Simplices** (Example 0.3, p. 7): any two simplices of the same dimension are affinely
isomorphic. -/
theorem example_0_3_affinelyIsomorphic {d : ℕ} {v : Fin (d + 1) → E} {w : Fin (d + 1) → F}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w) :
    AffinelyIsomorphic (convexHull ℝ (range v)) (convexHull ℝ (range w)) := by
  obtain ⟨f, hf⟩ := exists_affineMap_eq hv w
  obtain ⟨g, hg⟩ := exists_affineMap_eq hw v
  refine affinelyIsomorphic_convexHull_of_invOn f g ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, (hf i).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, (hg i).symm⟩
  · rintro _ ⟨i, rfl⟩
    rw [hf, hg]
  · rintro _ ⟨i, rfl⟩
    rw [hg, hf]

end LecturesOnPolytopes
