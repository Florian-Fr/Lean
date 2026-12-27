module

public import TopComb.Subdivisions.ConvexPolygon

/-!
# Lecture 5: regular subdivisions of segments and polygons

G. M. Ziegler, *Lectures on Polytopes*, Section 5.1, pp. 129–130.

A subdivision `S : TopComb.Subdivisions.Subdivision a` of the convex hull of a finite family `a` of
points uses only points of the family as vertices. It is regular if it is the subdivision
`regularSubdivision a h` for some heights `h`; the cells of this subdivision are the sets of the
points at which an affine function below the heights agrees with them, that is, the projections of
the lower faces of the lifted configuration `(a i, h i)`.
-/

public section

open TopComb.Subdivisions

namespace LecturesOnPolytopes

/-- **Lower faces** (Definition 5.3, p. 129). A subdivision is regular if and only if there are
heights such that its cells are the nonempty sets of points at which some affine function below the
heights agrees with the heights. -/
theorem definition_5_3 {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ι → E} (S : Subdivision a) :
    S.IsRegular ↔ ∃ h : ι → ℝ, S.cells = {C | C.Nonempty ∧
      ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ i, ℓ (a i) ≤ h i) ∧ ∀ i, i ∈ C ↔ ℓ (a i) = h i} :=
  ⟨fun ⟨h, hS⟩ => ⟨h, hS ▸ rfl⟩, fun ⟨h, hS⟩ => ⟨h, Subdivision.ext hS.symm⟩⟩

/-- **Subdivisions of a segment are regular** (p. 130). The vertices of a subdivision of a segment
are among finitely many points `a 0 < a 1 < ⋯ < a (m + 1)` of the line. -/
theorem page_130_segment {m : ℕ} {a : Fin (m + 2) → ℝ} (ha : StrictMono a) (S : Subdivision a) :
    S.IsRegular :=
  isRegular_of_strictMono ha S

/-- **Subdivisions of a convex polygon without additional vertices are regular** (p. 130). The
points `a 0, …, a (m + 1)`, with `m ≥ 1`, are the vertices of the polygon in counterclockwise order.
-/
theorem page_130_polygon {m : ℕ} {a : Fin (m + 2) → Plane} (ha : IsConvexPolygon a) (hm : 1 ≤ m)
    (S : Subdivision a) : S.IsRegular :=
  ha.isRegular hm S

end LecturesOnPolytopes
