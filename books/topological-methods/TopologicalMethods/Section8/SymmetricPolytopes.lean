module

public import TopComb.SymmetricSpheres.Involutions

/-!
# Section 8: lower bounds for centrally symmetric simplicial polytopes, a case

A. Björner, *Topological methods*, Section 8, p. 1841.

The chapter mentions the lower bounds of R. P. Stanley (1987) for the differences `h_i - h_{i-1}`,
`1 ≤ i ≤ d / 2`, of the `h`-numbers of a centrally symmetric simplicial polytope of dimension `d`,
which come from the action of the symmetry on the cohomology of the toric variety. The bounds are
`h_i - h_{i-1} ≥ binom d i - binom d (i - 1)`. They are proved here for the polytopes in which no
vertex is joined to two opposite vertices. For these the quotient of the boundary complex by the
symmetry is a simplicial complex, and the face ring of the quotient, in characteristic two, takes
the place of the cohomology of the toric variety.
-/

public section

open Module TopComb TopComb.GTheorem TopComb.Polytope TopComb.SymmetricSpheres

namespace TopologicalMethods

/-- **Section 8, the bounds of Stanley for centrally symmetric simplicial polytopes, a case**
(p. 1841; R. P. Stanley, 1987). Let `P` be a centrally symmetric simplicial polytope of dimension
`d`, and suppose that there are no vertices `u`, `v` such that both `{u, v}` and `{u, -v}` are
faces. Then `h_i - h_{i-1} ≥ binom d i - binom d (i - 1)` for `1 ≤ i ≤ d / 2`. -/
theorem section_8_symmetric_lower_bounds_case {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {P : Set E} {d : ℕ}
    (hP : Convex.IsPolytope P) (hs : IsSimplicial P) (hdim : finrank ℝ (vectorSpan ℝ P) = d)
    (hsymm : ∀ x ∈ P, -x ∈ P)
    (hsep : ∀ u v, {u, v} ∈ boundaryComplex P → {u, -v} ∉ boundaryComplex P) {i : ℕ} (h1 : 1 ≤ i)
    (hi : 2 * i ≤ d) : (d.choose i : ℤ) - (d.choose (i - 1) : ℤ) ≤
      (boundaryComplex P).hNumber d i - (boundaryComplex P).hNumber d (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact choose_sub_choose_le_boundaryComplex hP hs hdim hsymm hsep hi

/-- **Section 8, the bounds of Stanley for spheres, a case** (compare p. 1841). Let `K` be a
triangulation of the sphere of dimension `d` with an involution `s` of the vertices that maps faces
to faces, such that no vertex is joined or equal to both a vertex and its image. Then
`h_i - h_{i-1} ≥ binom (d + 1) i - binom (d + 1) (i - 1)` for `1 ≤ i ≤ (d + 1) / 2`. -/
theorem section_8_symmetric_spheres_case {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {s : ι → ι} {d : ℕ} (hs : IsSeparatedInvolution K s)
    (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {i : ℕ}
    (h1 : 1 ≤ i) (hi : 2 * i ≤ d + 1) :
    ((d + 1).choose i : ℤ) - ((d + 1).choose (i - 1) : ℤ) ≤
      K.hNumber (d + 1) i - K.hNumber (d + 1) (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact choose_sub_choose_le_of_homeomorph_sphere hs hK e hi

end TopologicalMethods
