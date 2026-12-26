module

public import TopComb.GTheorem.Sufficiency
public import Mathlib.Data.List.GetD

/-!
# The g-theorem for simplicial spheres

Let `K` be a finite simplicial complex whose polyhedron is a sphere of dimension `d`. Its
`h`-numbers `h_0, …, h_{d+1}` are linear functions of the numbers of faces and determine them. They
satisfy the Dehn–Sommerville equations `h_{d+1-i} = h_i`. The `g`-numbers are `g_0 = 1` and
`g_i = h_i - h_{i-1}` for `1 ≤ i ≤ (d + 1) / 2`. An M-sequence is a sequence `g` such that some
order ideal of monomials in finitely many variables has `g_i` elements of degree `i` for every `i`
(`TopComb.GTheorem.IsMSequence`).

**The g-theorem for simplicial spheres** (`TopComb.GTheorem.gTheorem`): integers `h_0, …, h_{d+1}`
are the `h`-numbers of a simplicial sphere of dimension `d` if and only if they satisfy the
Dehn–Sommerville equations and their `g`-numbers are the beginning of an M-sequence.

P. McMullen conjectured this characterization for simplicial polytopes. There R. P. Stanley proved
the necessity, and L. J. Billera and C. W. Lee the sufficiency. For simplicial spheres, and more
generally for rational homology spheres, the necessity is a theorem of K. Adiprasito, who proved the
Lefschetz property of generic reductions of the face ring. S. Papadakis and V. Petrotou gave a
second proof, by anisotropy in characteristic two. The proof here follows their approach.

## Necessity

Let `k` be a field of characteristic two, `L` a complex of dimension `d` with finitely many vertices
that is Gorenstein* over `k`, and `K` the field of rational functions over `k` in the coefficients
of `d + 2` linear forms. The first `d + 1` forms are a linear system of parameters of the face ring
`K[L]`. Let `H` be the quotient of `K[L]` by these forms, and `ℓ` the last form.

* `TopComb.GTheorem.finrank_gradedPiece_genericMatrix`: the dimension of `H_i` is `h_i`.
* `TopComb.GTheorem.degreeMap`: an explicit linear map on polynomials, a sum over the facets. It
  vanishes on the homogeneous elements of degree `d + 1` of the ideal of `H`, where `d + 1` is the
  number of vertices of a facet, and so it defines a linear map on `H_{d+1}`. The formula is due to
  C. W. Lee for real coefficients.
* `TopComb.GTheorem.exists_degreeMap_ne_zero_of_isGorensteinStar`: Poincaré duality.
* `TopComb.GTheorem.iterateD_degreeMap`: the derivatives of the degree of a square with respect to
  the coefficients of the linear forms.
* `TopComb.GTheorem.sq_ne_zero_of_isGorensteinStar`: **the anisotropy theorem** of S. Papadakis and
  V. Petrotou: `u ^ 2 ≠ 0` for `0 ≠ u ∈ H_i` and `2 i ≤ d + 1`.
* `TopComb.GTheorem.genericForm_pow_mul_ne_zero_of_isGorensteinStar`,
  `TopComb.GTheorem.genericForm_mul_ne_zero_of_isGorensteinStar`: the strong and the weak Lefschetz
  property, due to K. Adiprasito, here in characteristic two by anisotropy.
* `TopComb.GTheorem.isMSequence_finrank`: Macaulay's theorem on standard monomials.
* `TopComb.GTheorem.exists_isMSequence_of_isGorensteinStar`,
  `TopComb.GTheorem.exists_isMSequence_of_homeomorph_sphere`,
  `TopComb.GTheorem.exists_isMSequence_boundaryComplex`: the `g`-numbers of homology spheres modulo
  two, of simplicial spheres and of simplicial polytopes are M-sequences.
* `TopComb.GTheorem.hNumber_le_succ_of_homeomorph_sphere`,
  `TopComb.GTheorem.hNumber_le_succ_boundaryComplex`: the generalized lower bound inequalities.

## Sufficiency

* `TopComb.GTheorem.exists_isStronglyStable`: compression of an order ideal.
* `TopComb.GTheorem.isCombinatorialBall_squeezedBall`, `TopComb.GTheorem.hNumber_squeezedBall`: the
  balls of L. J. Billera, C. W. Lee, and G. Kalai.
* `TopComb.GTheorem.hNumber_boundary_sub`: the `g`-numbers of the boundary of a ball.
* `TopComb.GTheorem.exists_isCombinatorialSphere_of_isMSequence`: every M-sequence belongs to a
  combinatorial sphere.

## Examples

* `TopComb.GTheorem.exists_sphere_three`: the numbers `1, 2, 3, 2, 1` are the `h`-numbers of a
  sphere of dimension 3. (It has 6 vertices, and any two of them are joined by an edge.)
* `TopComb.GTheorem.not_exists_sphere_three`: the numbers `1, 2, 4, 2, 1` are not, although they
  satisfy the Dehn–Sommerville equations and the generalized lower bound inequalities.

## References

* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454.
* S. A. Papadakis, V. Petrotou, *The characteristic 2 anisotropicity of simplicial spheres*,
  arXiv:2012.09815.
* K. Adiprasito, S. A. Papadakis, V. Petrotou, *Anisotropy, biased pairings, and the Lefschetz
  property for pseudomanifolds and cycles*, arXiv:2101.07245.
* K. Karu, E. Xiao, *On the anisotropy theorem of Papadakis and Petrotou*, arXiv:2204.07758.
* L. J. Billera, C. W. Lee, *A proof of the sufficiency of McMullen's conditions for f-vectors of
  simplicial convex polytopes*, J. Combin. Theory Ser. A 31 (1981), 237–255.
-/

public section

open PreAbstractSimplicialComplex

namespace TopComb.GTheorem

/-- **Example.** There is a simplicial sphere of dimension 3 with the `h`-numbers `1, 2, 3, 2, 1`.
-/
theorem exists_sphere_three : ∃ K : PreAbstractSimplicialComplex ℕ, K.faces.Finite ∧
    Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    ∀ i ≤ 4, K.hNumber 4 i = [1, 2, 3, 2, 1].getD i 0 := by
  refine (gTheorem (d := 3) fun i => [1, 2, 3, 2, 1].getD i 0).mpr
    ⟨by decide, by decide, _, isMSequence_one, fun i hi => ?_⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> decide

/-- **Example.** There is no simplicial sphere of dimension 3 with the `h`-numbers `1, 2, 4, 2, 1`:
the `g`-numbers `1, 1, 2` are not an M-sequence, as one variable has only one square. -/
theorem not_exists_sphere_three : ¬ ∃ K : PreAbstractSimplicialComplex ℕ, K.faces.Finite ∧
    Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    ∀ i ≤ 4, K.hNumber 4 i = [1, 2, 4, 2, 1].getD i 0 := by
  intro h
  obtain ⟨-, -, g, hg, h1⟩ := (gTheorem (d := 3) fun i => [1, 2, 4, 2, 1].getD i 0).mp h
  have h2 : (1 : ℤ) = g 1 := h1 0 (by decide)
  have h3 : (2 : ℤ) = g 2 := h1 1 (by decide)
  have h4 := hg.le_multichoose 2
  rw [show g 1 = 1 by exact_mod_cast h2.symm, show g 2 = 2 by exact_mod_cast h3.symm,
    Nat.multichoose_one] at h4
  exact absurd h4 (by decide)

end TopComb.GTheorem
