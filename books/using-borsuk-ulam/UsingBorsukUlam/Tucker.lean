module

public import TopComb.Simplicial.Tucker

/-!
# Section 2.3: Tucker's lemma

Theorems 2.3.1 and 2.3.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003;
corrected 2nd printing 2008). A (finite) triangulation of the ball `Bⁿ` that is antipodally
symmetric on the boundary is a `TopComb.BallTriangulation n V`: an abstract simplicial complex
`T.K` on the vertex set `V`, a homeomorphism `T.h` of its realization with the closed unit ball
of `ℝⁿ`, the subcomplex `T.boundary` of the simplices contained in the sphere `Sⁿ⁻¹ = ∂Bⁿ`, and the
vertex map `T.ν : V → V` of the boundary, `v ↦ -v`, which realizes the antipodal map. The vertex
set `{±1, …, ±n}` of the boundary complex `◇ⁿ⁻¹` of the crosspolytope is a set of integers, and
`TopComb.crossFaces n` is the set of its simplices.
-/

@[expose] public section

noncomputable section

open TopComb

namespace UsingBorsukUlam

/-- **Theorem 2.3.1** (Tucker's lemma), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 35. Let `T`
be a triangulation of `Bⁿ` that is antipodally symmetric on the boundary, and let
`λ : V(T) → {±1, …, ±n}` be a labeling with `λ(-v) = -λ(v)` for every vertex `v` on the boundary.
Then some edge `{u, w}` of `T` is complementary: `λ(w) = -λ(u)`. -/
theorem theorem_2_3_1 {n : ℕ} {V : Type*} [DecidableEq V] (T : BallTriangulation n V) (lab : V → ℤ)
    (hlab : ∀ v, lab v ≠ 0 ∧ |lab v| ≤ n)
    (hanti : ∀ v, {v} ∈ T.boundary → lab (T.ν v) = -lab v) :
    ∃ u w, {u, w} ∈ T.K ∧ lab w = -lab u :=
  T.exists_complementary_edge lab hlab hanti

/-- **Theorem 2.3.2** (Tucker's lemma, a reformulation), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 36. Let `T` be a triangulation of `Bⁿ` that is antipodally symmetric on the boundary.
There is no map `λ : V(T) → V(◇ⁿ⁻¹)` that is a simplicial map of `T` into `◇ⁿ⁻¹` and is antipodal on
the boundary. -/
theorem theorem_2_3_2 {n : ℕ} {V : Type*} (T : BallTriangulation n V) :
    ¬ ∃ lab : V → ℤ, (∀ σ ∈ T.K, σ.image lab ∈ crossFaces n) ∧
      ∀ v, {v} ∈ T.boundary → lab (T.ν v) = -lab v :=
  T.not_exists_crossLabeling

end UsingBorsukUlam
