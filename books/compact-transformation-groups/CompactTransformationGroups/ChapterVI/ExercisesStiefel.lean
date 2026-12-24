module

public import CompactTransformationGroups.Basic
public import TopComb.KTheory.FixedPointRepresentations.InvolutionStiefel

/-!
# Exercises for Chapter VI: involutions on Stiefel manifolds

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Exercises for Chapter VI (p. 367).

Encodings.

* The Stiefel manifold `V_{n,2}` is `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 2`, the space of the
  orthonormal pairs of vectors in `ℝⁿ`, with the smooth structure of the level set
  `⟨v₀, v₀⟩ = 1, ⟨v₁, v₁⟩ = 1, ⟨v₀, v₁⟩ = 0` in `(ℝⁿ)²`. Its model space is `ℝ^{2 n - 3}`, written
  `Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (2 + 1).choose 2) → ℝ`.
* A fixed point `x` of the involution `T` is isolated if it has a neighbourhood `U` in the manifold
  which contains no other fixed point.

Results.

* Exercise VI.10: `exercise_VI_10`, and `exercise_VI_10_diffeomorph` for a manifold which is
  diffeomorphic to `V_{n,2}`.
-/

@[expose] public section

open Function Module TopComb Topology
open scoped Manifold ContDiff

namespace CompactTransformationGroups

/-- **Exercise VI.10** (p. 367). Let `T` be a smooth involution of the Stiefel manifold `V_{n,2}`,
`n ≥ 10`, with an isolated fixed point `x`. Then all fixed points of `T` are isolated. -/
theorem exercise_VI_10 {n : ℕ} (hn : 10 ≤ n)
    {T : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 2 →
      TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 2}
    (hs : ContMDiff 𝓘(ℝ, Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (2 + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (2 + 1).choose 2) → ℝ) ∞ T)
    (hT : Involutive T) {x : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 2} (hx : T x = x)
    (hiso : ∃ U ∈ 𝓝 x, ∀ z ∈ U, T z = z → z = x) :
    ∀ y, T y = y → ∃ U ∈ 𝓝 y, ∀ z ∈ U, T z = z → z = y :=
  fun _ hy => isolated_fixedPoints_stiefel_two hn hs hT hx hiso hy

/-- **Exercise VI.10** (p. 367), for a smooth manifold `M` with a diffeomorphism
`Φ : M ≅ V_{n,2}`, `n ≥ 10`: if a smooth involution `T` of `M` has an isolated fixed point `x`, then
all fixed points of `T` are isolated. -/
theorem exercise_VI_10_diffeomorph {n : ℕ} (hn : 10 ≤ n) {EM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    (Φ : M ≃ₘ⟮IM, 𝓘(ℝ, Fin (2 * finrank ℝ (EuclideanSpace ℝ (Fin n)) - (2 + 1).choose 2) → ℝ)⟯
      TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 2) {T : M → M} (hs : ContMDiff IM IM ∞ T)
    (hT : Involutive T) {x : M} (hx : T x = x) (hiso : ∃ U ∈ 𝓝 x, ∀ z ∈ U, T z = z → z = x) :
    ∀ y, T y = y → ∃ U ∈ 𝓝 y, ∀ z ∈ U, T z = z → z = y :=
  fun _ hy => isolated_fixedPoints_of_diffeomorph_stiefel_two hn Φ hs hT hx hiso hy

end CompactTransformationGroups
