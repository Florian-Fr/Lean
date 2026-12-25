module

public import TopComb.CompactLie.HarmonicWeightCount
public import TopComb.Index.RotationSphereGenus

/-!
# The genus of the free part of the sphere of spherical harmonics

Let `n = 2m + 1`, `m ≥ 1`, and let `S(H(n, l))` be the unit sphere of the space of the harmonic
polynomials of degree `l` in `n` variables for an `SO(n)`-invariant inner product. The genus of the
set of the points with trivial isotropy group satisfies

`dim H(n, l) ≤ gen · (m (2m + 1) + 1) + 2m² + d(n, l)`,

where `d(n, l)` is the largest dimension of the fixed space of a rotation `≠ 1`
(A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Theorem 5.3).

* `TopComb.Harmonic.finrank_harmonics_le_genus`: this bound, for every orthogonal representation
  isomorphic to `H(n, l)`; such representations exist by `TopComb.Harmonic.exists_orthogonal_model`.
-/

@[expose] public section

noncomputable section

open Matrix Module

namespace TopComb.Harmonic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (σ : ι ≃ Option (Fin m × Bool))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : specialOrthogonalGroup ι ℝ →* (V ≃ₗᵢ[ℝ] V)}

include σ in
/-- **The genus of the free part of the sphere of spherical harmonics.** Let `ρ` be an orthogonal
representation of `SO(2m + 1)`, `m ≥ 1`, isomorphic to the representation on the harmonic
polynomials of degree `l`. The number `maxFixedDim m l` is the largest dimension of the fixed space
of a rotation `≠ 1`. -/
theorem finrank_harmonics_le_genus (hm : 0 < m) {l : ℕ} (e : V ≃ₗ[ℝ] harmonics ι ℝ l)
    (he : ∀ g v, e (ρ g v) = harmonicRep ι l g (e v)) :
    (finrank ℝ (harmonics ι ℝ l) : ℕ∞) ≤ PrincipalGenus.genus (specialOrthogonalGroup ι ℝ)
      (freeLocus (specialOrthogonalGroup ι ℝ) (RepSphere ρ)) * (m * (2 * m + 1) + 1 : ℕ) +
        (2 * m ^ 2 + maxFixedDim m l : ℕ) := by
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_differentiable_action e
  rw [← e.finrank_eq]
  refine BlockTorus.finrank_le_genus_freeLocus σ hm hΦ
    (fun g v => (hΦe g v).trans (by rw [← he, e.symm_apply_apply])) fun g hg => ?_
  refine le_trans ?_ ((isGreatest_finrank_fixedHarmonics σ hm l).2 ⟨g, hg, rfl⟩)
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (e.toLinearMap.restrict fun v hv => ?_)) fun v w h => ?_
  · change harmonicRep ι l g (e v) = e v
    rw [← he]
    exact congrArg e hv
  · exact Subtype.ext (e.injective (congrArg Subtype.val h))

end TopComb.Harmonic
