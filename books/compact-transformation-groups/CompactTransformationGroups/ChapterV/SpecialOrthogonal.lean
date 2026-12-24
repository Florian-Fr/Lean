module

public import TopComb.TransformationGroups.SpecialOrthogonalOverDiskBrieskorn

/-!
# `SO(3)` on `Σ_k^5`, `W_k^5 ≈ S⁵`, `O(n + 1) ×_{O(n)} Σ_k^{2n-1}`: Exercises V.2 and V.7

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Exercise V.2 (p. 294) for `SO(3)`, Corollary V.9.3 (p. 275) for `n = 3`, and Exercise V.7
(p. 295).

Encodings.
* `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ` and `SO(3)` is
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, acting on `O(3)`-spaces through the inclusion
  `TopComb.specialToOrthogonal`.
* `Σ_k^{2n-1}` is `TopComb.SigmaSpace n k` (see
  `CompactTransformationGroups/ChapterISigmaSpaces.lean`); `Σ_k^5 = W_k^5` by Theorem V.9.2
  (`theorem_V_9_2`).
* `Σ_1^5 = S⁵` with the linear action of `SO(3)` is `TopComb.RoundSphere 3`, the unit sphere of
  `ℝ³ × ℝ³` with `g (u, v) = (g u, g v)` (`TopComb.SigmaSpace.oneEquiv`); `S⁵` is also the unit
  sphere of `ℝ⁶`. "Equivalent" is an `EquivariantHomeomorph`.
* `D²` is `Metric.closedBall (0 : ℂ) 1`, and the orbit space of `O(3)` is `Σ_k^5/O(3) ≈ D²` by the
  projection `(TopComb.sigmaSpaceOver _ k).proj` of Example V.6.3 (`example_V_6_3_sigma`).
* The Brieskorn variety `W_k^5` is `TopComb.Brieskorn (Fin.cons k (fun _ => 2))`:
  `z₀^k + z₁² + z₂² + z₃² = 0`, `|z| = 1` in `ℂ⁴` (as in `ChapterV/Brieskorn.lean`).
* In Exercise V.7, `O(n) ⊆ O(n + 1)` is the isotropy group of `e₀`, isomorphic to `O(n)` by
  `TopComb.stabilizerSphereMulEquiv`, and `X_k = O(n + 1) ×_{O(n)} Σ_k^{2n-1}` is
  `TopComb.TwistedSigma n k`; `Sⁿ × S^{2n-1}` is the product of the unit spheres of `ℝⁿ⁺¹` and
  `ℝ²ⁿ`.

* Exercise V.2 (for `SO(3)`): `exercise_V_2`.
* Corollary V.9.3 for `n = 3`: `corollary_V_9_3_three`.
* Exercise V.7: `exercise_V_7`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix TopComb

namespace CompactTransformationGroups

/-- **Exercise V.2** (Bredon, *Introduction to Compact Transformation Groups*, Exercise V.2,
p. 294), for `SO(3)`. Consider the `O(3)`-spaces `Σ_k^5` for `k` odd. The subgroup `SO(3)` is
transitive on each `O(3)`-orbit, and hence its orbit space is that of `O(3)`, which is `D²`. All of
these `SO(3)`-actions are equivalent to the linear action of `SO(3)` on `Σ_1^5 = S⁵`. -/
theorem exercise_V_2 {k : ℤ} (hk : Odd k) :
    (∀ z : SigmaSpace 3 k,
      orbit (specialOrthogonalGroup (Fin 3) ℝ) z = orbit (orthogonalGroup (Fin 3) ℝ) z) ∧
    (∃ e : orbitRel.Quotient (specialOrthogonalGroup (Fin 3) ℝ) (SigmaSpace 3 k) ≃ₜ
        closedBall (0 : ℂ) 1,
      ∀ z : SigmaSpace 3 k, e (Quotient.mk _ z) = (sigmaSpaceOver (by norm_num) k).proj z) ∧
    (∀ (g : specialOrthogonalGroup (Fin 3) ℝ) (x : RoundSphere 3),
      (g • x).val = (specialToOrthogonal 3 g • x.val.1, specialToOrthogonal 3 g • x.val.2)) ∧
    Nonempty (EquivariantHomeomorph (specialOrthogonalGroup (Fin 3) ℝ) (SigmaSpace 3 k)
      (SigmaSpace 3 1)) ∧
    Nonempty (EquivariantHomeomorph (specialOrthogonalGroup (Fin 3) ℝ) (SigmaSpace 3 k)
      (RoundSphere 3)) := by
  refine ⟨orbit_specialOrthogonal_sigmaSpace, ⟨specialOrbitHomeomorph k, fun z => rfl⟩,
    fun _ _ => rfl, ?_, nonempty_equivariantHomeomorph_sigmaSpace_roundSphere hk⟩
  exact nonempty_equivariantHomeomorph_sigmaSpace_special (by
    obtain ⟨m, rfl⟩ := hk
    exact ⟨-m, by ring⟩)

/-- **Corollary V.9.3** (Bredon, *Introduction to Compact Transformation Groups*, Corollary V.9.3,
p. 275), for `n = 3`. For `k` odd, `W_k^5` is homeomorphic to `S⁵`. -/
theorem corollary_V_9_3_three {k : ℕ} (hk : Odd k) :
    Nonempty (Brieskorn (Fin.cons k (fun _ => 2) : Fin 4 → ℕ) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :=
  nonempty_homeomorph_brieskorn_sphere hk

/-- **Exercise V.7** (Bredon, *Introduction to Compact Transformation Groups*, Exercise V.7,
p. 295). Consider the `O(n + 1)`-spaces `X_k = O(n + 1) ×_{O(n)} Σ_k^{2n-1}`. The `X_k` are
mutually equivalent for all odd `k` (respectively, for all even `k`). In particular,
`X_k ≈ Sⁿ × S^{2n-1}` for `k` odd. -/
theorem exercise_V_7 (n : ℕ) :
    (∀ k l : ℤ, Even (l - k) →
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin (n + 1)) ℝ) (TwistedSigma n k)
        (TwistedSigma n l))) ∧
    ∀ k : ℤ, Odd k →
      Nonempty (TwistedSigma n k ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) :=
  ⟨fun _ _ h => nonempty_equivariantHomeomorph_twistedSigma h,
    fun _ hk => nonempty_homeomorph_twistedSigma_sphere_prod hk⟩

end CompactTransformationGroups
