module

public import TopComb.TransformationGroups.LensSpaceSigma
public import TopComb.TransformationGroups.LensSpaceBrieskornOrbit
public import TopComb.TransformationGroups.LensSpaceBrieskornZero

/-!
# Lens spaces, `Σ_k^3` and `W_k^{2n-1}`: Sections V.6 and V.9, Exercise V.4

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): the last assertion of Corollary V.9.3 (p. 275), the first part of Exercise V.4 (p. 294),
and the facts on lens spaces used for Theorem V.6.4 (pp. 53 and 260) and Theorem V.9.2 (p. 275).

Encodings.
* The lens space `L(k, 1)`, `k ≥ 1`, is TauCeti's `TauCeti.LensSpace k ![1, 1]`, the quotient of
  `S³ ⊆ ℂ²` by `ζ (a, b) = (ζ a, ζ b)`, `ζ^k = 1`.
* `H₁(X; ℤ)` is integral singular homology `TopComb.SingularH₁ X`.
* `Σ_k^{2n-1}` is `TopComb.SigmaSpace n k`, the adjunction space `S^{n-1} × Dⁿ ∪_{φ^k} S^{n-1} × Dⁿ`
  (p. 50); `S²` is the unit sphere of `ℝ³`.
* The Brieskorn variety `W_a^{2n-1}` is `TopComb.Brieskorn a` (as in `ChapterV/Brieskorn.lean`).
  As an `O(n)`-space, `W_k^{2n-1}` is `TopComb.OrthBrieskorn n k 1`, the points
  `(z₀, z) ∈ ℂ × ℂⁿ` with `|z₀|² + ‖z‖² = 1` and `z₀^k + z₁² + ⋯ + zₙ² = 0`, `O(n)` acting on `z`
  as a subgroup of `U(n)`; `TopComb.orthBrieskornHomeomorph` identifies it with
  `W_{(k, 2, …, 2)}`. The `O(n)`-space `W_0^{2n-1}` of Exercise V.4 is `TopComb.WZero n`, the
  points `(z₀, x, y) ∈ ℂ × ℝⁿ × ℝⁿ` (`zⱼ = xⱼ + i yⱼ`) with `1 + z₁² + ⋯ + zₙ² = 0` and
  `|z₀|² + ‖z‖² = 2`, `O(n)` acting by `A(z₀, x, y) = (z₀, Ax, Ay)`.
* `D²` is `Metric.closedBall (0 : ℂ) 1`; an `O(n)`-space over `D²` with isotropy types `O(n - 1)`
  on `S¹` and `O(n - 2)` on the interior is a `TopComb.SpaceOver (TopComb.diskOrbitStructure n)`,
  `O(n - r)` being `TopComb.orthogonalStabilizer n r`.
* In Exercise V.4, `n = m + 1`, `O(n - 1) ⊆ O(n)` is the isotropy group of `e₀`, isomorphic to
  `O(n - 1)` by `TopComb.stabilizerSphereMulEquiv` (a matrix fixing `e₀` is `1 ⊕ B`), and `Sⁿ` is
  `TopComb.ComplexProdSphere m = {(c, v) ∈ ℂ × ℝⁿ⁻¹ | |c|² + ‖v‖² = 1}` with `1 ⊕ B` acting by
  `(c, v) ↦ (c, B v)`, the action of `O(n - 1) ⊆ O(n + 1)` on `Sⁿ ⊆ ℝ² × ℝⁿ⁻¹`. `O(n) ×_{O(n-1)} Sⁿ`
  is `TopComb.TwistedProduct`, and "as `O(n)`-spaces" is an equivariant homeomorphism.

* Corollary V.9.3, last assertion: `corollary_V_9_3_lensSpace`.
* Exercise V.4, first part: `exercise_V_4_brieskorn`.
* For Theorem V.6.4: `sigmaSpace_three_lensSpace`.
* For Theorem V.9.2: `brieskorn_spaceOver_disk`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix TopComb TauCeti

namespace CompactTransformationGroups

/-- **Corollary V.9.3** (p. 275), last assertion: `W_k^3 ≈ L(k, 1)`, here for `k ≥ 1`. -/
theorem corollary_V_9_3_lensSpace (k : ℕ) [NeZero k] :
    Nonempty (Brieskorn (![k, 2, 2] : Fin 3 → ℕ) ≃ₜ LensSpace k ![1, 1]) :=
  ⟨(lensSpaceHomeomorphBrieskorn k).symm⟩

/-- **Exercise V.4** (p. 294), first part, `n = m + 1`. The `O(n)`-space `W_0^{2n-1}` consists of
the points `z ∈ ℂⁿ⁺¹` with `1 + z₁² + ⋯ + zₙ² = 0` and `‖z‖² = 2`, written `(z₀, x, y)` with
`zⱼ = xⱼ + i yⱼ` for `j ≥ 1`. The map `(z₀, x, y) ↦ (1, 0, y/‖y‖)` is an equivariant retraction
onto an orbit, and `W_0^{2n-1}` is equivalent, as an `O(n)`-space, to `O(n) ×_{O(n-1)} Sⁿ`, with
`O(n - 1) ⊆ O(n + 1)` acting on `Sⁿ`. -/
theorem exercise_V_4_brieskorn (m : ℕ) :
    ((∀ p : WZero (m + 1), (wZeroRetraction p).val = (1, 0, ‖p.y‖⁻¹ • p.y)) ∧
      Continuous (wZeroRetraction (m := m)) ∧
      (∀ (A : orthogonalGroup (Fin (m + 1)) ℝ) (p : WZero (m + 1)),
        wZeroRetraction (A • p) = A • wZeroRetraction p) ∧
      (∀ p : WZero (m + 1), wZeroRetraction (wZeroRetraction p) = wZeroRetraction p) ∧
      range (wZeroRetraction (m := m)) =
        orbit (orthogonalGroup (Fin (m + 1)) ℝ) (wZeroBase m)) ∧
    ∃ e : WZero (m + 1) ≃ₜ
        TwistedProduct (stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m))
          (ComplexProdSphere m),
      ∀ (A : orthogonalGroup (Fin (m + 1)) ℝ) p, e (A • p) = A • e p :=
  ⟨⟨val_wZeroRetraction, isRetraction_wZero⟩, nonempty_equivariantHomeomorph_wZero⟩

/-- **`Σ_k^3 ≈ L(k, 1)`** (p. 53 and p. 260, used for Theorem V.6.4): the lens space `L(k, 1)`, as a
quotient of `S³`, is the space `Σ_k^3` of Section I.7. For `k ≥ 1`, `Σ_k^3 ≈ L(k, 1)` and
`H₁(Σ_k^3; ℤ) ≈ ℤ_k`; for `k = 0`, `Σ_0^3 ≈ S¹ × S²` and `H₁(Σ_0^3; ℤ) ≈ ℤ`. -/
theorem sigmaSpace_three_lensSpace :
    (∀ (k : ℕ) [NeZero k], Nonempty (SigmaSpace 2 k ≃ₜ LensSpace k ![1, 1]) ∧
      Nonempty (SingularH₁ (SigmaSpace 2 k) ≃+ ZMod k)) ∧
    Nonempty (SigmaSpace 2 0 ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Nonempty (SingularH₁ (SigmaSpace 2 0) ≃+ ℤ) :=
  ⟨fun k _ => ⟨nonempty_homeomorph_sigmaSpace_lensSpace k,
      nonempty_addEquiv_singularH₁_sigmaSpace k⟩,
    nonempty_homeomorph_sigmaSpace_zero, nonempty_addEquiv_singularH₁_sigmaSpace_zero⟩

/-- **`W_k^{2n-1}` is an `O(n)`-space over `D²`** (p. 275, used for Theorem V.9.2): for `n ≥ 2`
and `k ≥ 1` its isotropy types are `O(n - 1)` over `S¹` and `O(n - 2)` over the interior, and the
orbit of `(z₀, z)` lies over `(|z₀| + |z₀|^{k-1}) z₀`; it is homeomorphic to `W_{(k, 2, …, 2)}`, and `W_k^3 ≈ L(k, 1)`. -/
theorem brieskorn_spaceOver_disk {n k : ℕ} (hn : 2 ≤ n) [NeZero k] :
    (∃ s : SpaceOver (diskOrbitStructure n) (OrthBrieskorn n k 1),
      ∀ w, (s.proj w : ℂ) = orthRadial k w.1.1) ∧
    Nonempty (OrthBrieskorn n k 1 ≃ₜ Brieskorn (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ)) ∧
    Nonempty (OrthBrieskorn 2 k 1 ≃ₜ LensSpace k ![1, 1]) :=
  ⟨⟨orthBrieskornSpaceOver hn (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)),
      orthBrieskornSpaceOver_proj hn _⟩,
    ⟨orthBrieskornHomeomorph n k⟩, nonempty_homeomorph_orthBrieskorn_lensSpace k⟩

end CompactTransformationGroups
