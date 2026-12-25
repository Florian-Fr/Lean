module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.SemifreeSpheres.HomotopySpheres

/-!
# Semifree circle actions on homotopy spheres

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section VI.9: Corollaries VI.9.2 and VI.9.3 (p. 350).

Encodings. The homotopy sphere `Σⁿ` is a compact Hausdorff smooth manifold `M` of dimension `n`,
without boundary, that is homotopy equivalent to `Sⁿ`. A smooth action of `S¹` on it is
`ContMDiffSMul (𝓡 1) (𝓡 n) ∞ Circle M`; it is semifree if each point is fixed by the group or has
trivial isotropy group. The action is supposed to be not trivial (`hne`), as the page has a proper
subset as fixed point set.

A twisted `k`-sphere is the union of two disks `Dᵏ` that are glued by a diffeomorphism of the
boundary spheres. The fixed point set is given in this form: it is the union of the images of two
smooth embeddings `i₀` and `i₁` of the closed unit ball of `ℝᵏ`, a manifold with boundary, and the
intersection of the two images is the image of the boundary sphere under each of them. The gluing
map is then `i₁⁻¹ ∘ i₀`. For `k = 0`, in which case the fixed point set consists of two points,
there are separate statements, since the half space of dimension `0` is not a model of manifolds
with boundary in Mathlib.

The representation `StandardRep r k` is `ℂʳ × ℝᵏ` with the Euclidean norm; `S¹` acts by complex
multiplication on the first factor. Its closed unit ball is the disk `D_kⁿ` of the page,
`n = 2r + k`. The equivalence of the action with `D_kⁿ ∪_φ D_kⁿ` is expressed by the two embedded
disks: there are equivariant smooth embeddings `j₀` and `j₁` of `D_kⁿ` that cover `M`, and
`j₀ x = j₁ y` holds exactly if `x` is a point of the boundary sphere and `y = φ x`, where `φ` is an
equivariant diffeomorphism of the boundary sphere.

The orthogonal action on `Sⁿ` in Corollary VI.9.3 is that on the unit sphere of `ℂʳ × ℝᵏ⁺¹`, the
boundary of `D_{k+1}ⁿ⁺¹`, transported to `ℝⁿ⁺¹` by a linear isometry `e`; its fixed point set is a
great `k`-sphere. The point outside of which the equivalence is a diffeomorphism is a fixed point.
-/

@[expose] public section

noncomputable section

open Set Metric Module TopComb Manifold ContinuousMap
open TopComb.SemifreeSpheres (StandardRep)

open scoped ContDiff Manifold

namespace CompactTransformationGroups

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) (𝓡 n) ∞ Circle M]

/-- **Corollary VI.9.2** (p. 350), for `k ≥ 1`. Let `S¹` act smoothly and semifreely on a homotopy
`n`-sphere `M`, `n ≥ 7`, with a twisted `k`-sphere as fixed point set. The action is smoothly
equivalent to `D_kⁿ ∪_φ D_kⁿ`: `M` is the union of two equivariantly and smoothly embedded copies of
`D_kⁿ`, `n = 2r + k`, that are glued by an equivariant diffeomorphism `φ` of the boundary sphere. -/
theorem corollary_VI_9_2 (hn : 7 ≤ n)
    (hS : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hsemi : ∀ x : M, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : M), g • x ≠ x)
    {k : ℕ} [NeZero k] {i₀ i₁ : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → M}
    (h₀ : IsSmoothEmbedding (𝓡∂ k) (𝓡 n) ∞ i₀) (h₁ : IsSmoothEmbedding (𝓡∂ k) (𝓡 n) ∞ i₁)
    (hfix : ∀ x, (∀ g : Circle, g • x = x) ↔ x ∈ range i₀ ∪ range i₁)
    (hm₀ : range i₀ ∩ range i₁ = i₀ '' {y | ‖(y : EuclideanSpace ℝ (Fin k))‖ = 1})
    (hm₁ : range i₀ ∩ range i₁ = i₁ '' {y | ‖(y : EuclideanSpace ℝ (Fin k))‖ = 1}) :
    ∃ (r : ℕ) (_ : Fact (finrank ℝ (StandardRep r k) = n))
      (_ : Fact (finrank ℝ (StandardRep r k) = n - 1 + 1))
      (j₀ j₁ : closedBall (0 : StandardRep r k) 1 → M)
      (φ : sphere (0 : StandardRep r k) 1 ≃ₘ^∞⟮𝓡 (n - 1), 𝓡 (n - 1)⟯
        sphere (0 : StandardRep r k) 1),
      n = 2 * r + k ∧ IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞ j₀ ∧ IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞ j₁ ∧
      (∀ (g : Circle) x, j₀ (g • x) = g • j₀ x) ∧ (∀ (g : Circle) x, j₁ (g • x) = g • j₁ x) ∧
      (∀ (g : Circle) x, φ (g • x) = g • φ x) ∧ range j₀ ∪ range j₁ = univ ∧
      ∀ x y, j₀ x = j₁ y ↔ ∃ s : sphere (0 : StandardRep r k) 1,
        (x : StandardRep r k) = s ∧ (y : StandardRep r k) = φ s := by
  obtain ⟨_, _, _, _, h, -, -⟩ := SemifreeSpheres.exists_isTwistedSphere h₀ h₁ hfix hm₀ hm₁
  exact h.exists_union_of_disks hn hS hsemi hne

/-- **Corollary VI.9.2** (p. 350), for `k = 0`. A smooth semifree action of `S¹` on a homotopy
`n`-sphere, `n ≥ 7`, with exactly two fixed points is smoothly equivalent to `D₀ⁿ ∪_φ D₀ⁿ`. -/
theorem corollary_VI_9_2_twoFixedPoints (hn : 7 ≤ n)
    (hS : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hsemi : ∀ x : M, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : M), g • x ≠ x)
    {x₀ x₁ : M} (h01 : x₀ ≠ x₁)
    (hfix : ∀ x : M, (∀ g : Circle, g • x = x) ↔ x = x₀ ∨ x = x₁) :
    ∃ (r : ℕ) (_ : Fact (finrank ℝ (StandardRep r 0) = n))
      (_ : Fact (finrank ℝ (StandardRep r 0) = n - 1 + 1))
      (j₀ j₁ : closedBall (0 : StandardRep r 0) 1 → M)
      (φ : sphere (0 : StandardRep r 0) 1 ≃ₘ^∞⟮𝓡 (n - 1), 𝓡 (n - 1)⟯
        sphere (0 : StandardRep r 0) 1),
      n = 2 * r ∧ IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞ j₀ ∧ IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞ j₁ ∧
      (∀ (g : Circle) x, j₀ (g • x) = g • j₀ x) ∧ (∀ (g : Circle) x, j₁ (g • x) = g • j₁ x) ∧
      (∀ (g : Circle) x, φ (g • x) = g • φ x) ∧ range j₀ ∪ range j₁ = univ ∧
      ∀ x y, j₀ x = j₁ y ↔ ∃ s : sphere (0 : StandardRep r 0) 1,
        (x : StandardRep r 0) = s ∧ (y : StandardRep r 0) = φ s :=
  (SemifreeSpheres.isTwistedSphere_of_fixedPoints h01 hfix).exists_union_of_disks hn hS hsemi hne

omit [NeZero n] in
/-- **Corollary VI.9.3** (p. 350), for `k ≥ 1`. Let `S¹` act smoothly and semifreely on a homotopy
`n`-sphere `M`, `n ≥ 7`, with a twisted `k`-sphere as fixed point set. An equivariant homeomorphism
`F` carries `M` onto `Sⁿ` with an orthogonal action. It restricts to a diffeomorphism between the
complement of a point `p` and the complement of `F p`. -/
theorem corollary_VI_9_3 (hn : 7 ≤ n)
    (hS : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hsemi : ∀ x : M, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : M), g • x ≠ x)
    {k : ℕ} [NeZero k] {i₀ i₁ : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → M}
    (h₀ : IsSmoothEmbedding (𝓡∂ k) (𝓡 n) ∞ i₀) (h₁ : IsSmoothEmbedding (𝓡∂ k) (𝓡 n) ∞ i₁)
    (hfix : ∀ x, (∀ g : Circle, g • x = x) ↔ x ∈ range i₀ ∪ range i₁)
    (hm₀ : range i₀ ∩ range i₁ = i₀ '' {y | ‖(y : EuclideanSpace ℝ (Fin k))‖ = 1})
    (hm₁ : range i₀ ∩ range i₁ = i₁ '' {y | ‖(y : EuclideanSpace ℝ (Fin k))‖ = 1}) :
    ∃ (r : ℕ) (e : StandardRep r (k + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (F : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p : M),
      n = 2 * r + k ∧
      (∀ (g : Circle) x, (F (g • x) : EuclideanSpace ℝ (Fin (n + 1))) = e (g • e.symm (F x))) ∧
      (∀ g : Circle, g • p = p) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ F {p}ᶜ ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ F.symm {F p}ᶜ := by
  obtain ⟨_, _, _, _, h, -, -⟩ := SemifreeSpheres.exists_isTwistedSphere h₀ h₁ hfix hm₀ hm₁
  exact h.exists_homeomorph_orthogonal hn hS hsemi hne

omit [NeZero n] in
/-- **Corollary VI.9.3** (p. 350), for `k = 0`. A smooth semifree action of `S¹` on a homotopy
`n`-sphere, `n ≥ 7`, with exactly two fixed points is topologically equivalent to an orthogonal
action on `Sⁿ`, by an equivariant homeomorphism that is a diffeomorphism outside a point. -/
theorem corollary_VI_9_3_twoFixedPoints (hn : 7 ≤ n)
    (hS : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hsemi : ∀ x : M, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : M), g • x ≠ x)
    {x₀ x₁ : M} (h01 : x₀ ≠ x₁)
    (hfix : ∀ x : M, (∀ g : Circle, g • x = x) ↔ x = x₀ ∨ x = x₁) :
    ∃ (r : ℕ) (e : StandardRep r (0 + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (F : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p : M),
      n = 2 * r ∧
      (∀ (g : Circle) x, (F (g • x) : EuclideanSpace ℝ (Fin (n + 1))) = e (g • e.symm (F x))) ∧
      (∀ g : Circle, g • p = p) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ F {p}ᶜ ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ F.symm {F p}ᶜ :=
  (SemifreeSpheres.isTwistedSphere_of_fixedPoints h01 hfix).exists_homeomorph_orthogonal
    hn hS hsemi hne

end CompactTransformationGroups
