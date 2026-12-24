module

public import TopComb.TransformationGroups.SmoothKnots.Classification

/-!
# `O(n)`-knot manifolds: Section VI.7

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Lemma VI.7.1 (p. 333) and Theorem VI.7.2 (p. 335).

Encodings. Let `n ≥ 2`. The group `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ` with a smooth
structure `LieGroup I ∞ _`, and `M^G` is `MulAction.fixedPoints _ M`.

*Knot manifolds* (p. 333), `TopComb.IsKnotManifold n k M`. It is applied to a compact smooth
manifold `M` (Hausdorff, without boundary) of dimension `2n + k` with a smooth action of `O(n)`. The
orbits are fixed points, spheres `O(n)/O(n - 1)` or principal orbits `O(n)/O(n - 2)`; the orbit
space `M/G` is, as a topological space, a contractible manifold with boundary, of dimension `k + 3`,
the boundary consists of the singular orbits, and `M^G` is a nonempty connected orientable manifold
of dimension `k`, that is, of codimension two in the boundary. `TopComb.SmoothKnotManifold n k I` is
the type of all these manifolds, and two of them are equivalent if there is an equivariant
diffeomorphism between them.

*Pairs* `(X, Σ)` (p. 335), `TopComb.IsKnotPair`. Here `X` is a compact contractible smooth manifold
with boundary, of dimension `k + 3`, and `Σ` is a closed, connected, nonempty, orientable smooth
submanifold of `∂X` of dimension `k`, that is, of codimension two. `TopComb.KnotPair k` is the type
of all these pairs, and `(X, Σ)` and `(X', Σ')` are equivalent if there is a diffeomorphism
`X ≅ X'` that maps `Σ` onto `Σ'`.

*The relation* `(M/G, M^G) ≅ (X, Σ)` is given by a map `φ : M → X` with
`TopComb.IsKnotOrbitMap n Σ φ`. The map `φ` induces a homeomorphism `M/G ≅ X`, the orbits over `Σ`,
`∂X - Σ` and `X - ∂X` have the three types above, and `X` has the differentiable structure
described on p. 334: a function on an open subset of `X - Σ` is smooth if and only if its composite
with `φ` is smooth, and near `Σ` there are a tubular neighbourhood `ℂⁿ × N → M` of `M^G`, `N ≅ M^G`,
and a diffeomorphism of `(ℝ₊ × ℂ) × N` onto a neighbourhood of `Σ` in `X` such that `φ` corresponds
to `(z, y) ↦ (θ(z), y)`, where `θ : ℂⁿ → ℝ₊ × ℂ`, `θ(z) = (|z|⁴ - |w|², w)` with
`w = z₁² + ⋯ + zₙ²`, induces the homeomorphism `ℂⁿ/O(n) ≅ ℝ₊ × ℂ`.

Theorem VI.7.2 is stated for `k ≥ 1`, that is, `dim X ≥ 4`, and `Σ` nonempty. For `X = D³` and `Σ` a
point there is no knot manifold, by Theorem V.10.3 (p. 286).

* Lemma VI.7.1: `lemma_VI_7_1`.
* Theorem VI.7.2: `theorem_VI_7_2`, the bijection of the sets of classes. Its parts, for manifolds
  and pairs that are given by their structures, are `theorem_VI_7_2_pair` (every knot manifold has
  a pair), `theorem_VI_7_2_existence` (every pair occurs) and `theorem_VI_7_2_uniqueness` (`M ≅ M'`
  if and only if `(X, Σ) ≅ (X', Σ')`).
-/

@[expose] public section

noncomputable section

open Bundle Set Function Matrix MulAction Manifold TopComb

open scoped ContDiff Manifold

namespace CompactTransformationGroups

variable {n k : ℕ} {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]

/-! ### Lemma VI.7.1 -/

/-- **Lemma VI.7.1** (p. 333). Let `M` be an `O(n)`-knot manifold, `n ≥ 2`. The normal bundle of the
fixed point set `M^G` is a trivial `O(n)`-bundle with fibre `ℂⁿ`: let `ξ` be a smooth `O(n)`-vector
bundle over a manifold `A` with an invariant inner product `γ`, and let `φ : E(ξ) → M` be an open
invariant tube of the embedding `f : A → M` with image `M^G`. There is a diffeomorphism
`Θ : E(ξ) ≅ A × ℂⁿ` over `A` that is equivariant and a linear isometry on every fibre. -/
theorem lemma_VI_7_1 {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M]
    [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (hM : IsKnotManifold n k M) (hn : 2 ≤ n)
    {A : Type} [TopologicalSpace A] [T2Space A] [SigmaCompactSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A] [IsManifold (𝓡 k) ∞ A]
    [MulAction (orthogonalGroup (Fin n) ℝ) A]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ξ : A → Type} [TopologicalSpace (TotalSpace F ξ)]
    [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
    [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ (𝓡 k)]
    [MulAction (orthogonalGroup (Fin n) ℝ) (TotalSpace F ξ)]
    (hξ : IsSmoothGVectorBundle I (𝓡 k) (orthogonalGroup (Fin n) ℝ) F ξ)
    {γ : ContMDiffRiemannianMetric (𝓡 k) ∞ F ξ}
    (hγ : IsInvariantMetric (orthogonalGroup (Fin n) ℝ) γ)
    {f : A → M} (hf : range f = fixedPoints (orthogonalGroup (Fin n) ℝ) M)
    {φ : TotalSpace F ξ → M}
    (hφ : IsInvariantTube (orthogonalGroup (Fin n) ℝ) (𝓡 k) (𝓡 (2 * n + k)) f φ) :
    ∃ Θ : TotalSpace F ξ ≃ₘ⟮(𝓡 k).prod 𝓘(ℝ, F), (𝓡 k).prod 𝓘(ℝ, FramePair n)⟯
        (A × FramePair n),
      (∀ p, (Θ p).1 = p.proj) ∧ (∀ x, IsLinearMap ℝ fun v : ξ x ↦ (Θ ⟨x, v⟩).2) ∧
        (∀ (g : orthogonalGroup (Fin n) ℝ) p, (Θ (g • p)).2 = g • (Θ p).2) ∧
          ∀ x v w, inner ℝ (Θ ⟨x, v⟩).2.1 (Θ ⟨x, w⟩).2.1 +
            inner ℝ (Θ ⟨x, v⟩).2.2 (Θ ⟨x, w⟩).2.2 = γ.inner x v w :=
  hM.exists_trivialization hn hf hξ hγ hφ

/-! ### Theorem VI.7.2 -/

/-- **Theorem VI.7.2** (p. 335). Let `n ≥ 2`, and let `dim X = k + 3 ≥ 4`. There is a one-one
correspondence between the `O(n)`-knot manifolds `M` of dimension `2n + k`, up to equivariant
diffeomorphism, and the pairs `(X, Σ)`, up to diffeomorphism of pairs, where `X` is a compact
contractible smooth manifold of dimension `k + 3` with boundary and `Σ` is a closed connected
orientable submanifold of codimension two of `∂X`: the class of `M` corresponds to the class of
`(X, Σ)` if and only if `(M/G, M^G) ≅ (X, Σ)`. -/
theorem theorem_VI_7_2 [I.Boundaryless] (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ∃ Ψ : Quotient (SmoothKnotManifold.instSetoid n k I) ≃ Quotient (KnotPair.instSetoid k),
      ∀ (M : SmoothKnotManifold n k I) (P : KnotPair k), Ψ ⟦M⟧ = ⟦P⟧ ↔
        ∃ φ : M.Carrier → P.Carrier, IsKnotOrbitMap n P.submanifold φ :=
  SmoothKnotManifold.exists_equiv_classes n k I hk hn

section Parts

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}

include I

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [TopologicalSpace X] in
/-- **Theorem VI.7.2, the pair of a knot manifold** (p. 334). The orbit space `X = M/G` of an
`O(n)`-knot manifold `M` has a smooth structure as a manifold with boundary such that
`(M/G, M^G)`, with the orbit map, is a pair `(X, Σ)`. -/
theorem theorem_VI_7_2_pair [I.Boundaryless] (hM : IsKnotManifold n k M) (hn : 2 ≤ n) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace (k + 2 + 1))
        (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M))
      (_ : IsManifold (𝓡∂ (k + 2 + 1)) ∞ (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M))
      (_ : T2Space (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M))
      (Z : Set ((𝓡∂ (k + 2 + 1)).boundary (orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M))),
      IsKnotPair Z ∧
        IsKnotOrbitMap n Z (Quotient.mk _ : M → orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) M) :=
  hM.exists_isKnotOrbitMap I hn

omit I in
/-- **Theorem VI.7.2, existence** (p. 335). Every pair `(X, Σ)` with `dim X = k + 3 ≥ 4` is the pair
of an `O(n)`-knot manifold `M` of dimension `2n + k`. -/
theorem theorem_VI_7_2_existence (h : IsKnotPair Z) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (I : ModelWithCorners ℝ EG HG) [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M)
      (_ : IsManifold (𝓡 (2 * n + k)) ∞ M) (_ : MulAction (orthogonalGroup (Fin n) ℝ) M)
      (_ : ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M) (φ : M → X),
      IsKnotManifold n k M ∧ IsKnotOrbitMap n Z φ :=
  h.exists_isKnotOrbitMap (by omega) hn I

/-- **Theorem VI.7.2, uniqueness** (p. 335). Let `M` and `M'` be `O(n)`-knot manifolds with the
pairs `(X, Σ)` and `(X', Σ')`, where `dim X = k + 3 ≥ 4`. There is an equivariant diffeomorphism
`M ≅ M'` if and only if there is a diffeomorphism `X ≅ X'` that maps `Σ` onto `Σ'`. -/
theorem theorem_VI_7_2_uniqueness [I.Boundaryless] (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hM : IsKnotManifold n k M) (h : IsKnotPair Z) {φ : M → X} (hφ : IsKnotOrbitMap n Z φ)
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M'] [IsManifold (𝓡 (2 * n + k)) ∞ M']
    [MulAction (orthogonalGroup (Fin n) ℝ) M']
    [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M']
    {X' : Type} [TopologicalSpace X'] [T2Space X'] [CompactSpace X']
    [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X'] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X']
    {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')} (h' : IsKnotPair Z') {φ' : M' → X'}
    (hφ' : IsKnotOrbitMap n Z' φ') :
    (∃ F : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M',
      ∀ (g : orthogonalGroup (Fin n) ℝ) (x : M), F (g • x) = g • F x) ↔
    ∃ e : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X',
      e '' (Subtype.val '' Z) = Subtype.val '' Z' := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · exact hφ.exists_diffeomorph_pair I hM hn (hφ'.comp_equivariant F hF) h.isClosed h'.isClosed
  · exact hφ.exists_diffeomorph_of_pair I hφ' h (by omega) hn e he

end Parts

end CompactTransformationGroups
