module

public import TopComb.TransformationGroups.KnotOrientations.OrientedPairs

/-!
# Orientations of `O(n)`-knot manifolds: Section VI.7

The discussion of orientations in G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 337.

Encodings. `O(n)`-knot manifolds `M` of dimension `2n + k`, pairs `(X, Σ)` with `dim X = k + 3` and
the relation `(M/G, M^G) ≅ (X, Σ)`, given by a map `φ : M → X` with `TopComb.IsKnotOrbitMap n Z φ`,
are those of `CompactTransformationGroups/ChapterVI/KnotManifolds.lean`; here `n ≥ 2` and `k ≥ 1`.
The page has `X = D^{k+3}`; the statements hold for all pairs of Theorem VI.7.2.

*Orientations* are given by the positive frames of the tangent spaces
(`TopComb.FixedOrientation`): `TopComb.TotalOrientation n k M` is the set of orientations of `M`,
`TopComb.FixedSetOrientation n k M` that of `M^G`, which is the fixed point set of `-1 ∈ O(n)`, and
`TopComb.OrbitOrientation k X` that of `X`. The orientation of `X` replaces that of `∂X`, and the
orientation of `Σ` is that of `M^G`, which `φ` maps diffeomorphically onto `Σ`.

*Frames.* A point `t : TopComb.KnotTubePoint n Z φ` is a tube `τ : ℂⁿ × N → M` of `M^G ≅ N` with the
corresponding tube `κ : (ℝ₊ × ℂ) × N → X`, a point `y` of `N` and a basis `c` of the tangent space
of `N` at `y`. It gives the frame `t.totalFrame`, `(e₁, i e₁, …, eₙ, i eₙ, c)`, of `M` at the fixed
point `t.point = τ(0, y)`, the frame `t.fixedFrame`, `c`, of `M^G` at this point, and the frame
`t.orbitFrame`, `(∂/∂p₀, 1, i, c)`, of `X` at `t.basePoint = κ(0, y)`.

*Triples.* `TopComb.KnotOrientation n Z φ` consists of orientations of `M`, `M^G` and `X` of which
the first is induced by the second if `n` is even, and by the third if `n` is odd. Equivalences
(`TopComb.KnotOrientation.IsEquivalent`) are equivariant diffeomorphisms that preserve the three
orientations. The induced map of the orbit spaces is smooth off `Σ` but need not be smooth at `Σ`,
so its effect on the orientation is read off at the points at which `φ` is a submersion.
Equivalences of the oriented pairs (`TopComb.KnotOrientation.IsPairEquivalent`) are diffeomorphisms
`X ≅ X'` that map `Σ` onto `Σ'` and preserve the orientations of `X` and `Σ`.

* `n` even, an orientation of `Σ` induces one of `M`: `remark_VI_7_orientation_even`.
* `n` odd, an orientation of `X` induces one of `M`: `remark_VI_7_orientation_odd`.
* The orientations of `M`, `M^G`, `M/G` and those of the pair; there are four:
  `remark_VI_7_four_orientations`.
* Oriented knot manifolds and oriented pairs up to equivalence:
  `remark_VI_7_oriented_correspondence`.
-/

@[expose] public section

noncomputable section

open Set Function Matrix MulAction Manifold TopComb

open scoped ContDiff Manifold

namespace CompactTransformationGroups

variable {n k : ℕ} {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {φ : M → X}

include I

/-- **Orientations of knot manifolds, `n` even** (p. 337). Let `n` be even. An orientation of
`Σ ≅ M^G` induces a canonical orientation of the `O(n)`-knot manifold `M`: there is exactly one
orientation of `M` such that for all tubes `ℂⁿ × N → M`, `N ≅ Σ`, a frame `c` of `Σ` is positive if
and only if the frame `(e₁, i e₁, …, eₙ, i eₙ, c)` of `M` is. -/
theorem remark_VI_7_orientation_even (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z) (hk : 1 ≤ k)
    (hn : 2 ≤ n) (he : Even n) (oF : FixedSetOrientation n k M) :
    ∃! o : TotalOrientation n k M, ∀ t : KnotTubePoint n Z φ,
      o.Positive t.point t.totalFrame ↔ oF.Positive t.point t.fixedFrame :=
  hφ.existsUnique_orientation_of_even I h (by omega) hn he oF

/-- **Orientations of knot manifolds, `n` odd** (p. 337). Let `n` be odd. An orientation of the
orbit space `X` induces an orientation of the `O(n)`-knot manifold `M`: there is exactly one
orientation of `M` such that for all tubes `ℂⁿ × N → M`, `(ℝ₊ × ℂ) × N → X` the frame
`(∂/∂p₀, 1, i, c)` of `X` is positive if and only if the frame `(e₁, i e₁, …, eₙ, i eₙ, c)` of `M`
is. -/
theorem remark_VI_7_orientation_odd (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z) (hk : 1 ≤ k)
    (hn : 2 ≤ n) (ho : Odd n) (oX : OrbitOrientation k X) :
    ∃! o : TotalOrientation n k M, ∀ t : KnotTubePoint n Z φ,
      o.Positive t.point t.totalFrame ↔ oX.Positive t.basePoint t.orbitFrame :=
  hφ.existsUnique_orientation_of_odd I h (by omega) hn ho oX

/-- **The four orientations of a knot manifold** (p. 337). The triples of orientations of `M`, `M^G`
and `M/G` that are related as above correspond one-one to the pairs of orientations of `X` and `Σ`,
and there are four of them. -/
theorem remark_VI_7_four_orientations (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z) (hk : 1 ≤ k)
    (hn : 2 ≤ n) :
    (Bijective fun o : KnotOrientation n Z φ ↦ (o.orbit, o.fixedSet)) ∧
      Nat.card (KnotOrientation n Z φ) = 4 :=
  ⟨hφ.bijective_orbit_fixedSet I h (by omega) hn, hφ.card_knotOrientation I h (by omega) hn⟩

/-- **Oriented knot manifolds correspond to oriented pairs** (p. 337). Two oriented `O(n)`-knot
manifolds, with oriented fixed point sets and oriented orbit spaces, are equivalent if and only if
their oriented pairs `(X, Σ)` and `(X', Σ')` are. By `theorem_VI_7_2_existence` and
`remark_VI_7_four_orientations` every oriented pair occurs. -/
theorem remark_VI_7_oriented_correspondence [I.Boundaryless] (hφ : IsKnotOrbitMap n Z φ)
    (h : IsKnotPair Z) (hk : 1 ≤ k) (hn : 2 ≤ n)
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M'] [IsManifold (𝓡 (2 * n + k)) ∞ M']
    [MulAction (orthogonalGroup (Fin n) ℝ) M']
    [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M']
    {X' : Type} [TopologicalSpace X'] [T2Space X'] [CompactSpace X']
    [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X'] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X']
    {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')} (h' : IsKnotPair Z') {φ' : M' → X'}
    (hφ' : IsKnotOrbitMap n Z' φ') (o : KnotOrientation n Z φ) (o' : KnotOrientation n Z' φ') :
    o.IsEquivalent o' ↔ o.IsPairEquivalent o' :=
  KnotOrientation.isEquivalent_iff I hφ hφ' h h' (by omega) hn

end CompactTransformationGroups
