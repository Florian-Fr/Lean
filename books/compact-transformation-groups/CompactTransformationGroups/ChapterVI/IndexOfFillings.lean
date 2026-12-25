module

public import TopComb.CircleBoundaryIndex.SphereFillings

/-!
# Chapter VI, Section 9: the index of parallelizable fillings of a circle action

Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.9.4 (p. 350): if a non-trivial
smooth circle action on a homotopy sphere `Σ` of dimension `4n - 1` is the boundary of an action on
a parallelizable manifold `W`, then the index `τ(W)` is an invariant of the action on `Σ`.

Encodings:

* The homotopy sphere is a closed smooth manifold `S` of dimension `m`, `m + 1 = 4n`, with a
  homotopy equivalence `S ≃ₕ Sᵐ`. Its orientation is a `TauCeti.HomologicalOrientation`, with the
  fundamental class `[S] ∈ H_m(S; ℤ)`.
* `TopComb.IsParallelizable`: the tangent bundle is trivial.
* `TopComb.FramedManifolds.IsCircleFilling o i w`: `W` is a compact smooth circle manifold with
  boundary, `i : S → W` is an equivariant smooth embedding onto `∂W`, and `w ∈ H_{m+1}(W, ∂W; ℤ)`
  is a fundamental class (the orientation of `W`) with `∂w = i_*[S]`.
* `TopComb.FramedManifolds.fillingIndex`: the index `τ(W)` of the form `(a, b) ↦ ⟨a ∪ b, w⟩` on
  `H²ⁿ(W, ∂W; ℝ)`.

`W` is compact and it need not be connected. The actions need not be semifree.

Results:

* Theorem VI.9.4: `theorem_VI_9_4`, for fillings of two homotopy spheres with an equivariant
  orientation preserving diffeomorphism; `theorem_VI_9_4_of_eq`, for two fillings of one action.
-/

@[expose] public section

noncomputable section

open Metric TauCeti

open scoped Manifold ContDiff

open TopComb TopComb.FramedManifolds

namespace CompactTransformationGroups

/-- **Theorem VI.9.4** (p. 350). Let `S` and `S'` be closed oriented smooth manifolds of dimension
`4n - 1` with smooth circle actions, let `S` be a homotopy sphere and let its action be non-trivial.
Let `φ : S → S'` be an equivariant diffeomorphism that preserves the orientations. If `W` and `W'`
are parallelizable compact oriented smooth circle manifolds with `∂W = S` and `∂W' = S'`, as
oriented circle manifolds, then `τ(W) = τ(W')`: the index is an invariant of the action on the
homotopy sphere. -/
theorem theorem_VI_9_4 {m n : ℕ} (hm : m + 1 = 4 * n)
    {S S' : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
    [MulAction Circle S] [ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S]
    [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S'] [IsManifold (𝓡 m) ∞ S']
    [MulAction Circle S'] [ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S']
    (hS : Nonempty (ContinuousMap.HomotopyEquiv S
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m)
    (o' : HomologicalOrientation S' (EuclideanSpace ℝ (Fin m)) m)
    (hne : ∃ (g : Circle) (x : S), g • x ≠ x)
    (φ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ S') (hφ : ∀ (g : Circle) (x : S), φ (g • x) = g • φ x)
    (hφo : o.mapFundamentalClass (by simp) ⟨φ, φ.continuous⟩ = o'.fundamentalClass (by simp))
    {W W' : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    [MulAction Circle W] [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W]
    [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W'] [IsManifold (𝓡∂ (m + 1)) ∞ W']
    [MulAction Circle W'] [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W']
    {i : S → W} {w} (hW : IsCircleFilling o i w)
    {i' : S' → W'} {w'} (hW' : IsCircleFilling o' i' w')
    (hT : haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W)
    (hT' : haveI : IsManifold (𝓡∂ (m + 1)) 1 W' := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W') :
    fillingIndex hm w = fillingIndex hm w' :=
  fillingIndex_eq_of_diffeomorph hm hS o o' hne φ hφ hφo hW hW' hT hT'

/-- **Theorem VI.9.4** (p. 350), for two fillings of the same action: let `S` be an oriented
homotopy sphere of dimension `4n - 1` with a non-trivial smooth circle action. If `W` and `W'` are
parallelizable compact oriented smooth circle manifolds with the oriented equivariant boundary `S`,
then `τ(W) = τ(W')`. -/
theorem theorem_VI_9_4_of_eq {m n : ℕ} (hm : m + 1 = 4 * n)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
    [MulAction Circle S] [ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S]
    (hS : Nonempty (ContinuousMap.HomotopyEquiv S
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m)
    (hne : ∃ (g : Circle) (x : S), g • x ≠ x)
    {W W' : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    [MulAction Circle W] [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W]
    [TopologicalSpace W'] [T2Space W'] [CompactSpace W']
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W'] [IsManifold (𝓡∂ (m + 1)) ∞ W']
    [MulAction Circle W'] [ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W']
    {i : S → W} {w} (hW : IsCircleFilling o i w)
    {i' : S → W'} {w'} (hW' : IsCircleFilling o i' w')
    (hT : haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W)
    (hT' : haveI : IsManifold (𝓡∂ (m + 1)) 1 W' := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W') :
    fillingIndex hm w = fillingIndex hm w' :=
  fillingIndex_eq hm hS o hne hW hW' hT hT'

end CompactTransformationGroups
