module

public import TopComb.CircleBoundaryIndex.Fillings

@[expose] public section

/-!
# Homotopy spheres that bound parallelizable manifolds

* `TopComb.SemifreeCorollaries.IsOrientedFilling`: a compact oriented smooth manifold `W` with the
  oriented boundary `S`;
* `TopComb.SemifreeCorollaries.HasStandardIndexMultiple`: there is `s ≥ 1` such that each homotopy
  sphere of dimension `4n - 1` that bounds a connected parallelizable manifold with an index
  divisible by `s` is diffeomorphic to the sphere. By Kervaire and Milnor this holds for `n ≥ 2`,
  as the group `bP₄ₙ` is finite.
-/

noncomputable section

open Metric Set TauCeti Manifold
open TopComb.FramedManifolds

open scoped ContDiff Manifold

namespace TopComb.SemifreeCorollaries

/-- **An oriented filling** `(W, i, w)` of a closed oriented manifold `S`: `W` is a compact smooth
manifold, `i : S → W` is a smooth embedding onto `∂W`, and the orientation of `W` is given by a
fundamental class `w` of `(W, ∂W)` with `∂w = i_*[S]`. This is
`TopComb.FramedManifolds.IsCircleFilling` without the circle actions. -/
structure IsOrientedFilling {m : ℕ} {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m) (i : S → W)
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i
  range_eq : range i = (𝓡∂ (m + 1)).boundary W
  isRelFundamentalClass : IsRelFundamentalClass w
  boundary_eq : (TopPair.ofSubset (X := TopCat.of W) ((𝓡∂ (m + 1)).boundary W)).singularHomologyδ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1) m rfl w =
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (⟨fun x => ⟨i x, range_eq ▸ mem_range_self x⟩,
          (isSmoothEmbedding.isEmbedding.continuous).subtype_mk _⟩ :
            C(S, (𝓡∂ (m + 1)).boundary W)))
      (o.fundamentalClass (by simp))

/-- An equivariant filling is a filling. -/
theorem _root_.TopComb.FramedManifolds.IsCircleFilling.isOrientedFilling {m : ℕ} {S : Type}
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
    [MulAction Circle S] {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [MulAction Circle W]
    {o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m} {i : S → W}
    {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)} (h : IsCircleFilling o i w) :
    IsOrientedFilling o i w :=
  ⟨h.isSmoothEmbedding, h.range_eq, h.isRelFundamentalClass, h.boundary_eq⟩

/-- **A number `s ≥ 1` for the dimension `4n - 1`**: let `S` be a closed smooth manifold of
dimension `4n - 1` that is homotopy equivalent to the sphere, and let `S` be the oriented boundary
of a compact connected parallelizable smooth manifold `W` of dimension `4n` whose index is divisible
by `s`. Then `S` is diffeomorphic to `S^{4n - 1}`. -/
def HasStandardIndexMultiple (n : ℕ) : Prop :=
  ∃ s : ℕ, 0 < s ∧ ∀ {m : ℕ} (hm : m + 1 = 4 * n)
    (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
    (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m) (i : S → W)
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)),
    Nonempty (ContinuousMap.HomotopyEquiv S (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) →
    IsOrientedFilling o i w →
    (haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp);
      IsParallelizable (𝓡∂ (m + 1)) W) →
    (s : ℤ) ∣ fillingIndex hm w →
    Nonempty (S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

end TopComb.SemifreeCorollaries
