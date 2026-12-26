module

public import TopComb.BrieskornFibres.RelativeClasses
public import TopComb.CircleBoundaryIndex.SphereFillings
public import TopComb.InvolutionInvariant.IntegralClasses

@[expose] public section

/-!
# The index of a filling and equivariant diffeomorphisms

Let `W` and `W'` be parallelizable fillings of circle actions on homotopy spheres `S` and `S'` of
dimension `4n - 1`. By Theorem VI.9.4 (p. 350) of Bredon, *Introduction to Compact Transformation
Groups*, an equivariant diffeomorphism `S ≅ S'` that preserves the orientations gives
`τ(W) = τ(W')`.

* `TopComb.FramedManifolds.IsCircleFilling.neg`, `TopComb.BrieskornFibres.fillingIndex_neg`: with
  the opposite orientations `W` is a filling with the index `-τ(W)`.
* `TopComb.BrieskornFibres.fillingIndex_eq_or_eq_neg`: each equivariant diffeomorphism `S ≅ S'`
  gives `τ(W) = ±τ(W')`.
-/

noncomputable section

open Metric Module TauCeti CategoryTheory

open scoped Manifold ContDiff

namespace TopComb.BrieskornFibres

open TopComb.FramedManifolds

section Neg

variable {m : ℕ} {S W : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

omit [T2Space W] [CompactSpace W] in
/-- **The opposite orientation of a filling.** -/
theorem _root_.TopComb.FramedManifolds.IsCircleFilling.neg [MulAction Circle S] [MulAction Circle W]
    {o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m} {i : S → W} {w}
    (h : IsCircleFilling o i w) : IsCircleFilling (-o) i (-w) where
  isSmoothEmbedding := h.isSmoothEmbedding
  range_eq := h.range_eq
  map_smul := h.map_smul
  isRelFundamentalClass x hx := by
    have := (h.isRelFundamentalClass x hx).neg
    rwa [map_neg]
  boundary_eq := by
    rw [map_neg, h.boundary_eq, HomologicalOrientation.fundamentalClass_neg]
    exact (map_neg (ModuleCat.Hom.hom (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map _)) _).symm

omit [T2Space W] [CompactSpace W] in
/-- **The index changes its sign** with the orientation. -/
theorem fillingIndex_neg {n : ℕ} (hm : m + 1 = 4 * n)
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)) :
    fillingIndex hm (-w) = -fillingIndex hm w := by
  have h : (pairEval (-w) : PairH ℝ W _ (m + 1) →ₗ[ℝ] ℝ) = -pairEval w :=
    LinearMap.ext fun α => InvolutionInvariant.pairEval_neg w α
  rw [fillingIndex, h, pairIndex_neg, fillingIndex]

end Neg

/-- **The index of a filling up to sign.** Let `S` and `S'` be closed oriented smooth manifolds of
dimension `4n - 1` with smooth circle actions, let `S` be a homotopy sphere with a non-trivial
action, and let `φ : S → S'` be an equivariant diffeomorphism. If `W` and `W'` are parallelizable
fillings of `S` and `S'`, then `τ(W) = ±τ(W')`. -/
theorem fillingIndex_eq_or_eq_neg {m n : ℕ} (hm : m + 1 = 4 * n)
    {S S' : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S]
    [MulAction Circle S] [ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S]
    [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S'] [MulAction Circle S']
    (hS : Nonempty (ContinuousMap.HomotopyEquiv S
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))
    (o : HomologicalOrientation S (EuclideanSpace ℝ (Fin m)) m)
    (o' : HomologicalOrientation S' (EuclideanSpace ℝ (Fin m)) m)
    (hne : ∃ (g : Circle) (x : S), g • x ≠ x)
    (φ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ S') (hφ : ∀ (g : Circle) (x : S), φ (g • x) = g • φ x)
    {W W' : Type}
    [TopologicalSpace W] [T2Space W] [CompactSpace W]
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
    fillingIndex hm w = fillingIndex hm w' ∨ fillingIndex hm w = -fillingIndex hm w' := by
  have hc : ConnectedSpace S' := by
    obtain ⟨e⟩ := hS
    have : Fact (1 < finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) := ⟨by simp; omega⟩
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      exact simplyConnectedSpace_sphere_euclideanSpace (by omega)
    have : SimplyConnectedSpace S := e.simplyConnectedSpace
    exact φ.surjective.connectedSpace φ.continuous
  obtain ⟨o'', ho''⟩ := exists_orientation_of_isFundamentalClass
    (E := EuclideanSpace ℝ (Fin m)) (by simp)
    (isFundamentalClass_map_homeomorph φ.toHomeomorph
      (o.isFundamentalClass_fundamentalClass (by simp)))
  rcases o'.eq_or_eq_neg (by simp) o'' with h | h
  · exact .inl (fillingIndex_eq_of_diffeomorph hm hS o o' hne φ hφ
      ((HomologicalOrientation.mapFundamentalClass_def ..).trans
        (ho''.symm.trans (by rw [h]))) hW hW' hT hT')
  · rw [← fillingIndex_neg]
    exact .inr (fillingIndex_eq_of_diffeomorph hm hS o (-o') hne φ hφ
      ((HomologicalOrientation.mapFundamentalClass_def ..).trans
        (ho''.symm.trans (by rw [h]))) hW hW'.neg hT hT')

end TopComb.BrieskornFibres
