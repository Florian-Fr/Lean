module

public import TopComb.Index.SphereDegree
public import TopComb.TransformationGroups.KnotSpaceHalfBallTheorem
public import TopComb.TransformationGroups.KnotSpaceExamples.LocallySmoothOrientation

/-!
# Exercise V.3

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.3 (p. 294).

Encodings, as in `CompactTransformationGroups/ChapterV/KnotSpaces.lean`. With `m = k + 3`, the disk
`D^m` is the closed unit ball of `ℝᵐ` with the collar `TopComb.closedBallCollar` of its boundary
`S^{m-1}`, and `A^{m-3} ⊂ S^{m-1}` is a closed subset which is a `k`-manifold in the induced
topology. The orbit structure `TopComb.knotStructure n B A` has the types `O(n)/O(n)` on `A`,
`O(n)/O(n - 1)` on `B - A` and `O(n)/O(n - 2)` elsewhere, and an `O(n)`-space over `D^m` is
`s : TopComb.SpaceOver (TopComb.knotStructure n B A) W`. "`A` is nonorientable" is the emptiness of
the type `TauCeti.HomologicalOrientation A ℝᵏ k` of the homological orientations of `A`: the choices
of a generator of the local homology at every point, compatible with transport along paths.

* Exercise V.3: `exercise_V_3`.
* `exercise_V_3_manifold`: the same for a compact contractible manifold with boundary in place
  of the disk.
* `exercise_V_3_orientable`: if the `O(n)`-space has linear slices at the points over `A`, then `A`
  is orientable.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Module MulAction Matrix TauCeti TopComb

namespace CompactTransformationGroups

/-- **Exercise V.3**, positive form (Bredon, *Introduction to Compact Transformation Groups*,
Exercise V.3 (p. 294)). Let `X` be a compact contractible manifold with boundary of dimension
`m = k + 3`, let `A ⊆ ∂X` be a closed `k`-manifold, and let `W` be an `O(n)`-space over `X`,
`n ≥ 2`, with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `∂X - A` and `O(n)/O(n - 2)` on
`X - ∂X`. If `W` has linear slices at the points over `A`, then `A` is orientable. -/
theorem exercise_V_3_orientable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
    (hX : IsManifoldWithBoundaryOfDim X (k + 2))
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) (manifoldBoundary X (k + 2))]
    (oB : HomologicalOrientation (manifoldBoundary X (k + 2)) (EuclideanSpace ℝ (Fin (k + 2)))
      (k + 2))
    {A : Set (manifoldBoundary X (k + 2))} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A] {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n (manifoldBoundary X (k + 2)) (Subtype.val '' A)) W)
    (hW : ∀ w : W, s.proj w ∈ (Subtype.val : manifoldBoundary X (k + 2) → X) '' A →
      ∃ F : Set W, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F) :
    Nonempty (HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) := by
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc, ⟨_⟩⟩ := hX.exists_collar_and_charts
  have hc' : ⇑c.bottom = Subtype.val := congrArg DFunLike.coe hc
  have key (B' A' : Set X) (hB' : range c.bottom = B') (hA' : c.bottom '' A = A')
      (s : SpaceOver (knotStructure n B' A') W) (hW : ∀ w : W, s.proj w ∈ A' →
        ∃ F : Set W, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F) :
      Nonempty (HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) := by
    subst hB' hA'
    exact c.nonempty_orientation_of_isLinearSlice oB hA hn s hW
  exact key _ _ (by rw [hc', Subtype.range_coe]) (by rw [hc']) s hW

/-- **Exercise V.3 for contractible manifolds** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise V.3 (p. 294)): `exercise_V_3` for a compact contractible manifold with boundary
`X` of dimension `m = k + 3` in the place of the disk. -/
theorem exercise_V_3_manifold {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
    (hX : IsManifoldWithBoundaryOfDim X (k + 2))
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) (manifoldBoundary X (k + 2))]
    (oB : HomologicalOrientation (manifoldBoundary X (k + 2)) (EuclideanSpace ℝ (Fin (k + 2)))
      (k + 2))
    {A : Set (manifoldBoundary X (k + 2))} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (hA' : IsEmpty (HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)) {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n (manifoldBoundary X (k + 2)) (Subtype.val '' A)) W) :
    ¬ IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W := fun hW =>
  not_isEmpty_iff.2 (exercise_V_3_orientable hX oB hA hn s fun w _ => hW w) hA'

/-- **Exercise V.3** (Bredon, *Introduction to Compact Transformation Groups*, Exercise V.3
(p. 294)). Let `A ⊂ S^{m-1}` be a closed nonorientable `(m - 3)`-manifold, `m = k + 3`, and let
`n ≥ 2`. No `O(n)`-space over `D^m` with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on
`S^{m-1} - A` and `O(n)/O(n - 2)` in the interior is locally smooth. -/
theorem exercise_V_3 {k : ℕ} {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)}
    (hA : IsClosed A) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (hA' : IsEmpty (HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)) {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
      (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) W) :
    ¬ IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 2 + 1))) = k + 2 + 1) := ⟨by simp⟩
  obtain ⟨oB⟩ := SphereDegree.nonempty_orientation_sphere (V := EuclideanSpace ℝ (Fin (k + 2 + 1)))
    (n := k + 2) (by lia)
  have := contractibleSpace_closedBall_one (EuclideanSpace ℝ (Fin (k + 2 + 1)))
  have hi := isOpenEmbedding_interior_closedBallCollar (EuclideanSpace ℝ (Fin (k + 2 + 1)))
  have : Nonempty ↥(range (closedBallCollar (EuclideanSpace ℝ (Fin (k + 2 + 1)))).bottom)ᶜ := by
    refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩⟩
    rintro ⟨y, hy⟩
    have h : y.1 = 0 := (closedBallCollar_bottom _ y).symm.trans (congrArg Subtype.val hy)
    have h₁ := mem_sphere_zero_iff_norm.1 y.2
    rw [h, norm_zero] at h₁
    exact zero_ne_one h₁
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (k + 3)))
    ↥(range (closedBallCollar (EuclideanSpace ℝ (Fin (k + 2 + 1)))).bottom)ᶜ :=
    hi.singletonChartedSpace
  exact (closedBallCollar _).not_isLocallySmooth_of_isEmpty_orientation oB hA hn hA' s

end CompactTransformationGroups
