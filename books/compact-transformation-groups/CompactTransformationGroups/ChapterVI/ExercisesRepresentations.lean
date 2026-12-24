module

public import CompactTransformationGroups.Basic
public import TopComb.KTheory.FixedPointRepresentationExamples.SemifreeCircleAction
public import TopComb.KTheory.FixedPointRepresentationExamples.OrderFiveConnectedSums
public import TopComb.KTheory.FixedPointRepresentationExamples.SpecialUnitaryActions

/-!
# Exercises for Chapter VI: examples of representations at the fixed points

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Exercises for Chapter VI (p. 367).

Encodings. The circle group is `Circle`, a Lie group of dimension one, and `Sⁿ` is the unit sphere
of `ℝⁿ⁺¹`. An action is semifree if every point which is fixed by an element `t ≠ 1` is fixed by the
group. The representations at the fixed points and the dimension of the fixed point set are given as
in the files `CompactTransformationGroups/ChapterVI/Representations.lean` and
`CompactTransformationGroups/ChapterVI/ExercisesStable.lean`.

The connected sums of copies of `S⁴ × S⁴` are the class `TopComb.IsConnectedSumOfSphereProducts` of
smooth manifolds, which is generated from `S⁴ × S⁴` by diffeomorphisms and by connected sums along
two smooth balls. Fixed points are isolated if the fixed point set is a discrete space.

The underlying manifold of `SU(n)` is given by charts of the topological group
`Matrix.specialUnitaryGroup (Fin n) ℂ` with values in a vector space `E`, for which `SU(n)` is a Lie
group; such charts exist by `exercise_VI_11_charts`.

Results.

* Exercise VI.11: `exercise_VI_11`, `exercise_VI_11_charts`, and `exercise_VI_11_general` for simply
  connected manifolds with a stably trivial tangent bundle, for which the homotopy groups in degrees
  up to `2n - 1` are zero in even degrees and subgroups of `ℤ` in odd degrees.
* Exercise VI.12: `exercise_VI_12`, and `exercise_VI_12_of_isNConnected` for 3-connected manifolds
  with a stably trivial tangent bundle.
* Exercise VI.13, the second statement: `exercise_VI_13_part2`.
-/

@[expose] public section

open Function Metric Module MulAction TopComb TopComb.EquivariantVectorBundle
open scoped Manifold ContDiff

namespace CompactTransformationGroups

section OrderThree

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G]

/-- **Exercise VI.11** (p. 367). Let the group `G = ℤ₃` act smoothly on the underlying manifold of
the Lie group `SU(n)`, `n ≠ 3, 5`. Then the representations of `G` on the tangent spaces at any two
fixed points `x` and `y` are equivalent. -/
theorem exercise_VI_11 (hG : Nat.card G = 3) {n : ℕ} (hn3 : n ≠ 3) (hn5 : n ≠ 5)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (Matrix.specialUnitaryGroup (Fin n) ℂ)]
    [LieGroup 𝓘(ℝ, E) ∞ (Matrix.specialUnitaryGroup (Fin n) ℂ)]
    [MulAction G (Matrix.specialUnitaryGroup (Fin n) ℂ)]
    [ContMDiffSMul J 𝓘(ℝ, E) ∞ G (Matrix.specialUnitaryGroup (Fin n) ℂ)]
    {x y : Matrix.specialUnitaryGroup (Fin n) ℂ}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    Nonempty (tangentRep J 𝓘(ℝ, E) hx ≅ tangentRep J 𝓘(ℝ, E) hy) :=
  nonempty_tangentRep_iso_specialUnitaryGroup J hG hn3 hn5 hx hy

/-- **Exercise VI.11, the manifold `SU(n)`** (p. 367). There are charts of the topological group
`SU(n)`, with values in a vector space, for which `SU(n)` is a Lie group. -/
theorem exercise_VI_11_charts (n : ℕ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : ChartedSpace E (Matrix.specialUnitaryGroup (Fin n) ℂ)),
      LieGroup 𝓘(ℝ, E) ∞ (Matrix.specialUnitaryGroup (Fin n) ℂ) := by
  obtain ⟨E, _, _, _, _, h, -⟩ := exists_lieGroup_specialUnitaryGroup n
  exact ⟨E, _, _, inferInstance, _, h⟩

/-- **Exercise VI.11, general form** (p. 367). Let the group `G = ℤ₃` act smoothly on a simply
connected manifold `M` whose tangent bundle is stably trivial, let `x` and `y` be fixed points, and
let `n ≥ 1`. Assume that `π_i(M, x)` is zero for even `i` and isomorphic to a subgroup of `ℤ` for
odd `i`, `2 ≤ i ≤ 2n - 1`, and that the dimension of `M` is less than `2 · 3^[n/2]`. Then the
representations of `G` on the tangent spaces at `x` and `y` are equivalent. -/
theorem exercise_VI_11_general (hG : Nat.card G = 3)
    {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [SimplyConnectedSpace M] (hT : (tangentBundleOf IM M).IsStablyTrivial)
    [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) {n : ℕ} (hn : n ≠ 0)
    (h0 : ∀ i, i + 2 ≤ 2 * n - 1 → Even i → Subsingleton (HomotopyGroup (Fin (i + 2)) M x))
    (h1 : ∀ i, i + 2 ≤ 2 * n - 1 → Odd i →
      ∃ Φ : Additive (HomotopyGroup (Fin (i + 2)) M x) →+ ℤ, Injective Φ)
    (hd : finrank ℝ EM < 2 * 3 ^ (n / 2)) :
    Nonempty (tangentRep J IM hx ≅ tangentRep J IM hy) :=
  nonempty_tangentRep_iso_of_trivial_tangentBundle J hG IM hT hx hy hn h0 h1 hd

end OrderThree

section OrderFive

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [ChartedSpace HG G]
  [LieGroup J ∞ G]

/-- **Exercise VI.12** (p. 367). Let `M⁸` be a connected sum of copies of `S⁴ × S⁴`, and let the
group `G = ℤ₅` act smoothly on `M` with isolated fixed points only. Then the representations of `G`
on the tangent spaces at any two fixed points `x` and `y` are equivalent. -/
theorem exercise_VI_12 (hG : Nat.card G = 5)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 8)) M]
    [IsManifold (𝓡 8) ∞ M] (hM : IsConnectedSumOfSphereProducts M)
    [MulAction G M] [ContMDiffSMul J (𝓡 8) ∞ G M] [DiscreteTopology (fixedPoints G M)]
    {x y : M} (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    Nonempty (tangentRep J (𝓡 8) hx ≅ tangentRep J (𝓡 8) hy) :=
  nonempty_tangentRep_iso_of_isConnectedSumOfSphereProducts J hG hM hx hy

/-- **Exercise VI.12, general form** (p. 367). Let the group `G = ℤ₅` act smoothly and with isolated
fixed points only on a 3-connected manifold `M` without boundary, of dimension at most `9`, whose
tangent bundle is stably trivial. Then the representations of `G` on the tangent spaces at any two
fixed points are equivalent. -/
theorem exercise_VI_12_of_isNConnected (hG : Nat.card G = 5)
    {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (hM : TopologicalSpace.IsNConnected 3 M) (hT : (tangentBundleOf IM M).IsStablyTrivial)
    (hd : finrank ℝ EM ≤ 9)
    [MulAction G M] [ContMDiffSMul J IM ∞ G M] [DiscreteTopology (fixedPoints G M)]
    {x y : M} (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) :
    Nonempty (tangentRep J IM hx ≅ tangentRep J IM hy) :=
  nonempty_tangentRep_iso_of_isNConnected_three J IM hG hM hT hd hx hy

end OrderFive

/-- **Exercise VI.13, second statement** (p. 367). There is a smooth semifree action of `S¹` on
`S² × S⁵` whose fixed point set is homeomorphic to the disjoint union `S¹ + S⁵`. The dimensions of
the fixed point set at suitable fixed points `x` and `y`, that is the dimensions of the spaces of
the fixed tangent vectors, are `1` and `5`. -/
theorem exercise_VI_13_part2 :
    ∃ (_ : MulAction Circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 6)) 1))
      (_ : ContMDiffSMul (𝓡 1) ((𝓡 2).prod (𝓡 5)) ∞ Circle
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 6)) 1)),
      (∀ (t : Circle) (z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 6)) 1), t ≠ 1 → t • z = z → ∀ s : Circle, s • z = z) ∧
      Nonempty (fixedPoints Circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) ∧
      ∃ x ∈ fixedPoints Circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 6)) 1),
        ∃ y ∈ fixedPoints Circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 6)) 1),
          finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 2).prod (𝓡 5)) Circle x) = 1 ∧
            finrank ℝ (TauCeti.fixedTangentSubspace ((𝓡 2).prod (𝓡 5)) Circle y) = 5 :=
  ⟨semifreeCircleAction, contMDiffSMul_semifreeCircleAction,
    fun _ _ ht hz s => semifree_semifreeCircleAction ht hz s,
    nonempty_fixedPoints_semifreeCircleAction_homeomorph,
    exists_finrank_fixedTangentSubspace_semifreeCircleAction⟩

end CompactTransformationGroups
