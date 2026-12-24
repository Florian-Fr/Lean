module

public import TopComb.TransformationGroups.NormalTypeClosure.MaximalType

/-!
# Chapter I, Section 9: exercises on normal orbit types

Exercises 5 and 6 of (9.10) of Chapter I of T. tom Dieck, *Transformation Groups* (p. 72). `G` is a
compact Lie group and `M` is a differentiable `G`-manifold.

`Norm(G)` is `TopComb.NormalOrbitType G`, with the partial order
`TopComb.normalOrbitTypePartialOrder` of p. 71: `[H, V] ≤ [K, W]` if and only if `G ×_H V` contains
an orbit of type `[K, W]`. The stratum `M_α` is `TopComb.normalTypeStratum I IM α`; for `α = [H, V]`
it is the set of the `x ∈ M` for which `(G_x, V_x)` is equivalent to `(H, V)`.
-/

public section

noncomputable section

open Set Topology MulAction TopComb Manifold Module

open scoped ContDiff Manifold

namespace TomDieck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

/-- **Exercise I.(9.10) 5** (p. 72). Let `α ∈ Norm(G)` and let `M` be a smooth `G`-manifold. The
closure of `M_α` is the union of the `M_β` with `β ≤ α`. In the book the index set is written
`β < α`; the relation `<` of p. 71 holds for `β = α`, so it is the partial order `≤`. -/
theorem exercise_I_9_10_5 (α : NormalOrbitType G) :
    letI := normalOrbitTypePartialOrder I (G := G)
    closure ((normalTypeStratum I IM α : SubMulAction G M) : Set M) =
      ⋃ β ≤ α, ((normalTypeStratum I IM β : SubMulAction G M) : Set M) :=
  closure_normalTypeStratum I IM α

/-- **Exercise I.(9.10) 6** (p. 72). Let `M` be a (nonempty) smooth `G`-manifold and let `M/G` be
connected. There exists a maximal normal orbit type `γ` for `M`, and it is the greatest element of
the set of the normal orbit types of `M`. The submanifold `M_γ` is open and dense in `M`. Moreover
`M_γ` is the principal orbit bundle `M_(H)` of (5.14). -/
theorem exercise_I_9_10_6 [Nonempty M] [PreconnectedSpace (orbitRel.Quotient G M)] :
    letI := normalOrbitTypePartialOrder I (G := G)
    ∃ γ : NormalOrbitType G,
      IsGreatest {α : NormalOrbitType G |
        ((normalTypeStratum I IM α : SubMulAction G M) : Set M).Nonempty} γ ∧
      IsOpen ((normalTypeStratum I IM γ : SubMulAction G M) : Set M) ∧
      Dense ((normalTypeStratum I IM γ : SubMulAction G M) : Set M) ∧
      ∃ H : Subgroup G, IsPrincipalIsotropy G M H ∧
        ((normalTypeStratum I IM γ : SubMulAction G M) : Set M) = pointsOfType G H := by
  obtain ⟨γ, h1, h2, h3, H, h4, h5, -⟩ := exists_isGreatest_normalOrbitType I IM (G := G) M
  exact ⟨γ, h1, h2, h3, H, h4, h5⟩

end TomDieck
