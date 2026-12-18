module

public import TopComb.Manifold.StrongWhitney.ChartForm
public import TopComb.Manifold.StrongWhitney.Pairs
public import TopComb.Manifold.StrongWhitney.Components
public import TopComb.PLTop.Whitney.LocalMove
public import TopComb.Manifold.Surface.A3NormalForm
public import TopComb.Manifold.Surface.BModelInjects

@[expose] public section

/-!
# Closed manifolds inject continuously into `ℝ^{2p}`

The strong Whitney embedding theorem in the form Theorem 1.7(b) of arXiv:2107.09816 uses: a compact
smooth `p`-manifold without boundary, `p ≥ 1`, has a continuous injection into `ℝ^{2p}`
(`exists_continuous_injective_two_mul`).

* `p = 1`: every component is a circle (`exists_continuous_injective_two_of_one`).
* `p = 2`: the normal form of closed surfaces and the injections of the models into `ℝ⁴`
  (`Surface.closedSurfaceInjectsStatement_of_surfaceNormalFormStatement`,
  `Surface.surfaceNormalFormStatement`).
* `p ≥ 3`: component by component (`exists_continuous_injective_of_components`), a
  self-transverse immersion with a Whitney pairing (`exists_isWhitneyPaired`), its Whitney pairs in
  chart form (`exists_whitneyChartPairs`), and the Whitney moves
  (`exists_injective_of_whitneyChartPairs` with the PL move `whitneyMoveCellsIn`).
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The identification `ℝ^{2p} ≅ ℝ^{p+p}`. -/
def twoMulEquiv (p : ℕ) : E (2 * p) ≃L[ℝ] (Fin (p + p) → ℝ) :=
  (EuclideanSpace.equiv (Fin (2 * p)) ℝ).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (finCongr (two_mul p)))

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]
  [IsManifold 𝓘(ℝ, E p) ∞ M]

/-- **The Whitney trick for a Whitney pairing.** A self-transverse immersion `f : M → ℝ^{2p}`,
`p ≥ 3`, of a compact Hausdorff manifold whose double points are paired by Whitney arcs in one chart
can be replaced by a continuous injection. -/
theorem exists_continuous_injective_of_isWhitneyPaired [CompactSpace M] [T2Space M] (hp : 3 ≤ p)
    {f : M → E (2 * p)} (hf : IsSelfTransverseImmersion p f) (hW : IsWhitneyPaired p f) :
    ∃ g : M → E (2 * p), Continuous g ∧ Injective g := by
  obtain ⟨n, P, hP, hcubes, hcones, hdp⟩ := exists_whitneyChartPairs hp hf hW (twoMulEquiv p)
  have hfc : Continuous (twoMulEquiv p ∘ f) :=
    (twoMulEquiv p).continuous.comp hf.contMDiff.continuous
  obtain ⟨g, hg, hginj, -⟩ := exists_injective_of_whitneyChartPairs (whitneyMoveCellsIn (p + p))
    rfl hp P hfc hP hcubes hcones hdp
  exact ⟨(twoMulEquiv p).symm ∘ g, (twoMulEquiv p).symm.continuous.comp hg,
    (twoMulEquiv p).symm.injective.comp hginj⟩

/-- **Closed manifolds of dimension `p ≥ 3` inject continuously into `ℝ^{2p}`.** -/
theorem exists_continuous_injective_two_mul_of_three_le [CompactSpace M] [T2Space M]
    (hp : 3 ≤ p) : ∃ g : M → E (2 * p), Continuous g ∧ Injective g := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E p) M
  refine exists_continuous_injective_of_components (by omega) fun x => ?_
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨f, hf, hW⟩ := exists_isWhitneyPaired (M := U) hp
  obtain ⟨g, hg, hgi⟩ := exists_continuous_injective_of_isWhitneyPaired hp hf hW
  exact ⟨fun y => g ⟨y.1, y.2⟩, hg.comp (continuous_subtype_val.subtype_mk _),
    fun y y' h => Subtype.ext (congrArg Subtype.val (hgi h))⟩

/-- **Closed manifolds inject continuously into `ℝ^{2p}`** (the strong Whitney embedding theorem
up to smoothness). A compact Hausdorff smooth manifold of dimension `p ≥ 1` without boundary has a
continuous injection into `ℝ^{2p}`. -/
theorem exists_continuous_injective_two_mul [CompactSpace M] [T2Space M] (hp : 1 ≤ p) :
    ∃ g : M → E (2 * p), Continuous g ∧ Injective g := by
  rcases (show p = 1 ∨ p = 2 ∨ 3 ≤ p by omega) with rfl | rfl | hp3
  · exact exists_continuous_injective_two_of_one
  · exact Surface.closedSurfaceInjectsStatement_of_surfaceNormalFormStatement
      Surface.surfaceNormalFormStatement M
  · exact exists_continuous_injective_two_mul_of_three_le hp3

end TopComb.StrongWhitney
