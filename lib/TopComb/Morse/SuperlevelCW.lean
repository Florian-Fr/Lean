module

public import TopComb.Covering.CellIndex
public import TopComb.Covering.EquivariantLift
public import TopComb.Covering.FreeCells
public import TopComb.Covering.FreeModels

@[expose] public section

/-!
# CW structures on superlevel sets

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/SuperlevelCW.lean`
(general part).
-/

noncomputable section
namespace TopComb.EquivariantMorse
open Set Topology TopologicalSpace Module TauCeti ConnectedCover
open scoped Manifold ContDiff
variable {G E M : Type} [Group G] [Fintype G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MulAction G M]
local notation "I" => 𝓘(ℝ,E)

variable [ContMDiffConstSMul 𝓘(ℝ,E) ∞ G M]

def CellBand (G M : Type) [Group G] [TopologicalSpace M] [MulAction G M] (S T : Set M) (d : ℕ) :=
  ∃ (W : Set M) (h : Stable G W), S ⊆ W ∧ W ⊆ T ∧ letI := h.act; HasFreeCW G W d

def atLevel (g : G) (f : M → ℝ) (hi : ∀ (t : G) x,f (t • x) = f x) (b : ℝ) :
    {x // b ≤ f x} → {x // b ≤ f x} := fun x => ⟨g • x.val,by rw [hi];exact x.2⟩

open Sampling
variable {Γ J : Type} [Group Γ] [Fintype Γ] [Fintype J] [MulAction Γ J]
end TopComb.EquivariantMorse
