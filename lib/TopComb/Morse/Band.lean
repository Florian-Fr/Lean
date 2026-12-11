module

public import TopComb.Morse.Quotient

@[expose] public section

/-!
# Sublevel bands of Morse functions

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/MorseBand.lean`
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
def sub (U : Set M) (f : M → ℝ) (b : ℝ) := {x ∈ U | f x ≤ b}
def FreeOn (G : Type) [Group G] {M : Type} [MulAction G M] (S : Set M) :=
  ∀ x ∈ S,∀ t : G,t • x = x → t = 1

end TopComb.EquivariantMorse
