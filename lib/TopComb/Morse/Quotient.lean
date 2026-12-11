module

public import TopComb.Covering.FreeModels
public import TopComb.Morse.Stability

@[expose] public section

/-!
# Morse functions on quotients

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/MorseQuotient.lean` (general part).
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

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
theorem inertia_comp {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    {p : M → Y} (hl : IsLocalDiffeomorph I I ∞ p) (f : Y → ℝ) (x : M)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (p x)) (hx : p x ∈ criticalPoints I f) (d) :
    Inertia (E := E) (f ∘ p) x d ↔ Inertia (E := E) f (p x) d := by
  have hneg : p x ∈ criticalPoints I (-f) := by simpa using hx
  unfold Inertia
  rw [show -(f ∘ p) = (-f) ∘ p from rfl,(hl x).manifoldMorseIndex_comp (by simp) (f := -f) hf.neg hneg]

end TopComb.EquivariantMorse
