module

public import TopComb.Morse.JetControl
public import TopComb.Morse.WhitneySmoothing
public import TopComb.Morse.ChartMollification
public import TopComb.Morse.Stability

@[expose] public section

/-!
# Density of Morse functions

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/MorseDensity.lean`.
-/

noncomputable section
namespace TopComb.EquivariantMorse

open Set Filter Topology TopologicalSpace TauCeti ContMDiffMap
open scoped Manifold ContDiff
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)

/-- Every strong chart neighbourhood of order two around a twice continuously differentiable
function contains a smooth Morse function. -/
theorem morse_in_two_control (f : C^2⟮I, M; 𝓘(ℝ), ℝ⟯) (c : StrongCkControl I M 2)
    (hc : c.order = 2) : ∃ g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsMorse I g ∧ toCtwo g ∈ c.ball f := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨s,hs⟩ := smooth_in_two_control f c hc
  let a := c.shrink hs
  let b : StrongCkControl I M ∞ :=
    ⟨a.ι,a.center,a.compact,a.order,by simp,a.tolerance,a.tolerance_pos,a.locallyFinite⟩
  obtain ⟨g,hg,hm,_,_⟩ := s.exists_isMorse_mem_ball_sub_compl b continuous_const (fun _ => one_pos)
    isClosed_empty isMorseOn_empty
  refine ⟨g,hm,c.ball_shrink_subset hs (StrongCkControl.mem_ball_iff_forall_norm_sub_lt.mpr ?_)⟩
  intro i k hk z hz
  have h := StrongCkControl.mem_ball_iff_forall_norm_sub_lt.mp hg i k hk z hz
  rw [chartIteratedFDeriv_self_target_apply g,chartIteratedFDeriv_self_target_apply s] at h
  rw [chartIteratedFDeriv_self_target_apply (toCtwo g),chartIteratedFDeriv_self_target_apply (toCtwo s)]
  simpa only [toCtwo,ContMDiffMap.coeFn_mk,b,a] using h

/-- Fine Morse approximation with simultaneous uniform control of values and prescribed local
control of first and second derivatives, starting with a C² function. -/
theorem fine_morse_density : DensityInput := by
  intro E _ _ _ M _ _ _ _ _ f hf U hU ε hε
  obtain ⟨c,hc,h⟩ := exists_jet_control f hf U hU hε
  obtain ⟨g,hm,hg⟩ := morse_in_two_control (⟨f,hf⟩ : C^2⟮𝓘(ℝ,E), M; 𝓘(ℝ), ℝ⟯) c hc
  exact ⟨g,hm,h (toCtwo g) hg⟩

end TopComb.EquivariantMorse
