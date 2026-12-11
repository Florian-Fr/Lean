module

public import TopComb.Covering.CellIndex
public import TopComb.Covering.EquivariantLift
public import TopComb.Morse.SuperlevelCW
public import TopComb.Morse.Band
public import TopComb.Morse.Stability
public import TopologicalFLM.FreeCells
public import TopologicalFLM.LocalEquivariant
public import TopologicalFLM.LocalSampling
public import TopologicalFLM.MorseBand
public import TopologicalFLM.PermutationSimplex
public import TopologicalFLM.SampleLaw
public import TopologicalFLM.SamplingFactor

@[expose] public section
noncomputable section
namespace TopologicalFLM.EquivariantMorse
open TopComb TopComb.EquivariantMorse
open Set Topology TopologicalSpace Module TauCeti ConnectedCover
open scoped Manifold ContDiff
variable {G E M : Type} [Group G] [Fintype G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MulAction G M]
local notation "I" => 𝓘(ℝ,E)

variable [ContMDiffConstSMul 𝓘(ℝ,E) ∞ G M]

theorem superlevel_cw_of_inputs (density : DensityInput)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hi : ∀ (t : G) x,f (t • x) = f x)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x | a ≤ f x}) (hfree : FreeOn G {x | a ≤ f x})
    {d} (hd : ∀ x ∈ criticalPoints I f, a ≤ f x → finrank ℝ E ≤ d + manifoldMorseIndex I f x) :
    CellBand G M {x | b ≤ f x} {x | a ≤ f x} d := by
  obtain ⟨W,h,h₁,h₂,h₃⟩ := superlevel density covers_lift f hf hi hab hc hfree hd
  let _ := h.act
  exact ⟨W,h,h₁,h₂,h₃.freeCW⟩

theorem superlevel_index_of_inputs (density : DensityInput)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hi : ∀ (t : G) x,f (t • x) = f x)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x | a ≤ f x}) (hfree : FreeOn G {x | a ≤ f x})
    {d} (hd : ∀ x ∈ criticalPoints I f, a ≤ f x → finrank ℝ E ≤ d + manifoldMorseIndex I f x)
    (g : G) (hg : g ≠ 1) (hgg : g*g=1) :
    IndexLE (atLevel g f hi b) d := by
  obtain ⟨W,h,h₁,_,Y,_,_,hy,j,_,hj,_⟩ := superlevel_cw_of_inputs density f hf hi hab hc hfree hd
  let _ := h.act
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let _ := TopologicalSpace.metrizableSpaceMetric M
  let τ : C({x // b ≤ f x},{x // b ≤ f x}) := ⟨atLevel g f hi b,
    ((contMDiff_const_smul («I» := I) (n := ∞) g).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hτ : Function.Involutive τ := fun x => Subtype.ext (show g • g • x.val=x.val by rw [←mul_smul,hgg,one_smul])
  let i : C({x // b ≤ f x},W) := ⟨fun x => ⟨x.val,h₁ x.2⟩,continuous_subtype_val.subtype_mk _⟩
  exact hy.index g hg hgg τ hτ (j.comp i) (fun x => hj g (i x))

open Sampling Permutations
open scoped Permutations
variable {Γ J : Type} [Group Γ] [Fintype Γ] [Fintype J] [MulAction Γ J]
theorem sampling_cw_of_inputs (density : DensityInput)
    (hN : 2 ≤ Fintype.card J) {n : ℕ} (hn : 1 ≤ n) {b : Kernel J} (hb : Unit b)
    (hi : KernelInv Γ b) {ε : ℝ} (hε : 0 < ε) (hfree : FreeOn Γ (region n b ε)) :
    letI := (stable_zero hi n).act
    letI := (stable_region hi n ε).act
    CellFactors Γ (Sampling.inclusion n b hε) ⌊localBound n ε (Fintype.card J)⌋₊ := by
  let _ := (stable_zero hi n).act
  let _ := (stable_region hi n ε).act
  exact cells_factor (localized_sampling density covers_lift hN hn hb hi hε hfree)
end TopologicalFLM.EquivariantMorse
