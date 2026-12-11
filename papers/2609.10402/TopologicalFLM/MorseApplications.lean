module

public import TopComb.Morse.Density
public import TopologicalFLM.FiniteGroupObstruction
public import TopologicalFLM.MatrixCells
public import TopologicalFLM.LocalSampling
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
  [MulAction G M] [ContMDiffConstSMul 𝓘(ℝ,E) ∞ G M]
local notation "I" => 𝓘(ℝ,E)

/-- Lemma 10, including the finite free equivariant CW model. -/
theorem superlevel_cw
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hi : ∀ (t : G) x,f (t • x) = f x)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x | a ≤ f x}) (hfree : FreeOn G {x | a ≤ f x})
    {d} (hd : ∀ x ∈ criticalPoints I f, a ≤ f x → finrank ℝ E ≤ d + manifoldMorseIndex I f x) :
    CellBand G M {x | b ≤ f x} {x | a ≤ f x} d :=
  superlevel_cw_of_inputs fine_morse_density f hf hi hab hc hfree hd

/-- The involution index conclusion of Remark 11. -/
theorem superlevel_index
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hi : ∀ (t : G) x,f (t • x) = f x)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x | a ≤ f x}) (hfree : FreeOn G {x | a ≤ f x})
    {d} (hd : ∀ x ∈ criticalPoints I f, a ≤ f x → finrank ℝ E ≤ d + manifoldMorseIndex I f x)
    (g : G) (hg : g ≠ 1) (hgg : g*g=1) :
    IndexLE (atLevel g f hi b) d :=
  superlevel_index_of_inputs fine_morse_density f hf hi hab hc hfree hd g hg hgg

open Sampling Permutations
open scoped Permutations
variable {Γ J : Type} [Group Γ] [Fintype Γ] [Fintype J] [MulAction Γ J]
/-- Lemma 22 for all finite groups with the localized variance bound. -/
theorem sampling_cw
    (hN : 2 ≤ Fintype.card J) {n : ℕ} (hn : 1 ≤ n) {b : Kernel J} (hb : Unit b)
    (hi : KernelInv Γ b) {ε : ℝ} (hε : 0 < ε) (hfree : FreeOn Γ (region n b ε)) :
    letI := (stable_zero hi n).act
    letI := (stable_region hi n ε).act
    CellFactors Γ (Sampling.inclusion n b hε) ⌊localBound n ε (Fintype.card J)⌋₊ :=
  sampling_cw_of_inputs fine_morse_density hN hn hb hi hε hfree

end TopologicalFLM.EquivariantMorse

namespace TopologicalFLM.GroupMatrix
open TopComb
open Set Topology Finset TauCeti ConnectedCover EquivariantMorse Permutations Filter
open scoped Classical Permutations Manifold ContDiff
variable {Γ I J : Type} [Group Γ] [Fintype Γ] [Fintype I] [Fintype J]
  [MulAction Γ I] [MulAction Γ J] [Nontrivial I] [Nontrivial J] (A : Data I J)
variable {ρ : ℝ} {X : Type} [TopologicalSpace X] [MulAction Γ X]

/-- The equivariant matrix theorem with a finite free CW target. -/
theorem matrix_cells (hρ : 0 < ρ)
    (hi : A.Invariant Γ) (hs : A.Separates Γ) (p : C(X,J → ℝ)) (hp : Equivariant Γ p)
    (hmem : ∀ x,p x ∈ A.region ρ) :
    MapsToCells Γ X (targetDim (Fintype.card I) (Fintype.card J) ρ) :=
  matrix_cells_of_inputs A fine_morse_density hρ hi hs p hp hmem

variable (K : AbstractSimplicialComplex J) [MulAction Γ K.Realization]
/-- The equivariant simplicial bound in terms of vertices and covering faces. -/
theorem simplicial_cells (B : Carrier K Γ I) :
    MapsToCells Γ K.Realization ⌊4*Real.log (Fintype.card J)*Real.log (Fintype.card I)⌋₊ :=
  simplicial_cells_of_inputs K fine_morse_density B

end TopologicalFLM.GroupMatrix

namespace TopologicalFLM.ConnectedCover
open TopComb TopComb.ConnectedCover
open Set Topology EquivariantMorse Examples ContinuousMap
variable {G V B Y : Type} [Group G] [Fintype G] [Nontrivial G] [Fintype V]
  (K : AbstractSimplicialComplex V) [TopologicalSpace B] [MetricSpace Y] [MulAction G Y]

/-- The explicit sheet-dependent bound for a principal cover whose base is homotopy dominated by a finite complex. -/
theorem explicit_dominated {p : C(Y,B)} (hp : IsQuotientCoveringMap p G) {d : ℕ} (hd : ConnectedBelow Y d)
    (a : C(B,K.Realization)) (b : C(K.Realization,B)) (hab : (ContinuousMap.id B).Homotopic (b.comp a)) :
    Bound d (Fintype.card G) (Fintype.card V) :=
  explicit_dominated_of_inputs K fine_morse_density covers_lift finite_dold hp hd a b hab

/-- Remark 15 for every nontrivial finite group acting freely on a sphere. -/
theorem spherical_explicit (d : ℕ)
    [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (g : G) (x : Sphere d), g • x = x → g = 1)
    (e : HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Bound d (Fintype.card G) (Fintype.card V) :=
  spherical_explicit_of_density K fine_morse_density d free e

end TopologicalFLM.ConnectedCover
