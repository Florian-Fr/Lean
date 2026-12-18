module

public import CoupledEmbeddability.GenericBumps
public import CoupledEmbeddability.GenericDensity
public import CoupledEmbeddability.GenericWhitney
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.Geometry.Manifold.ChartedSpace

@[expose] public section

/-! # Theorem 1.7(a): generic smooth coupled embeddings -/

noncomputable section

open Filter Metric Set Topology TopComb.Coupled
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {p q d : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (E p) M] [IsManifold 𝓘(ℝ, E p) ∞ M]
  [TopologicalSpace N] [ChartedSpace (E q) N] [IsManifold 𝓘(ℝ, E q) ∞ N]

local notation "SmoothMaps" =>
  C^∞⟮ModelWithCorners.prod 𝓘(ℝ, E p) 𝓘(ℝ, E q), M × N; 𝓘(ℝ, E d), E d⟯
local notation "ScalarMaps" => C^∞⟮ModelWithCorners.prod 𝓘(ℝ, E p) 𝓘(ℝ, E q), M × N; 𝓘(ℝ), ℝ⟯
local notation "Rectangles" => (M × M) × (N × N)

/-- Smooth maps whose rectangular differences avoid zero on a compact set form an open
set in the Whitney topology. -/
theorem isOpen_avoiding_rectangles {K : Set Rectangles} (hK : IsCompact K) :
    IsOpen {f : SmoothMaps | ∀ z ∈ K, rectangleDifference f z ≠ 0} := by
  have eval (g : Rectangles → M × N) (hg : Continuous g) :
      Continuous (fun z : SmoothMaps × Rectangles => z.1 (g z.2)) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      (continuous_fst.prodMk (hg.comp continuous_snd))
  have hrect : Continuous (fun z : SmoothMaps × Rectangles => rectangleDifference z.1 z.2) := by
    unfold rectangleDifference rectangularDifference
    have h₁₁ := eval (fun r => (r.1.1, r.2.1)) (by fun_prop)
    have h₂₂ := eval (fun r => (r.1.2, r.2.2)) (by fun_prop)
    have h₁₂ := eval (fun r => (r.1.1, r.2.2)) (by fun_prop)
    have h₂₁ := eval (fun r => (r.1.2, r.2.1)) (by fun_prop)
    exact ((h₁₁.add h₂₂).sub h₁₂).sub h₂₁
  refine isOpen_iff_mem_nhds.mpr fun f hf => ?_
  exact hK.eventually_forall_of_forall_eventually fun z hz =>
    (isOpen_ne_fun hrect continuous_const).mem_nhds (hf z hz)

private theorem dense_avoiding_rectangles [T2Space M] [T2Space N] [SigmaCompactSpace M]
    [SigmaCompactSpace N] {K : Set Rectangles} (hd : 2 * (p + q) < d)
    {ψ : ScalarMaps} (hψ : ∀ z ∈ K, rectangleDifference ψ z ≠ 0) :
    Dense {f : SmoothMaps | ∀ z ∈ K, rectangleDifference f z ≠ 0} := by
  refine dense_iff_inter_open.mpr fun O hO ⟨f, hf⟩ => ?_
  let P := whitneyPerturb f ψ
  have hP : IsOpen (P ⁻¹' O) := hO.preimage (continuous_whitneyPerturb f ψ)
  have hP₀ : 0 ∈ P ⁻¹' O := by simpa [P] using hf
  have hpert := dense_rectanglePerturbations hd f.contMDiff ψ.contMDiff hψ
  obtain ⟨v, hv, hgood⟩ := hpert.inter_open_nonempty _ hP ⟨0, hP₀⟩
  exact ⟨P v, hv, hgood⟩

/-- **Theorem 1.7(a)** of arXiv:2107.09816. For compact smooth manifolds of dimensions `p` and
`q`, the coupled embeddings form a dense `Gδ` set in the Whitney topology on smooth maps
`M × N → ℝ^d` when `d > 2(p+q)`. -/
theorem theorem_1_7_a [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    (hd : 2 * (p + q) < d) :
    IsGδ {f : SmoothMaps | IsCoupledEmbedding f} ∧ Dense {f : SmoothMaps | IsCoupledEmbedding f} := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E p) M
  let _ : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (E q) N
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof (E p) M
  let _ : SecondCountableTopology N := ChartedSpace.secondCountable_of_lindelof (E q) N
  let _ : BaireSpace SmoothMaps := baireSpace_smoothMaps
  let U (ψ : ScalarMaps) : Set Rectangles := {z | rectangleDifference ψ z ≠ 0}
  have hU (ψ : ScalarMaps) : IsOpen (U ψ) :=
    isOpen_ne_fun (continuous_rectangleDifference ψ.contMDiff.continuous) continuous_const
  have hcover : rectangleDomain M N ⊆ ⋃ ψ, U ψ := by
    intro z hz
    obtain ⟨ψ, hψ⟩ := exists_smooth_rectangle_bump (p := p) (q := q) hz.1 hz.2
    exact mem_iUnion.mpr ⟨ψ, by simpa [U, rectangleDifference] using
      (ne_of_eq_of_ne hψ one_ne_zero)⟩
  obtain ⟨K, hK, hKR⟩ := exists_subordinate_compact_cover (isOpen_rectangleDomain M N) hU hcover
  let A (n : ℕ) : Set SmoothMaps := {f | ∀ z ∈ K n, rectangleDifference f z ≠ 0}
  have hopen (n : ℕ) : IsOpen (A n) := isOpen_avoiding_rectangles (hK n).1
  have hdense (n : ℕ) : Dense (A n) := by
    rcases (K n).eq_empty_or_nonempty with h | h
    · simp [A, h]
    · obtain ⟨ψ, hψ⟩ := (hK n).2.2 h
      exact dense_avoiding_rectangles hd hψ
  have hEq : {f : SmoothMaps | IsCoupledEmbedding f} = ⋂ n, A n := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, A, isCoupledEmbedding_iff_rectangleDifference_ne_zero]
    constructor
    · intro h n z hz
      exact h z ((hK n).2.1 hz)
    · intro h z hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hKR.symm ▸ hz)
      exact h n z hn
  rw [hEq]
  exact ⟨IsGδ.iInter_of_isOpen hopen, dense_iInter_of_isOpen hopen hdense⟩

/-- Theorem 1.7(a) also gives a residual set of coupled embeddings in the decomposition-based
sense of Definition 1.1. -/
theorem theorem_1_7_a_decomposition [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    (hd : 2 * (p + q) < d) :
    {f : SmoothMaps | IsDecompositionCoupledEmbedding f} ∈ residual SmoothMaps := by
  let _ : BaireSpace SmoothMaps := baireSpace_smoothMaps
  have h := theorem_1_7_a (M := M) (N := N) hd
  refine mem_residual.mpr ⟨{f : SmoothMaps | IsCoupledEmbedding f}, ?_, h.1, h.2⟩
  intro f hf
  exact (show IsCoupledEmbedding f from hf).isDecompositionCoupledEmbedding

end CoupledEmbeddability
