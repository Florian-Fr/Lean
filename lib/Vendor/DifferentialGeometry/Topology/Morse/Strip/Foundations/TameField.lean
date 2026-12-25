module

public import DifferentialGeometry.Topology.Morse.RegularLevel.VectorField
public import DifferentialGeometry.Topology.Morse.Strip.Defs

/-!
# Fields of unit speed on tame strips

This file is not part of the upstream source; see `MODIFICATIONS.md`. It extends
`exists_unitSpeedVectorField_on_compact` from compact sets to closed subsets of a tame strip.
-/

public section

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff
open Set DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Unit speed on a closed part of a tame strip.** If `S` is a closed subset of a tame strip
`f ⁻¹' [a, b]` without critical points of `f`, there is a complete smooth vector field `V` with
`-1 ≤ df(V) ≤ 0` everywhere and `df(V) = -1` on `S`. -/
theorem TameStrip.exists_unitSpeedVectorField {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {f : M → ℝ} {a b : ℝ}
    (h : TameStrip I f a b) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {S : Set M} (hS : IsClosed S)
    (hSs : S ⊆ f ⁻¹' Icc a b) (hreg : ∀ x ∈ S, ¬ Morse.IsCriticalPointAt I f x) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : M => (⟨x, V x⟩ : TangentBundle I M)) ∧
      (∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ V) ∧
      (∀ x ∈ S,
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) = -1) ∧
      (∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ∧
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ≤ 0) := by
  obtain ⟨W, K, hW, hWc, hK, hK', hr⟩ := h
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : NormalSpace M := inferInstance
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨V₀, hV₀, -, hV₀S, hV₀r⟩ := Morse.exists_unitSpeedVectorField_on_compact I f hf (S ∩ L)
    (hL.inter_left hS) fun x hx => hreg x hx.1
  obtain ⟨κ, hκ1, hκ0, hκ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
    (n := (⊤ : ℕ∞)) hK' hKL
  set V : (x : M) → TangentSpace I x := fun x => κ x • V₀ x + (1 - κ x) • W x with hV
  have hVs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : M => (⟨x, V x⟩ : TangentBundle I M)) :=
    (κ.contMDiff.smul_section hV₀).add_section ((contMDiff_const.sub κ.contMDiff).smul_section hW)
  have hdV : ∀ x, (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) =
      κ x * (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V₀ x)) +
        (1 - κ x) * (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (W x)) := by
    intro x
    simp only [hV, map_add, map_smul, smul_eq_mul]
  have hVW : ∀ x ∉ L, V x = W x := fun x hx => by simp [hV, hκ0 x hx]
  have hκK : ∀ x ∈ K, κ x = 1 := fun x hx => hκ1.self_of_nhdsSet x hx
  refine ⟨V, hVs, exists_globalIntegralCurve_of_eq_off_compact V W hVs hW hWc hL hVW,
    fun x hx => ?_, fun x => ?_⟩
  · rw [hdV x]
    by_cases hxK : x ∈ K
    · rw [hκK x hxK, hV₀S x ⟨hx, interior_subset (hKL hxK)⟩]; ring
    · rw [(hr x hxK).2 (hSs hx)]
      by_cases hxL : x ∈ L
      · rw [hV₀S x ⟨hx, hxL⟩]; ring
      · rw [hκ0 x hxL]; ring
  · rw [hdV x]
    by_cases hxK : x ∈ K
    · rw [hκK x hxK]
      have := hV₀r x
      constructor <;> linarith [this.1, this.2]
    · have h1 := hV₀r x
      have h2 := (hr x hxK).1
      have h3 := hκ01 x
      have h4 := mul_le_mul_of_nonneg_left h1.1 h3.1
      have h5 := mul_le_mul_of_nonneg_left h1.2 h3.1
      have h6 := mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.2 h3.2)
      have h7 := mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 h3.2)
      constructor <;> linarith

end DifferentialGeometry.Topology
