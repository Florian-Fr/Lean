module

public import TopComb.TransformationGroups.SemifreeDisks.InvariantField
public import TopComb.TransformationGroups.SemifreeDisks.InvariantSets
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# An invariant flow near the fixed points of a strip

Let the circle act smoothly on a boundaryless manifold `N`, and let `ψ : N → ℝ` be a smooth
invariant function with compact strip `ψ⁻¹[a, b]` that has no critical points on the fixed point set
in the strip. There is an invariant field with compact support along which `ψ` changes at a rate in
`[-1, 0]`, and at the rate `-1` on a compact neighbourhood of the fixed points of the strip
(`exists_field_near_fixedPoints`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Bundle Manifold MulAction Topology
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse

namespace TopComb.SemifreeDisks

section Regular

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- Critical points in terms of the derivative with values in the real numbers. -/
theorem isCriticalPointAt_iff {f : N → ℝ} {x : N} :
    IsCriticalPointAt J f x ↔ mvfderiv J f x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun v ↦
    congrArg (fun A : E →L[ℝ] ℝ ↦ A v) h⟩
  change (NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap ∘L (mfderiv J 𝓘(ℝ, ℝ) f x) = 0
  rw [show mfderiv J 𝓘(ℝ, ℝ) f x = 0 from h]
  exact ContinuousLinearMap.comp_zero _

/-- The set of regular points of a smooth function is open. -/
theorem isOpen_regular [IsManifold J ∞ N] {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) :
    IsOpen {x | ¬ IsCriticalPointAt J f x} := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have h := (TauCeti.isClosed_criticalPoints (hf.of_le (m := 1) (by simp))).isOpen_compl
  convert h using 1
  ext x
  exact not_congr (isCriticalPointAt_iff.trans TauCeti.mem_criticalPoints.symm)

end Regular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N] [MulAction Circle N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]

/-- **An invariant field near the fixed points of a strip.** -/
theorem exists_field_near_fixedPoints {ψ : N → ℝ} (hψ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ)
    (hψG : ∀ (g : Circle) x, ψ (g • x) = ψ x) {a b : ℝ} (hX : IsCompact (ψ ⁻¹' Icc a b))
    (hfix : ∀ x, ψ x ∈ Icc a b → (∀ g : Circle, g • x = x) → ¬ IsCriticalPointAt J ψ x) :
    ∃ (Y : (x : N) → TangentSpace J x) (O : Set N),
      ContMDiff J J.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle J N)) ∧
      IsCompact (tsupport Y) ∧ IsOpen O ∧ (∀ (g : Circle), ∀ x ∈ O, g • x ∈ O) ∧
      (∀ x, ψ x ∈ Icc a b → (∀ g : Circle, g • x = x) → x ∈ O) ∧
      (∀ x, mvfderiv J ψ x (Y x) ∈ Icc (-1 : ℝ) 0) ∧ (∀ x ∈ O, mvfderiv J ψ x (Y x) = -1) ∧
      ∀ (g : Circle) x, mfderiv J J (fun y : N ↦ g • y) x (Y x) = Y (g • x) := by
  have hcont : ContinuousSMul Circle N :=
    ⟨(contMDiff_smul (I := 𝓡 1) (I' := J) (n := ∞)).continuous⟩
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  let R : Set N := {x | ¬ IsCriticalPointAt J ψ x}
  have hR : IsOpen R := isOpen_regular hψ
  have hRG (g : Circle) (x : N) (hx : x ∈ R) : g • x ∈ R := by
    intro hc
    refine hx (ContinuousLinearMap.ext fun v ↦ ?_)
    have h1 := mfderiv_smul_of_invariant (I := 𝓡 1) hψ hψG g x v
    have h2 : mvfderiv J ψ (g • x) = 0 := isCriticalPointAt_iff.1 hc
    rw [h2] at h1
    exact h1.symm
  have hnf {x : N} (hx : x ∈ (freeSub N : Set N)ᶜ) (g : Circle) : g • x = x := by
    by_contra h
    exact hx ⟨g, h⟩
  have hF : IsCompact (ψ ⁻¹' Icc a b ∩ (freeSub N : Set N)ᶜ) :=
    hX.inter_right (isOpen_freeSub N).isClosed_compl
  obtain ⟨C₀, hC₀, hFC₀, hC₀R⟩ := exists_compact_between hF hR fun x hx ↦
    hfix x hx.1 (hnf hx.2)
  let C : Set N := (fun p : Circle × N ↦ p.1 • p.2) '' (univ ×ˢ C₀)
  have hC : IsCompact C := (isCompact_univ.prod hC₀).image continuous_smul
  have hC₀C : C₀ ⊆ C := fun x hx ↦ ⟨(1, x), ⟨mem_univ _, hx⟩, one_smul _ _⟩
  have hCG (g : Circle) (x : N) (hx : x ∈ C) : g • x ∈ C := by
    obtain ⟨⟨c, x⟩, ⟨-, hx⟩, rfl⟩ := hx
    exact ⟨(g * c, x), ⟨mem_univ _, hx⟩, mul_smul _ _ _⟩
  obtain ⟨Y, hY, hYc, hYr, hYC, hYG⟩ := exists_invariant_field (I := 𝓡 1) (G := Circle) hψ hψG hC
    hCG (by
      rintro _ ⟨⟨c, x⟩, ⟨-, hx⟩, rfl⟩
      exact hRG c x (hC₀R hx))
  refine ⟨Y, interior C, hY, hYc, isOpen_interior, fun g x hx ↦ ?_,
    fun x hx hg ↦ interior_mono hC₀C (hFC₀ ⟨hx, ?_⟩), hYr, fun x hx ↦ hYC x (interior_subset hx),
    hYG⟩
  · have h1 : C ⊆ Homeomorph.smul g ⁻¹' C := hCG g
    have h := interior_mono h1 hx
    rwa [← (Homeomorph.smul g).preimage_interior] at h
  · rintro ⟨g, h⟩
    exact h (hg g)

end TopComb.SemifreeDisks
