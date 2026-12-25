/-
This file is modified. Source: qinz1yang/differential-geometry at revision
260d78bde1734eea2c25ed8b015c254d680f481f. The changes are listed in
`Vendor/DifferentialGeometry/MODIFICATIONS.md`: strips need not be compact, but only tame.
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import DifferentialGeometry.Topology.Morse.Defs
public import DifferentialGeometry.Topology.Morse.Strip.CompleteField

@[expose] public section

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff ContinuousMap
open Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def hessianAt (I : ModelWithCorners ℝ E H) (f : M → ℝ) (p : M) : QuadraticForm ℝ E :=
  Morse.chartHessianAt (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p)

def morseIndex (I : ModelWithCorners ℝ E H) (f : M → ℝ) (p : M) : ℕ :=
  sigNeg (hessianAt I f p)

/-- **Tame strips.** The strip `f ⁻¹' [a, b]` is *tame* if it is a product outside a compact set:
there are a compact set `K` and a complete smooth vector field `V` with `-1 ≤ df(V) ≤ 0` outside
`K` and `df(V) = -1` at the points of the strip outside `K`. Compact strips are tame
(`TameStrip.of_isCompact`). -/
def TameStrip (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (f : M → ℝ) (a b : ℝ) : Prop :=
  ∃ (V : (x : M) → TangentSpace I x) (K : Set M),
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
    (∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ V) ∧ IsCompact K ∧ IsClosed K ∧
    ∀ x ∉ K, (-1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ∧
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ≤ 0) ∧
      (f x ∈ Icc a b →
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) = -1)

structure MorseStrip (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (f : M → ℝ) (a b : ℝ) :
    Prop where
  smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  lt : a < b
  tame : TameStrip I f a b
  regular : ∀ x, f x = a ∨ f x = b → ¬ Morse.IsCriticalPointAt I f x
  nondegenerate : ∀ x, f x ∈ Ioo a b →
    Morse.IsCriticalPointAt I f x → Morse.IsNondegenerateCriticalPointAt I f x

structure ModifiedWithin (f : M → ℝ) (a b : ℝ) (g : M → ℝ) : Prop where
  eqOn : EqOn g f (f ⁻¹' Ioo a b)ᶜ
  mapsTo : MapsTo g (f ⁻¹' Ioo a b) (Ioo a b)
  eqOff : ∃ K : Set M, IsCompact K ∧ IsClosed K ∧ EqOn g f Kᶜ

def isSelfIndexing (I : ModelWithCorners ℝ E H) (f : M → ℝ) (a b : ℝ) : Prop :=
  ∀ p q, f p ∈ Ioo a b → f q ∈ Ioo a b →
    Morse.IsCriticalPointAt I f p → Morse.IsCriticalPointAt I f q →
    morseIndex I f p < morseIndex I f q → f p < f q

def isHomotopyEquivInclusion {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ e : A ≃ₕ B, ∀ x : A, (e x : X) = x

namespace ModifiedWithin

variable {f g : M → ℝ} {a b : ℝ}

protected theorem refl (f : M → ℝ) (a b : ℝ) : ModifiedWithin f a b f :=
  ⟨fun _ _ => rfl, fun _ hx => hx, ∅, isCompact_empty, isClosed_empty, fun _ _ => rfl⟩

/-- For a compact strip the control outside a compact set is no condition. -/
theorem of_isCompact (hf : Continuous f) (hc : IsCompact (f ⁻¹' Icc a b))
    (h₁ : EqOn g f (f ⁻¹' Ioo a b)ᶜ) (h₂ : MapsTo g (f ⁻¹' Ioo a b) (Ioo a b)) :
    ModifiedWithin f a b g :=
  ⟨h₁, h₂, f ⁻¹' Icc a b, hc, isClosed_Icc.preimage hf,
    h₁.mono (compl_subset_compl.2 (preimage_mono Ioo_subset_Icc_self))⟩

theorem preimage_Ioo (h : ModifiedWithin f a b g) : g ⁻¹' Ioo a b = f ⁻¹' Ioo a b := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · exact ⟨fun _ => hx, fun _ => h.mapsTo hx⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_Icc (h : ModifiedWithin f a b g) : g ⁻¹' Icc a b = f ⁻¹' Icc a b := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    exact ⟨fun _ => Ioo_subset_Icc_self hx, fun _ => Ioo_subset_Icc_self hg⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_singleton_left (h : ModifiedWithin f a b g) : g ⁻¹' {a} = f ⁻¹' {a} := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h' => (hg.1.ne' h').elim, fun h' => (hx.1.ne' h').elim⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_singleton_right (h : ModifiedWithin f a b g) : g ⁻¹' {b} = f ⁻¹' {b} := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h' => (hg.2.ne h').elim, fun h' => (hx.2.ne h').elim⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_Iic_left (h : ModifiedWithin f a b g) : g ⁻¹' Iic a = f ⁻¹' Iic a := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    simp only [mem_preimage, mem_Iic]
    exact ⟨fun h' => absurd h' (not_le.mpr hg.1), fun h' => absurd h' (not_le.mpr hx.1)⟩
  · simp only [mem_preimage, h.eqOn hx]

theorem preimage_Iic_right (h : ModifiedWithin f a b g) : g ⁻¹' Iic b = f ⁻¹' Iic b := by
  ext x
  by_cases hx : f x ∈ Ioo a b
  · have hg := h.mapsTo hx
    simp only [mem_preimage, mem_Iic]
    exact ⟨fun _ => hx.2.le, fun _ => hg.2.le⟩
  · simp only [mem_preimage, h.eqOn hx]

protected theorem trans {k : M → ℝ} (h₁ : ModifiedWithin f a b g) (h₂ : ModifiedWithin g a b k) :
    ModifiedWithin f a b k := by
  obtain ⟨K₁, hK₁, hK₁', h₁K⟩ := h₁.eqOff
  obtain ⟨K₂, hK₂, hK₂', h₂K⟩ := h₂.eqOff
  refine ⟨fun x hx => ?_, fun x hx => h₂.mapsTo (h₁.mapsTo hx), K₁ ∪ K₂, hK₁.union hK₂,
    hK₁'.union hK₂', fun x hx => (h₂K fun h => hx (Or.inr h)).trans (h₁K fun h => hx (Or.inl h))⟩
  have hx' : x ∈ (g ⁻¹' Ioo a b)ᶜ := by
    rw [h₁.preimage_Ioo]
    exact hx
  exact (h₂.eqOn hx').trans (h₁.eqOn hx)

end ModifiedWithin

section Tame

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {f g : M → ℝ} {a b a' b' : ℝ}

/-- **Compact strips are tame.** -/
theorem TameStrip.of_isCompact (hf : Continuous f) (hc : IsCompact (f ⁻¹' Icc a b)) :
    TameStrip I f a b := by
  refine ⟨fun x => (0 : TangentSpace I x), f ⁻¹' Icc a b,
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _),
    fun x => ⟨fun _ => x, rfl, isMIntegralCurve_const rfl⟩, hc, isClosed_Icc.preimage hf,
    fun x hx => ⟨?_, fun h => absurd h hx⟩⟩
  simp

theorem TameStrip.exists_compact_of_isCriticalPointAt (h : TameStrip I f a b) :
    ∃ K : Set M, IsCompact K ∧ IsClosed K ∧
      ∀ x, f x ∈ Icc a b → Morse.IsCriticalPointAt I f x → x ∈ K := by
  obtain ⟨V, K, -, -, hK, hK', hr⟩ := h
  refine ⟨K, hK, hK', fun x hx hc => ?_⟩
  by_contra hxK
  have h1 := (hr x hxK).2 hx
  unfold Morse.IsCriticalPointAt at hc
  rw [hc] at h1
  simp at h1

theorem TameStrip.isCompact_critical (h : TameStrip I f a b) (hf : Continuous f)
    (hc : IsClosed {x | Morse.IsCriticalPointAt I f x}) :
    IsCompact (f ⁻¹' Icc a b ∩ {x | Morse.IsCriticalPointAt I f x}) := by
  obtain ⟨K, hK, -, hsub⟩ := h.exists_compact_of_isCriticalPointAt
  exact hK.of_isClosed_subset ((isClosed_Icc.preimage hf).inter hc) fun x hx => hsub x hx.1 hx.2

theorem TameStrip.mono (h : TameStrip I f a b) (ha : a ≤ a') (hb : b' ≤ b) :
    TameStrip I f a' b' := by
  obtain ⟨V, K, hV, hcV, hK, hK', hr⟩ := h
  exact ⟨V, K, hV, hcV, hK, hK', fun x hx => ⟨(hr x hx).1, fun h => (hr x hx).2
    (Icc_subset_Icc ha hb h)⟩⟩

/-- **A change on a compact part keeps the strip tame.** -/
theorem ModifiedWithin.tameStrip (h : ModifiedWithin f a b g) (hf : TameStrip I f a b) :
    TameStrip I g a b := by
  obtain ⟨V, K, hV, hcV, hK, hK', hr⟩ := hf
  obtain ⟨K₁, hK₁, hK₁', h₁⟩ := h.eqOff
  refine ⟨V, K ∪ K₁, hV, hcV, hK.union hK₁, hK'.union hK₁', fun x hx => ?_⟩
  have hx₁ : x ∉ K₁ := fun h => hx (Or.inr h)
  have hev : g =ᶠ[nhds x] f := by
    filter_upwards [hK₁'.isOpen_compl.mem_nhds hx₁] with y hy using h₁ hy
  have hd : (NormedSpace.fromTangentSpace (g x)) ((mfderiv I 𝓘(ℝ, ℝ) g x) (V x)) =
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) := by
    rw [hev.mfderiv_eq]
    rfl
  rw [hd, h₁ hx₁]
  exact hr x fun h => hx (Or.inl h)

end Tame

theorem isHomotopyEquivInclusion_refl {X : Type*} [TopologicalSpace X] (A : Set X) :
    isHomotopyEquivInclusion A A :=
  ⟨ContinuousMap.HomotopyEquiv.refl A, fun _ => rfl⟩

theorem isHomotopyEquivInclusion.subset {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : isHomotopyEquivInclusion A B) : A ⊆ B := by
  obtain ⟨e, he⟩ := h
  intro x hx
  have hmem : ((e ⟨x, hx⟩ : B) : X) ∈ B := (e ⟨x, hx⟩).2
  rwa [he ⟨x, hx⟩] at hmem

end

end DifferentialGeometry.Topology
