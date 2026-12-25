/-
This file is modified. Source: qinz1yang/differential-geometry at revision
260d78bde1734eea2c25ed8b015c254d680f481f. The changes are listed in
`Vendor/DifferentialGeometry/MODIFICATIONS.md`: strips need not be compact, but only tame.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike

@[expose] public section

open Set Filter

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

def isCrossingField (I : ModelWithCorners ℝ (Fin n → ℝ) H) [IsManifold I ∞ M] (f : M → ℝ)
    (a' b' : ℝ) (V' : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, V' x⟩ : TangentBundle I M)) ∧
    (∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ V') ∧
    (∃ K : Set M, IsCompact K ∧ ∀ x, f x ∈ Icc a' b' → x ∉ K → dfV I f V' x = -1) ∧
    ∃ η₀ : ℝ, 0 < η₀ ∧ 2 * η₀ < b' - a' ∧
      (∀ x, f x ∈ Icc a' (a' + η₀) ∪ Icc (b' - η₀) b' → dfV I f V' x = -1) ∧
      ∀ x, f x ∈ Icc a' b' → ∀ γ : ℝ → M, γ 0 = x → IsMIntegralCurve γ V' →
        ∃ t, 0 ≤ t ∧ f (γ t) ≤ a'

end DifferentialGeometry.Topology
