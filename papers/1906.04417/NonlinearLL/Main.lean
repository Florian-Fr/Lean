module

public import NonlinearLL.LiftedPlanner
public import NonlinearLL.Integrals
public import TopComb.MotionPlanning.Theorem
public import TopComb.MotionPlanning.BorsukUlam
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# The nonlinear Lazarev–Lieb theorem

The concrete lifted planner gives equivariant sphere maps with controlled
monotone lifts. The exact phase-norm identity gives the bound, and
Borsuk–Ulam gives the zero. No existence theorem from the paper is assumed.
-/

noncomputable section

open Set MeasureTheory TopComb.MotionPlanning
open TopComb.Examples (Sphere)

namespace NonlinearLL

/-- Section 4 satisfies the abstract hypotheses of Theorem 3.5. -/
def phaseSystem : LiftedSystem phase rho (Neg.neg : SmoothCircleMap → SmoothCircleMap)
    (fun g₀ g₁ : SmoothMono => g₀ ≤ g₁) where
  planner := liftedPlanner
  continuous_φ := continuous_phase
  continuous_ρ := continuous_rho
  continuous_σ := SmoothCircleMap.continuous_neg
  involutive_σ := neg_neg
  equivariant := phase_rho
  refl := le_refl
  trans := le_trans
  step := le_rho
  mono := fun {a b} h => (rho_le_rho_iff a b).mpr h
  bounds := fun _ _ _ t hw hg _ => liftedPlanner_between hw hg t

/-- The equivariant sphere map lands entirely in the required norm sublevel. -/
theorem exists_bounded_sphere_map (n : ℕ) :
    ∃ β : C(Sphere n, SmoothCircleMap), (∀ x, β (-x) = -β x) ∧
      ∀ x, w11 (β x) ≤ 1 + Real.pi * n := by
  obtain ⟨β, ho, hb⟩ := phaseSystem.exists_equivariant_sphere_map n (SmoothMono.const 0)
  have hpos (x : Sphere n) (hx : IsPositive x.val) : w11 (β x) ≤ 1 + Real.pi * n := by
    obtain ⟨g, hg₀, hg₁, heq⟩ := hb x hx
    rw [heq]
    have hu : g ≤ SmoothMono.const (n * Real.pi) := by
      intro t ht
      have hh := hg₁ t ht
      simpa using hh
    have h := w11_phase_le hg₀ hu
    simpa [mul_comm] using h
  refine ⟨β, ho, fun x => ?_⟩
  rcases sphere_positive_or_neg x with hx | hx
  · exact hpos x hx
  · have h := hpos (-x) hx
    rw [ho] at h
    change w11 (-((β x) : ℝ → ℂ)) ≤ _ at h
    simpa only [w11_neg] using h

/-- Theorem 1.3, allowing any finite-dimensional real target of dimension at most `n`. -/
theorem exists_zero_w11_le_finrank (n : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ n) (ψ : SmoothCircleMap → E)
    (hψ : Continuous ψ) (hodd : ∀ h, ψ (-h) = -ψ h) :
    ∃ h, ψ h = 0 ∧ w11 h ≤ 1 + Real.pi * n := by
  obtain ⟨β, ho, hb⟩ := exists_bounded_sphere_map n
  let F : C(Sphere n, E) := ⟨fun x => ψ (β x), hψ.comp β.continuous⟩
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere_finrank hdim F (by
    intro x
    change ψ (β (-x)) = -ψ (β x)
    rw [ho, hodd])
  exact ⟨β x, hx, hb x⟩

/-- Theorem 1.3 in the paper's stated real-coordinate form. -/
theorem exists_zero_w11_le (n : ℕ) (ψ : SmoothCircleMap → (Fin n → ℝ))
    (hψ : Continuous ψ) (hodd : ∀ h, ψ (-h) = -ψ h) :
    ∃ h, ψ h = 0 ∧ w11 h ≤ 1 + Real.pi * n :=
  exists_zero_w11_le_finrank n (by simp) ψ hψ hodd

/-- Corollary 1.4: simultaneous annihilation of arbitrary complex L¹ data,
with the quantitative `1 + 2*π*n` norm bound. -/
theorem lazarev_lieb (n : ℕ) (f : Fin n → ℝ → ℂ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    ∃ h : SmoothCircleMap, w11 h ≤ 1 + 2 * Real.pi * n ∧
      ∀ j, ∫ x in (0 : ℝ)..1, f j x * h x = 0 := by
  have hdim : Module.finrank ℝ (Fin n → ℂ) ≤ 2 * n := by
    rw [finrank_real_of_complex]
    simp
  obtain ⟨h, hz, hb⟩ := exists_zero_w11_le_finrank (2 * n) hdim (testMap f)
    (continuous_testMap hf) (testMap_neg f)
  refine ⟨h, ?_, fun j => congrFun hz j⟩
  convert hb using 1
  push_cast
  ring

/-- Theorem 1.2 (the original Lazarev–Lieb existence assertion) follows by
forgetting the quantitative bound in Corollary 1.4. -/
theorem lazarev_lieb_unbounded (n : ℕ) (f : Fin n → ℝ → ℂ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    ∃ h : SmoothCircleMap, ∀ j, ∫ x in (0 : ℝ)..1, f j x * h x = 0 := by
  obtain ⟨h, _, hh⟩ := lazarev_lieb n f hf
  exact ⟨h, hh⟩

end NonlinearLL
