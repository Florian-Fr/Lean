module

public import NonlinearLL.Main

/-!
# Smooth real phases for the complex Hobby–Rice theorem

V. Rutherfoord, *On the Lazarev-Lieb Extension of the Hobby-Rice Theorem*,
arXiv:1212.5759, Theorem 2 and Corollary 4. Keeping the lift on the positive
half of the sphere gives a nondecreasing phase with controlled variation. The bound
`1 + 2πn` comes from Corollary 1.4 of arXiv:1906.04417; it implies the bound `5πn + 1` of
Corollary 4.
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Set MeasureTheory TopComb.MotionPlanning
open TopComb.Examples (Sphere)

namespace NonlinearLL

/-- A zero of an odd test map has a smooth nondecreasing lift in the phase interval
from zero to `π n`. This uses the lifted sphere map of arXiv:1906.04417, Theorem 3.5. -/
theorem exists_monotone_phase_zero (n : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ n) (ψ : SmoothCircleMap → E)
    (hψ : Continuous ψ) (hodd : ∀ h, ψ (-h) = -ψ h) :
    ∃ g : SmoothMono, ψ (phase g) = 0 ∧ SmoothMono.const 0 ≤ g ∧
      g ≤ SmoothMono.const (n * Real.pi) := by
  obtain ⟨β, ho, hb⟩ := phaseSystem.exists_equivariant_sphere_map n (SmoothMono.const 0)
  let F : C(Sphere n, E) := ⟨fun x => ψ (β x), hψ.comp β.continuous⟩
  have hF (x : Sphere n) : F (-x) = -F x := by
    change ψ (β (-x)) = -ψ (β x)
    rw [ho, hodd]
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere_finrank hdim F hF
  obtain ⟨y, hy, hz⟩ : ∃ y : Sphere n, IsPositive y.val ∧ F y = 0 := by
    rcases sphere_positive_or_neg x with h | h
    · exact ⟨x, h, hx⟩
    · exact ⟨-x, h, by rw [hF, hx, neg_zero]⟩
  obtain ⟨g, hg, hu, he⟩ := hb y hy
  change ψ (β y) = 0 at hz
  rw [he] at hz
  refine ⟨g, hz, hg, fun t ht => ?_⟩
  simpa using hu t ht

/-- Theorem 2 and Corollary 4 of arXiv:1212.5759 with a monotone real phase and
the bound `1 + 2π n` from arXiv:1906.04417, Corollary 1.4. -/
theorem exists_real_phase_w11_le (n : ℕ) (f : Fin n → ℝ → ℂ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Icc 0 1) ∧ MonotoneOn θ (Icc 0 1) ∧
      w11 (fun t => Complex.exp ((θ t : ℂ) * Complex.I)) ≤ 1 + 2 * Real.pi * n ∧
      ∀ j, ∫ t in (0 : ℝ)..1, f j t * Complex.exp ((θ t : ℂ) * Complex.I) = 0 := by
  have hd : Module.finrank ℝ (Fin n → ℂ) ≤ 2 * n := by
    rw [finrank_real_of_complex]
    simp
  obtain ⟨g, hz, hl, hu⟩ := exists_monotone_phase_zero (2 * n) hd (testMap f)
    (continuous_testMap hf) (testMap_neg f)
  refine ⟨g, g.smooth, g.monotoneOn, ?_, fun j => congrFun hz j⟩
  change w11 (phase g) ≤ _
  convert w11_phase_le hl hu using 1
  push_cast
  ring

end NonlinearLL
