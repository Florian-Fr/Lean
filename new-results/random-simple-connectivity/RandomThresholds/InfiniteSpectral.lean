import RandomThresholds.SpectralSection
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Tactic.FunProp

noncomputable section

namespace RandomThresholds.InfiniteSpectral

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A spectral descent inequality for any complex Hilbert-space contraction.
    The positive part of the spectral excess has image in the fixed space;
    if there are no nonzero fixed vectors, that excess vanishes. -/
theorem no_fixed_spectral_gap
    (T : H →L[ℂ] H) (hSA : IsSelfAdjoint T) (lam : ℝ)
    (hlam : 0 ≤ lam) (hlam' : lam < (1/2 : ℝ))
    (hT : T ≤ algebraMap ℝ (H →L[ℂ] H) 1)
    (hpoly : T ≤ algebraMap ℝ (H →L[ℂ] H) lam + (1-lam) • T^2)
    (hfix : ∀ x : H, T x = x → x = 0) :
    T ≤ algebraMap ℝ (H →L[ℂ] H) (lam / (1-lam)) := by
  let a := lam / (1-lam)
  have hcont : Continuous (fun x : ℝ => max (x-a) 0) := by fun_prop
  have hspec : ∀ x ∈ spectrum ℝ T, x ≤ a ∨ x = 1 := by
    intro x hx
    have h1 : x ≤ 1 := (le_algebraMap_iff_spectrum_le hSA).mp hT x hx
    have h2 : x ≤ lam + (1-lam) * x^2 := by
      have hp : cfc (fun x : ℝ => x) T ≤ cfc (fun x : ℝ => lam + (1-lam) * x^2) T := by
        rw [cfc_id' ℝ T hSA, cfc_const_add lam (fun x : ℝ => (1-lam) * x^2) T (by fun_prop) hSA,
          cfc_const_mul (1-lam) (fun x : ℝ => x^2) T (by fun_prop), cfc_pow_id T 2 hSA]
        exact hpoly
      exact (cfc_le_iff _ _ T (by fun_prop) (by fun_prop) hSA).mp hp x hx
    rcases lt_or_eq_of_le h1 with hlt | heq
    · exact Or.inl (RandomThresholds.SpectralSection.eigenvalue_gap hlam hlam' hlt h2)
    · exact Or.inr heq
  let P : H →L[ℂ] H := cfc (fun x : ℝ => max (x-a) 0) T
  have hTP : T * P = P := by
    change T * cfc (fun x : ℝ => max (x-a) 0) T = cfc (fun x : ℝ => max (x-a) 0) T
    calc
      T * cfc (fun x : ℝ => max (x-a) 0) T =
        cfc (id : ℝ → ℝ) T * cfc (fun x : ℝ => max (x-a) 0) T := by rw [cfc_id ℝ T hSA]
      _ = _ := ?_
    rw [← cfc_mul (id : ℝ → ℝ) (fun x => max (x-a) 0) T (by fun_prop) hcont.continuousOn]
    apply cfc_congr
    intro x hx
    rcases hspec x hx with hle | rfl
    · simp [max_eq_right (sub_nonpos.mpr hle)]
    · simp
  have hP : P = 0 := by
    ext x
    have hh : T (P x) = P x := by
      have := congrArg (fun F : H →L[ℂ] H => F x) hTP
      exact this
    exact hfix (P x) hh
  rw [le_algebraMap_iff_spectrum_le hSA]
  intro x hx
  have hn : cfc (fun x : ℝ => max (x-a) 0) T ≤ 0 := by
    change P ≤ 0
    rw [hP]
  have hh := (cfc_nonpos_iff _ T hcont.continuousOn hSA).mp hn x hx
  exact sub_nonpos.mp (le_trans (le_max_left _ _) hh)

end RandomThresholds.InfiniteSpectral
