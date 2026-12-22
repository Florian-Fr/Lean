module

public import ZeroMeanRoots.TorusGrid
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Zeros in balls determined by the spectrum

Theorem 1 of Kozma and Oravecz, *On the gaps between zeros of trigonometric
polynomials* (arXiv:math/0601021). For a pair of opposite frequencies, two
translations through a quarter period in opposite directions cancel both
terms in the sum of the translates. The cost in radius is exactly the
contribution of the pair to half of the spectral diameter.
-/

noncomputable section

namespace ZeroMeanRoots

open Real Finset Metric
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The Euclidean vector with integer coordinates `k`. -/
def frequencyVector (k : Fin n → ℤ) : V n := WithLp.toLp 2 fun i => (k i : ℝ)

/-- The diameter bound `D(S)` in Theorem 1. -/
def spectralDiameter (S : Finset (Fin n → ℤ)) : ℝ :=
  ∑ k ∈ S, 1 / (4 * ‖frequencyVector k‖)

/-- The character of frequency `k` on the universal cover of the torus. -/
def spectralCharacter (k : Fin n → ℤ) (x : V n) : ℂ :=
  Complex.exp ((↑(2 * π * ⟪frequencyVector k, x⟫) : ℂ) * Complex.I)

/-- A finite Fourier sum with integer frequencies. -/
def spectralSum (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (x : V n) : ℂ :=
  ∑ k ∈ S, a k * spectralCharacter k x

private theorem frequencyVector_neg (k : Fin n → ℤ) :
    frequencyVector (-k) = -frequencyVector k := by
  ext i
  simp [frequencyVector]

private theorem spectralCharacter_add (k : Fin n → ℤ) (x y : V n) :
    spectralCharacter k (x + y) = spectralCharacter k x * spectralCharacter k y := by
  simp only [spectralCharacter, inner_add_right, mul_add, Complex.ofReal_add,
    add_mul, Complex.exp_add]

private theorem quarter_step {k : Fin n → ℤ} (hk : k ≠ 0) :
    ∃ h : V n, ‖h‖ = 1 / (4 * ‖frequencyVector k‖) ∧ ⟪frequencyVector k, h⟫ = 1 / 4 := by
  have hne : frequencyVector k ≠ 0 := by
    intro he
    apply hk
    ext i
    have hi := congrArg (fun x : V n => x i) he
    simpa [frequencyVector] using hi
  have hp := norm_pos_iff.mpr hne
  refine ⟨(1 / (4 * ‖frequencyVector k‖ ^ 2) : ℝ) • frequencyVector k, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

private theorem quarter_cancel {k : Fin n → ℤ} {h : V n}
    (hh : ⟪frequencyVector k, h⟫ = 1 / 4) :
    spectralCharacter k h + spectralCharacter k (-h) = 0 := by
  rw [spectralCharacter, spectralCharacter, inner_neg_right, hh]
  rw [show 2 * π * (1 / 4) = π / 2 by ring, show 2 * π * -(1 / 4) = -π / 2 by ring]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I, add_neg_cancel]

private theorem spectralSum_translates (S : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) {k : Fin n → ℤ} (hk : k ∈ S) (hm : -k ∈ S)
    (hne : -k ≠ k) {h : V n} (hh : ⟪frequencyVector k, h⟫ = 1 / 4) (x : V n) :
    spectralSum ((S.erase k).erase (-k))
      (fun l => a l * (spectralCharacter l h + spectralCharacter l (-h))) x =
      spectralSum S a (x + h) + spectralSum S a (x + -h) := by
  have hneg : spectralCharacter (-k) h + spectralCharacter (-k) (-h) = 0 := by
    rw [add_comm]
    simpa only [neg_neg] using quarter_cancel (k := -k) (h := -h)
      (by rw [frequencyVector_neg, inner_neg_left, inner_neg_right, neg_neg, hh])
  unfold spectralSum
  rw [sum_erase_eq_sub (mem_erase.mpr ⟨hne, hm⟩), sum_erase_eq_sub hk]
  simp only [quarter_cancel hh, hneg, mul_zero, zero_mul, sub_zero, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [spectralCharacter_add, spectralCharacter_add]
  ring

/-- The real part of a finite Fourier sum with symmetric spectrum avoiding
zero vanishes in every Euclidean ball of radius `D(S)/2`. -/
theorem spectral_zero_lift (S : Finset (Fin n → ℤ)) (h0 : 0 ∉ S)
    (hs : ∀ k ∈ S, -k ∈ S) (a : (Fin n → ℤ) → ℂ) (c : V n) :
    ∃ x ∈ closedBall c (spectralDiameter S / 2), (spectralSum S a x).re = 0 := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · exact ⟨c, by simp [spectralDiameter], by simp [spectralSum]⟩
    have hk0 : k ≠ 0 := fun e => h0 (e ▸ hk)
    have hne : -k ≠ k := neg_ne_self.mpr hk0
    obtain ⟨h, hnorm, hh⟩ := quarter_step hk0
    let T := (S.erase k).erase (-k)
    have hsub : T ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hk)
    have hsym (l) (hl : l ∈ T) : -l ∈ T := by
      obtain ⟨hne₁, hl'⟩ := mem_erase.mp hl
      obtain ⟨hne₂, hlS⟩ := mem_erase.mp hl'
      exact mem_erase.mpr ⟨fun e => hne₂ (neg_injective e),
        mem_erase.mpr ⟨fun e => hne₁ (by rw [← e, neg_neg]), hs l hlS⟩⟩
    have hrad : spectralDiameter T / 2 + ‖h‖ = spectralDiameter S / 2 := by
      unfold spectralDiameter T
      rw [sum_erase_eq_sub (mem_erase.mpr ⟨hne, hs k hk⟩), sum_erase_eq_sub hk,
        frequencyVector_neg, norm_neg, hnorm]
      ring
    obtain ⟨x, hx, hz⟩ := ih T hsub (fun hT => h0 (hsub.1 hT)) hsym
      (fun l => a l * (spectralCharacter l h + spectralCharacter l (-h)))
    rw [spectralSum_translates S a hk (hs k hk) hne hh x, Complex.add_re] at hz
    have hball (u : V n) (hu : ‖u‖ = ‖h‖) : x + u ∈ closedBall c (spectralDiameter S / 2) := by
      rw [mem_closedBall, ← hrad]
      refine (dist_triangle (x + u) x c).trans ?_
      rw [add_comm x u, dist_add_self_left, hu, add_comm]
      exact add_le_add_left (mem_closedBall.mp hx) _
    have hp := hball h rfl
    have hm := hball (-h) (norm_neg _)
    have hc : Continuous fun z => (spectralSum S a z).re := by
      unfold spectralSum spectralCharacter
      fun_prop
    have hpc := (convex_closedBall c (spectralDiameter S / 2)).isPreconnected
    rcases le_total (spectralSum S a (x + h)).re 0 with hle | hle
    · exact hpc.intermediate_value hp hm hc.continuousOn ⟨hle, by linarith⟩
    · exact hpc.intermediate_value hm hp hc.continuousOn ⟨by linarith, hle⟩

/-- The Fourier sum on the flat torus. The character is the exponential
of the pairing of an integer frequency and a torus point. -/
def torusSpectralSum (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (t : Torus n) : ℂ :=
  ∑ k ∈ S, a k * (AddCircle.toCircle (∑ i, k i • t i) : ℂ)

/-- Pullback of the torus sum along the quotient map. -/
theorem torusSpectralSum_toTorus (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (x : V n) :
    torusSpectralSum S a (toTorus x) = spectralSum S a x := by
  refine sum_congr rfl fun k _ => ?_
  have hp : (∑ i, k i • toTorus x i) = (↑⟪frequencyVector k, x⟫ : S1) := by
    have h := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun i => (k i : ℝ) * x i) univ
    rw [PiLp.inner_apply]
    simp only [frequencyVector, Real.inner_apply, PiLp.toLp_apply]
    refine Eq.trans ?_ h.symm
    refine sum_congr rfl fun i _ => ?_
    rw [toTorus, PiLp.toLp_apply, ← zsmul_eq_mul]
    rfl
  rw [hp, AddCircle.toCircle_apply_mk, Circle.coe_exp, spectralCharacter, div_one]

/-- Integer translations preserve the lifted sum. -/
theorem spectralSum_periodic (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (x : V n) (k : Fin n → ℤ) :
    spectralSum S a (x + frequencyVector k) = spectralSum S a x := by
  rw [← torusSpectralSum_toTorus, ← torusSpectralSum_toTorus]
  congr 1
  ext i
  simp only [toTorus, PiLp.toLp_apply, PiLp.add_apply, frequencyVector, AddCircle.coe_add]
  rw [add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨k i, by rw [zsmul_eq_mul, mul_one]⟩

/-- The quotient map to the flat torus does not increase distances. -/
theorem dist_toTorus_le (x y : V n) : dist (toTorus x) (toTorus y) ≤ dist x y := by
  have he : toTorus x - toTorus y = toTorus (x - y : V n) := by
    ext i
    simp [toTorus]
  rw [dist_eq_norm, he, dist_eq_norm, PiLp.norm_eq_of_L2 (x - y)]
  simpa only [Real.norm_eq_abs, sq_abs] using norm_toTorus_le (x - y : V n)

/-- Kozma–Oravecz, Theorem 1. Every closed ball of radius `D(S)/2` in the
flat torus contains a zero of a real-valued Fourier sum with finite symmetric
spectrum `S` avoiding zero. -/
theorem kozma_oravecz_theorem_1 (S : Finset (Fin n → ℤ)) (h0 : 0 ∉ S)
    (hs : ∀ k ∈ S, -k ∈ S) (a : (Fin n → ℤ) → ℂ) (f : Torus n → ℝ)
    (hf : ∀ t, (f t : ℂ) = torusSpectralSum S a t) (c : Torus n) :
    ∃ t ∈ closedBall c (spectralDiameter S / 2), f t = 0 := by
  choose u hu using fun i => QuotientAddGroup.mk_surjective (c i)
  let y : V n := WithLp.toLp 2 u
  have hc : toTorus y = c := by
    ext i
    exact hu i
  obtain ⟨x, hx, hz⟩ := spectral_zero_lift S h0 hs a y
  refine ⟨toTorus x, ?_, ?_⟩
  · rw [← hc, mem_closedBall]
    exact (dist_toTorus_le x y).trans (mem_closedBall.mp hx)
  · rwa [← torusSpectralSum_toTorus, ← hf, Complex.ofReal_re] at hz

end ZeroMeanRoots
