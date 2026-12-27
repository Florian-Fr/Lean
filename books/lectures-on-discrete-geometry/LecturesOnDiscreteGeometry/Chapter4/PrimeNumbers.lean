module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import TauCeti.NumberTheory.PrimeCounting.Asymptotics

/-!
# Chapter 4: The density of the primes

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.2, pp. 52–53.

`Nat.primeCounting n` is the number of primes that are at most `n`.
-/

public section

open Filter Asymptotics Topology
open Nat (primeCounting)

namespace LecturesOnDiscreteGeometry

/-- **The prime number theorem** (p. 53): `π(n) = (1 + o(1)) n / ln n`. -/
theorem page_53_prime_number_theorem :
    (fun n : ℕ => (primeCounting n : ℝ)) ~[atTop] fun n : ℕ => (n : ℝ) / Real.log n := by
  have h := (TauCeti.isEquivalent_primeCounting_floor_const_mul zero_le_one).comp_tendsto
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

/-- **Chebyshev's bounds** (p. 53). There are positive constants `c` and `C` such that
`c n / ln n < π(n) < C n / ln n` for all `n ≥ 2`. -/
theorem page_53_chebyshev : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    c * (n / Real.log n) < primeCounting n ∧ (primeCounting n : ℝ) < C * (n / Real.log n) := by
  have hpos : ∀ n : ℕ, 2 ≤ n → 0 < (n : ℝ) / Real.log n := fun n hn =>
    div_pos (by positivity) (Real.log_pos (by exact_mod_cast hn))
  have hpi : ∀ n : ℕ, 2 ≤ n → (0 : ℝ) < primeCounting n := fun n hn => by
    have h := Nat.monotone_primeCounting hn
    rw [show primeCounting 2 = 1 by decide] at h
    exact_mod_cast h
  have h1 : Tendsto (fun n : ℕ => (primeCounting n : ℝ) / (n / Real.log n)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one ((eventually_ge_atTop 2).mono fun n hn => (hpos n hn).ne')).1
      page_53_prime_number_theorem
  have h2 := h1.inv₀ one_ne_zero
  obtain ⟨C, hC⟩ := h1.bddAbove_range
  obtain ⟨D, hD⟩ := h2.bddAbove_range
  have hC' := fun n => hC (Set.mem_range_self n)
  have hD' := fun n => hD (Set.mem_range_self n)
  have hD0 : 0 < D := (inv_pos.2 (div_pos (hpi 2 le_rfl) (hpos 2 le_rfl))).trans_le (hD' 2)
  have hC0 : 0 < C := (div_pos (hpi 2 le_rfl) (hpos 2 le_rfl)).trans_le (hC' 2)
  refine ⟨(D + 1)⁻¹, C + 1, by positivity, by positivity, fun n hn => ⟨?_, ?_⟩⟩
  · have h3 := hD' n
    simp only [inv_div] at h3
    rw [div_le_iff₀ (hpi n hn)] at h3
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith [hpi n hn]
  · have h3 := hC' n
    rw [div_le_iff₀ (hpos n hn)] at h3
    linarith [hpos n hn]

/-- **Dirichlet's theorem** (p. 53). An arithmetic progression `a, a + d, a + 2 d, …` with
relatively prime `a` and `d ≥ 1` contains infinitely many primes. -/
theorem page_53_dirichlet {a d : ℕ} (hd : 1 ≤ d) (h : a.Coprime d) :
    {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = a + k * d}.Infinite := by
  have h1 := Nat.infinite_setOfPred_prime_and_modEq (q := d) (a := a) (by omega) h
  refine (h1.sdiff (Set.finite_lt_nat a)).mono ?_
  rintro p ⟨hp1, hp2⟩
  refine ⟨hp1.1, ?_⟩
  have h2 : a ≤ p := not_lt.1 hp2
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h2).1 hp1.2.symm
  exact ⟨k, by rw [mul_comm k d, ← hk]; omega⟩

end LecturesOnDiscreteGeometry
