module

public import TopComb.Combinatorics.Binary
public import Trapezoid.HurwitzRadon
import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! # The binary dimensions of the two- and three-sphere test maps -/

namespace Trapezoid

open TauCeti
open TopComb (DisjointBits disjointBits_of_lt_pow_dvd disjointBits_of_sum_two_pow_sub_one
  ceiling_gap_succ_le)

/-- The smallest power of two at least as large as the Hurwitz–Radon number of d. -/
def ceilingRho (d : ℕ) : ℕ := 2^Nat.clog 2 (radonHurwitz d)

theorem rho_le_ceilingRho (d : ℕ) : radonHurwitz d ≤ ceilingRho d :=
  Nat.le_pow_clog (by decide) _

theorem ceilingRho_le_pow {d k : ℕ} (h : radonHurwitz d ≤ 2^k) : ceilingRho d ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow h)

private theorem disjointBits_two_mul {d a : ℕ} (hd : 0<d) (ha : a<ceilingRho d) :
    DisjointBits a (2*d) := by
  apply disjointBits_of_lt_pow_dvd (ha.trans_le (ceilingRho_le_pow (rho_le_two_pow_factorization hd)))
  exact dvd_mul_of_dvd_right ((Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl) 2

/-- The binary hypothesis of Lemma 6 for Theorem 1, including odd d. -/
theorem main_disjointBits {d : ℕ} (hd : 0<d) : DisjointBits (2*d) (radonHurwitz d-1) := by
  have pos := rho_pos hd
  have ceil := rho_le_ceilingRho d
  exact (disjointBits_two_mul hd (by omega)).symm

/-- The three dimensions in the proof of Theorem 3 have pairwise disjoint binary digits. -/
theorem refined_disjointBits {d : ℕ} (hd : 0<d) :
    DisjointBits (ceilingRho d-radonHurwitz d) (radonHurwitz d-1) ∧
    DisjointBits (ceilingRho d-radonHurwitz d) (2*d) ∧
    DisjointBits (radonHurwitz d-1) (2*d) := by
  have pos := rho_pos hd
  have ceil := rho_le_ceilingRho d
  refine ⟨disjointBits_of_sum_two_pow_sub_one (k := Nat.clog 2 (radonHurwitz d)) ?_,
    disjointBits_two_mul hd (by omega),(main_disjointBits hd).symm⟩
  change ceilingRho d-radonHurwitz d + (radonHurwitz d-1) = ceilingRho d-1
  omega

/-- The first argument of the trilinear map is a coordinate subspace of its second. -/
theorem refined_input_le {d : ℕ} (hd : 0<d) : ceilingRho d-radonHurwitz d+1 ≤ radonHurwitz d :=
  ceiling_gap_succ_le (rho_pos hd)

end Trapezoid
