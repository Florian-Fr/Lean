module

public import TopComb.ChainOpt.Realize

/-!
# Sharp bound on the squared norm

The secant inequality and the Euler characteristic give a lower
bound, realized by a balanced distribution of even Betti numbers.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

/-- The secant bound including the mass in odd degrees. -/
theorem lower (h : Feasible (2*k) a r) (ha : ∀ i ≤ 2*k, a i = m) (q : ℕ) :
    (2*q+1)*(m + ∑ i ∈ range k, betti a r (2*i+1)) ≤
      squares (2*k) a r + (k+1)*(q*(q+1)) := by
  have he := secant_sum (fun i => betti a r (2*i)) (k+1) q
  rw [parity_mass h ha,charge] at he
  rw [even_cost]
  exact he.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)

theorem attain (ha : ∀ i ≤ 2*k, a i = m) {b : ℕ → ℕ} (hb : (∑ i ∈ range (k+1), b i) = m)
    {q : ℕ} (hc : ∀ i ≤ k, b i = q ∨ b i = q+1) :
    (2*q+1)*m = squares (2*k) a (realize b m) + (k+1)*(q*(q+1)) := by
  rw [realize_cost hb ha]
  have he := (charge_eq b (k+1) q).mpr fun i hi => hc i (Nat.le_of_lt_succ hi)
  rw [hb] at he
  exact he

theorem balanced_maximum (ha : ∀ i ≤ 2*k, a i = m) {b : ℕ → ℕ}
    (hb : (∑ i ∈ range (k+1), b i) = m) {q : ℕ}
    (hc : ∀ i ≤ k, b i = q ∨ b i = q+1) : Maximum (2*k) a (realize b m) := by
  refine (maximum_iff (realize_feasible hb ha)).mpr fun s hs => ?_
  have hl := lower hs ha q
  have hu := attain ha hb hc
  rw [mul_add (2*q+1) m] at hl
  omega

/-- Equality in the sharp bound forces every odd Betti number to vanish. -/
theorem tight (h : Maximum (2*k) a r) (ha : ∀ i ≤ 2*k, a i = m) :
    let q := m/(k+1)
    (2*q+1)*m = squares (2*k) a r + (k+1)*(q*(q+1)) ∧
      (∑ i ∈ range k, betti a r (2*i+1)) = 0 := by
  intro q
  have hl := lower h.1 ha q
  have hw := h.le_squares (realize_feasible (spread_sum m k) ha)
  have hu : (2*q+1)*m =
      squares (2*k) a (realize (spread m k) m) + (k+1)*(q*(q+1)) :=
    attain ha (spread_sum m k) (fun i _ => spread_close m k i)
  rw [mul_add (2*q+1) m,add_mul (2*q) 1 (∑ i ∈ range k, betti a r (2*i+1)),
    one_mul] at hl
  omega

/-- Odd-degree assertion in Theorem 4.2. -/
theorem even_zero (h : Maximum (2*k) a r) (ha : ∀ i ≤ 2*k, a i = m) :
    ∀ i < k, betti a r (2*i+1) = 0 := by
  intro i hi
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (tight h ha).2 i (mem_range.mpr hi)

theorem mass (h : Maximum (2*k) a r) (ha : ∀ i ≤ 2*k, a i = m) :
    (∑ i ∈ range (k+1), betti a r (2*i)) = m := by
  rw [parity_mass h.1 ha,(tight h ha).2,add_zero]

end TopComb.ChainOpt
