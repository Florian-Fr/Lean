module

public import TopComb.RainbowRado.FibRegular
public import Mathlib.Tactic.IntervalCases

/-! # Lower bound for the rainbow number of the Fibonacci system -/

@[expose] public section

namespace TopComb.RainbowRado
open Nat

/-- The ratio `F(d-1)/F(d-2)` for `d ≥ 5` is at most `5/3`. -/
theorem fib_ratio {d : ℕ} (hd : 5 ≤ d) : 3 * fib (d - 1) ≤ 5 * fib (d - 2) := by
  let n := d - 5
  rw [show d - 1 = n + 4 by omega, show d - 2 = n + 3 by omega,
    fib_add_two (n := n + 2), fib_add_two (n := n + 1), fib_add_two (n := n)]
  have : fib n ≤ fib (n + 1) := fib_le_fib_succ
  omega

/-- In an interval of length `2k` below the proposed threshold, the seeds lie
in a fixed finite triangle independent of `d`. -/
theorem small_seeds {d k x y : ℕ} (hd : 3 < d) (hk : k < fib (d + 1)) (hx : 0 < x)
    (he : fib (d - 2) * x + fib (d - 1) * y ≤ k * 2) : 3 * x + 5 * y ≤ 25 := by
  by_cases hd' : d = 4
  · subst d
    norm_num [fib_add_two] at he hk
    omega
  let a := fib (d - 2)
  let b := fib (d - 1)
  have hab : a ≤ b := fib_mono (by omega)
  have hr : 3 * b ≤ 5 * a := fib_ratio (by omega)
  have hf : fib (d + 1) = a + 2 * b := by
    rw [fib_add_one (by omega), show fib d = a + b from
      (show d = (d - 2) + 2 by omega) ▸ (by rw [fib_add_two]; unfold a b; congr 2; omega)]
    unfold b
    omega
  rw [hf] at hk
  change a * x + b * y ≤ k * 2 at he
  have hy : y ≤ 4 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left a hx, Nat.mul_le_mul_left b (show 5 ≤ y by omega)]
  by_contra! hn
  nlinarith [Nat.mul_le_mul_left a (show 26 ≤ 3 * x + 5 * y from hn)]

theorem early_collision {k x y : ℕ} {c : ℕ → Fin k}
    (h₁ : c 1 = c 4) (h₂ : c 2 = c 3) (h₃ : c 5 = c 7) (h₄ : c 6 = c 8)
    (hx : 0 < x) (hy : 0 < y) (h : 3 * x + 5 * y ≤ 25) :
    c x = c y ∨ c x = c (x + y) ∨ c x = c (x + y + y) ∨
    c y = c (x + y) ∨ c (x + y) = c (x + y + y) := by
  have hx' : x ≤ 6 := by omega
  have hy' : y ≤ 4 := by omega
  interval_cases x <;> interval_cases y
  all_goals first | omega | norm_num [h₁, h₂, h₃, h₄]

/-- Lower bound in Theorem 3.1 of arXiv:1404.1537. The obstruction has
two elements per color and uses collisions among the first four entries. -/
theorem fib_lower {d k : ℕ} (hd : 3 < d) (h : PartitionRegular (fibMatrix d) k) :
    fib (d + 1) ≤ k := by
  by_contra! hk
  have hdk : d ≤ k := by simpa using colors_needed h
  obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := paired_coloring (show 4 ≤ k by omega)
  obtain ⟨z, hz, hN, hin⟩ := h.2 2 (by decide) c hc
  obtain ⟨⟨x,y⟩, hx, hy, rfl⟩ := fib_solution (by omega) hz
  have he := hN ⟨d - 2 + 1, by omega⟩
  change fib (d - 2) * x + fib (d - 2 + 1) * y ≤ k * 2 at he
  rw [show d - 2 + 1 = d - 1 by omega] at he
  have hn (i j : ℕ) (hi : i < d) (hj : j < d) (hij : i ≠ j) :
      c (term (x,y) i) ≠ c (term (x,y) j) :=
    fun e => hij (congrArg Fin.val (hin (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e))
  have h₅ := hn 0 1 (by omega) (by omega) (by decide)
  have h₆ := hn 0 2 (by omega) (by omega) (by decide)
  have h₇ := hn 0 3 (by omega) (by omega) (by decide)
  have h₈ := hn 1 2 (by omega) (by omega) (by decide)
  have h₉ := hn 2 3 (by omega) (by omega) (by decide)
  have eq₃ : term (x,y) 3 = x + y + y := by
    rw [step, step, term_one]
    change y + (x + y) = _
    omega
  have eq₂ : term (x,y) 2 = x + y := by rw [step, term_one]; rfl
  simp only [eq₃, eq₂, term_one, show term (x,y) 0 = x from rfl] at h₅ h₆ h₇ h₈ h₉
  have hc' := early_collision h₁ h₂ h₃ h₄ hx hy (small_seeds hd hk hx he)
  exact hc'.elim h₅ fun h => h.elim h₆ fun h => h.elim h₇ fun h => h.elim h₈ h₉

end TopComb.RainbowRado
