module

public import TopComb.NSWSpheres.Encoding
public import TopComb.NSWSpheres.Switches

/-!
# Lower bound for the number of labeled shellable spheres

In odd dimension `2d - 1` use independent diagonal choices on a Cartesian
subgrid. In even dimension `2d` suspend the resulting sphere. Stellar
subdivision gives every sufficiently large number of vertices.
-/

@[expose] public section

open Finset Filter

namespace TopComb.NSWSpheres

variable {d m N : ℕ}

/-- Linear budget for the labels, with room for suspension. -/
def budget (d : ℕ) := 2 * d * (d+2) + 3*d + 4

theorem budget_pos (d : ℕ) : 0 < budget d := by unfold budget; omega

theorem fits (d : ℕ) (hm : 0 < m) :
    (support d (m * (d+2))).card + 2 ≤ budget d * m := by
  rw [support_card, budget]
  have := Nat.mul_le_mul_left (3*d+4) (show 1 ≤ m from hm)
  linarith

/-- The lower-bound construction of §2.2 of arXiv:2305.03186, with a subgrid
of switches and optional suspension and facet subdivisions. -/
theorem subgrid_bound (hd : 2 ≤ d) (hm : 0 < m) (hN : budget d * m ≤ N) (b : Bool) :
    2 ^ (m^d) ≤ ShellableCount.count (if b then 2*d else 2*d-1) N := by
  let p : Fin d := ⟨0, by omega⟩
  let n := m * (d+2)
  have hn : 0 < (n : ℤ) := by unfold n; positivity
  have hb : (support d n).card + 2 ≤ N := (fits d hm).trans hN
  have h := count_tests (fun t => sphere (n : ℤ) (pattern (m := m) p t))
    (fun u => cube (switch p u)) (support d n) (ap (-1)) (D := 2*d-1) (by omega) hb
    (fun _ => shellable_sphere hn hd _) (fun _ => apex_present hn hd _)
    (fun _ _ ha => support_contains ha) (fun _ => not_ap_cube)
    (fun _ u => paths_present hd (show Tile.Inside (n : ℤ) (switch p u) from by
      obtain ⟨k, hi, _⟩ := switch_upper p u
      exact ⟨k, hi⟩) _)
    (read_pattern hd hm p) b
  simpa [Fintype.card_fun, show 2*d-1+1 = 2*d by omega] using h

/-- Labeled lower bound of Corollary 1.2 of arXiv:2305.03186 for every
sufficiently large number of vertices in each dimension `D ≥ 3`. -/
theorem count_lower (D : ℕ) (hd : 3 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      2 ^ (N ^ ((D+1)/2) / C) ≤ ShellableCount.count D N := by
  let d := (D+1)/2
  have hp : 2 ≤ d := by unfold d; omega
  have hpos := budget_pos d
  refine ⟨(2 * budget d) ^ d, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (budget d)] with N hN
  let m := N / budget d
  have hm : 0 < m := Nat.div_pos hN hpos
  have hfit : budget d * m ≤ N := Nat.mul_div_le N (budget d)
  have hdouble : N ≤ (2 * budget d) * m := by
    have h₁ := Nat.mod_lt N hpos
    have h₂ : N % budget d + budget d * m = N := Nat.mod_add_div _ _
    have h₃ := Nat.mul_le_mul_left (budget d) (show 1 ≤ m from hm)
    linarith
  have hpow : N ^ d / (2 * budget d) ^ d ≤ m ^ d :=
    Nat.div_le_of_le_mul (by rw [← mul_pow]; exact Nat.pow_le_pow_left hdouble d)
  apply (Nat.pow_le_pow_right (show 0 < 2 by decide) hpow).trans
  by_cases h : D = 2*d
  · simpa only [↓reduceIte, h.symm] using subgrid_bound hp hm hfit true
  have h' : 2*d-1 = D := by unfold d at *; omega
  have hu := subgrid_bound hp hm hfit false
  simpa only [Bool.false_eq_true, ↓reduceIte, h'] using hu

end TopComb.NSWSpheres
