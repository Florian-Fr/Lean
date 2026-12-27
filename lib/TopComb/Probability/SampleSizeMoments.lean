module

public import TopComb.Probability.BernoulliSamples
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Moments of the size of a random sample

For a random subset `S` of a set `V` with `n` elements that contains each element independently
with probability `p`:

* `TopComb.FiniteSample.bernoulliMean_card_choose`: `E C(|S|, d) = p ^ d C(n, d)`.
* `TopComb.FiniteSample.bernoulliMean_card`: `E |S| = p n`.
* `TopComb.FiniteSample.bernoulliMean_card_sq`: `E |S|² = p² n (n - 1) + p n`.
* `TopComb.FiniteSample.bernoulliMean_card_add_pow_le`: `E (|S| + a) ^ d ≤ (p n + d + a) ^ d` for
  `a ≥ 0`.
* `TopComb.FiniteSample.bernoulliMean_card_pow_le`: `E |S| ^ d ≤ (p n + d) ^ d`, and
  `TopComb.FiniteSample.bernoulliMean_card_pow_le_two_pow_mul`: `E |S| ^ d ≤ 2 ^ d (p n) ^ d` for
  `p n ≥ d`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Exercises 6.5.2 and 6.5.3.
-/

open Finset

namespace TopComb.FiniteSample

variable {α : Type*} {p : ℝ}

/-- **Binomial moments**: `E C(|S|, d) = p ^ d C(n, d)`. -/
theorem bernoulliMean_card_choose (p : ℝ) (V : Finset α) (d : ℕ) :
    bernoulliMean p V (fun S => ((#S).choose d : ℝ)) = p ^ d * (#V).choose d := by
  classical
  have h : ∀ S ⊆ V, ((#S).choose d : ℝ) = (#{T ∈ V.powersetCard d | T ⊆ S} : ℝ) := fun S hS => by
    rw [← card_powersetCard]
    congr 2
    ext T
    simp only [mem_powersetCard, mem_filter]
    exact ⟨fun h => ⟨⟨h.1.trans hS, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [bernoulliMean_congr h, bernoulliMean_card_filter p V (V.powersetCard d) fun S T => T ⊆ S,
    sum_congr rfl fun T hT => (bernoulliProb_subset (mem_powersetCard.1 hT).1 p).trans
      (by rw [(mem_powersetCard.1 hT).2]), sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

/-- `E |S| = p n`. -/
theorem bernoulliMean_card (p : ℝ) (V : Finset α) :
    bernoulliMean p V (fun S => (#S : ℝ)) = p * #V := by
  simpa using bernoulliMean_card_choose p V 1

/-- **The second moment**: `E |S|² = p² n (n - 1) + p n`. -/
theorem bernoulliMean_card_sq (p : ℝ) (V : Finset α) :
    bernoulliMean p V (fun S => (#S : ℝ) ^ 2) = p ^ 2 * (#V * (#V - 1)) + p * #V := by
  have h : ∀ S ⊆ V, (#S : ℝ) ^ 2 = 2 * ((#S).choose 2 : ℝ) + #S := fun S _ => by
    rw [Nat.cast_choose_two]; ring
  rw [bernoulliMean_congr h, bernoulliMean_add, bernoulliMean_const_mul,
    bernoulliMean_card_choose, bernoulliMean_card, Nat.cast_choose_two]
  ring

/-- **Moments of the size, shifted form**: `E (|S| + a) ^ d ≤ (p n + d + a) ^ d` for `a ≥ 0`. -/
theorem bernoulliMean_card_add_pow_le (hp : 0 ≤ p) (V : Finset α) (d : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    bernoulliMean p V (fun S => (#S + a) ^ d) ≤ (p * #V + d + a) ^ d := by
  classical
  induction d generalizing V a with
  | zero => simp
  | succ d ih =>
    have h1 : ∀ S ⊆ V, (#S + a) ^ (d + 1) = #S * (#S + a) ^ d + a * (#S + a) ^ d :=
      fun S _ => by ring
    rw [bernoulliMean_congr h1, bernoulliMean_add, bernoulliMean_const_mul,
      bernoulliMean_card_mul p V fun S => (#S + a) ^ d]
    have h2 : ∀ x ∈ V, bernoulliMean p (V.erase x) (fun S => (#(insert x S) + a) ^ d) ≤
        (p * #V + (d + 1) + a) ^ d := fun x hx => by
      have h3 : ∀ S ⊆ V.erase x, (#(insert x S) + a) ^ d = (#S + (a + 1)) ^ d := fun S hS => by
        rw [card_insert_of_notMem fun h => notMem_erase x V (hS h)]
        push_cast
        ring
      rw [bernoulliMean_congr h3]
      refine (ih (V.erase x) (by linarith)).trans (pow_le_pow_left₀ (by positivity) ?_ d)
      have h4 : (#(V.erase x) : ℝ) ≤ #V := by exact_mod_cast card_erase_le
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left (sum_le_sum h2) hp
    rw [sum_const, nsmul_eq_mul] at h5
    have h6 : (p * #V + d + a) ^ d ≤ (p * #V + (d + 1) + a) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    have h7 := mul_le_mul_of_nonneg_left ((ih V ha).trans h6) ha
    have h8 : (0 : ℝ) ≤ (d + 1) * (p * #V + (d + 1) + a) ^ d := by positivity
    push_cast
    rw [pow_succ]
    nlinarith

/-- **Moments of the size of the sample**: `E |S| ^ d ≤ (p n + d) ^ d`. -/
theorem bernoulliMean_card_pow_le (hp : 0 ≤ p) (V : Finset α) (d : ℕ) :
    bernoulliMean p V (fun S => (#S : ℝ) ^ d) ≤ (p * #V + d) ^ d := by
  simpa using bernoulliMean_card_add_pow_le hp V d le_rfl

/-- For `p n ≥ d`: `E |S| ^ d ≤ 2 ^ d (p n) ^ d`. -/
theorem bernoulliMean_card_pow_le_two_pow_mul (hp : 0 ≤ p) (V : Finset α) {d : ℕ}
    (hd : d ≤ p * #V) :
    bernoulliMean p V (fun S => (#S : ℝ) ^ d) ≤ 2 ^ d * (p * #V) ^ d := by
  rw [← mul_pow]
  exact (bernoulliMean_card_pow_le hp V d).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) d)

end TopComb.FiniteSample
