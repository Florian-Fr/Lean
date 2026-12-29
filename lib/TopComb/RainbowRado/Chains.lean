module

public import Mathlib.Algebra.Order.Ring.Pow
public import TopComb.RainbowRado.Packing

/-! # Partition into geometric progressions (arXiv:1404.1537, Lemma 2.1) -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset

/-- A length bound for a progression of ratio `r > 1` in an interval of size `B L`. -/
theorem progression_bound {r : ℚ} (hr : 1 < r) (B : ℕ) :
    ∃ L : ℕ, 0 < L ∧ (B : ℚ) * L < r ^ L := by
  have hp : 0 < r - 1 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (B : ℚ) / (r - 1) ^ 2)
  have hm' : 0 < m := by
    exact_mod_cast lt_of_le_of_lt (by positivity : (0 : ℚ) ≤ 2 * B / (r - 1) ^ 2) hm
  have h := one_add_mul_le_pow (a := r - 1) (by linarith) m
  rw [show 1 + (r - 1) = r by ring] at h
  refine ⟨m * 2, by omega, ?_⟩
  rw [pow_mul]
  push_cast
  have hl := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hm)
    (show (0 : ℚ) < m by exact_mod_cast hm')
  nlinarith [sq_le_sq₀ (by positivity : (0 : ℚ) ≤ m * (r - 1))
    (by positivity : (0 : ℚ) ≤ r ^ m) |>.mpr (show (m : ℚ) * (r - 1) ≤ r ^ m by linarith)]

/-- Label a progression by its first term above `N`. Equal labels at equal heights
determine equal starting points. -/
theorem progression_labels {r : ℚ} (hr : 1 < r) {L N : ℕ} (hL : (N : ℚ) < r ^ L) :
    ∃ f : ℕ → ℚ, (∀ z, #{x ∈ Icc 1 N | f x = z} ≤ L) ∧
      ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x : ℚ) = r * y → f x = f y := by
  have hr0 : 0 < r := by linarith
  have he (x : ℕ) : ∃ m : ℕ, (N : ℚ) < r ^ m * (max 1 x : ℕ) := by
    refine ⟨L, hL.trans_le (le_mul_of_one_le_right (by positivity) ?_)⟩
    exact_mod_cast le_max_left _ _
  let h := fun x => Nat.find (he x)
  have hs {x} (hx : x ∈ Icc 1 N) : (N : ℚ) < r ^ h x * x := by
    have hx' : (N : ℚ) < r ^ h x * (max 1 x : ℕ) := Nat.find_spec (he x)
    rw [max_eq_right (mem_Icc.mp hx).1] at hx'
    exact hx'
  have hm {x} (hx : x ∈ Icc 1 N) {m : ℕ} (h' : (N : ℚ) < r ^ m * x) : h x ≤ m :=
    Nat.find_min' (he x) (by simpa only [max_eq_right (mem_Icc.mp hx).1] using h')
  have hp {x} (hx : x ∈ Icc 1 N) : 0 < h x := by
    by_contra! hn
    have hn' := hs hx
    rw [Nat.eq_zero_of_le_zero hn, pow_zero, one_mul] at hn'
    exact hn'.not_ge (by exact_mod_cast (mem_Icc.mp hx).2)
  refine ⟨fun x => r ^ h x * x, fun z => ?_, fun x hx y hy e => ?_⟩
  · have hc : #(Icc 1 L) = L := by simp [Nat.card_Icc]
    apply le_trans _ hc.le
    refine card_le_card_of_injOn h ?_ ?_
    · intro x hx
      have hx' := (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨hp hx', hm hx' (hL.trans_le (le_mul_of_one_le_right
        (by positivity) (by exact_mod_cast (mem_Icc.mp hx').1)))⟩
    · intro x hx y hy heq
      have hz := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      dsimp at hz
      rw [heq] at hz
      exact_mod_cast mul_left_cancel₀ (by positivity : r ^ h y ≠ 0) hz
  · have hxy : h y ≤ h x + 1 := hm hy (by
      rw [pow_succ, mul_assoc, ← e]
      exact hs hx)
    have hyx : h x ≤ h y - 1 := hm hx (by
      rw [e, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (hp hy)]
      exact hs hy)
    dsimp
    rw [show h y = h x + 1 by have := hp hy; omega, pow_succ, mul_assoc, ← e]

end TopComb.RainbowRado
