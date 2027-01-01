module

public import TopComb.KneserRamsey.Neighborhood

/-!
# Fixed rational densities

Scaling the numerator and denominator of a rational density by the same integer
turns the neighborhood bound into a forcing result on arbitrarily large ground sets.
-/

@[expose] public section

namespace TopComb.KneserRamsey

variable {s t : ℕ} {α : ℚ}

/-- Under the strict inequality on `α`, its denominator exceeds `M + 1` times
its numerator by at least one. Each copy can absorb a unit of the additive term. -/
theorem exists_scale {M : ℕ} (ha : 0 < α) (hb : α < 1 / ((M : ℚ) + 1)) (m N : ℕ) :
    ∃ n ≥ N, ∃ r : ℕ, 1 ≤ r ∧ α * n = r ∧ (M + 1) * r + m ≤ n := by
  let a := α.num.toNat
  have hnum : 0 < α.num := Rat.num_pos.mpr ha
  have hpos : 0 < a := by unfold a; omega
  have he : α * α.den = a := by
    rw [Rat.mul_den_eq_num, ← Int.toNat_of_nonneg hnum.le, Int.cast_natCast]
  have hlt : (M + 1) * a < α.den := by
    have h := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hb)
      (Nat.cast_pos (α := ℚ) |>.mpr α.den_pos)
    rw [mul_comm α, mul_assoc, he, one_mul] at h
    exact_mod_cast h
  let u := m + N + 1
  have hn := Nat.le_mul_of_pos_left u α.den_pos
  have hr := Nat.le_mul_of_pos_left u hpos
  refine ⟨α.den * u, by omega, a * u, by omega, ?_, ?_⟩
  · rw [Nat.cast_mul, ← mul_assoc, he, Nat.cast_mul]
  · have h := Nat.mul_le_mul_right u hlt
    rw [Nat.succ_mul, Nat.mul_assoc] at h
    omega

/-- Theorem 16 of arXiv:2510.25734. For fixed rational `α` the ground set can
be taken arbitrarily large, with `α n` integral. -/
theorem exists_forces_of_density (hs : 3 ≤ s) (ht : 3 ≤ t)
    (hm : ramsey s (t - 1) ≤ ramsey (s - 1) t)
    (ha : 0 < α) (hb : α < 1 / ((ramsey (s - 1) t : ℚ) + 1)) (N : ℕ) :
    ∃ n ≥ N, ∃ r : ℕ, 1 ≤ r ∧ α * n = r ∧ Forces n r (targets s t) := by
  obtain ⟨n, hn, r, hr, he, hle⟩ := exists_scale ha hb (ramsey s (t - 1)) N
  have := kneserRamsey_le_neighbors hr hs ht hm
  exact ⟨n, hn, r, hr, he, (forces_kneserRamsey r s t).mono (by omega)⟩

/-- Theorem 6 of arXiv:2510.25734. Every rational density below one quarter and
above zero admits arbitrarily large Kneser graphs forcing a monochromatic triangle. -/
theorem exists_triangle_of_density (ha : 0 < α) (hb : α < 1 / 4) (N : ℕ) :
    ∃ n ≥ N, ∃ r : ℕ, 1 ≤ r ∧ α * n = r ∧ Forces n r (targets 3 3) := by
  apply exists_forces_of_density le_rfl le_rfl _ ha _ N
  · exact (ramsey_comm 3 2).le
  · change α < 1 / ((ramsey 2 3 : ℚ) + 1)
    rw [ramsey_two (by decide)]
    norm_num at hb ⊢
    exact hb

end TopComb.KneserRamsey
