module

public import TopComb.Cohomology.Grassmann.Stong

/-!
# Top power of the Grassmannian orientation class

For a proper, positive rank the orientation class reaches the top dimension
exactly for lines and hyperplanes, and for rank or corank two in ambient
dimension one more than a power of two. This is the orientation-class part of
Berstein, *On the Lusternik–Schnirelmann category of Grassmannians* (1976).
-/

@[expose] public section

namespace TopComb.Geometry

open ModTwoAlternant

private theorem interior_strict {k N : ℕ} (hk : 3 ≤ k) (hc : 3 ≤ N - k) :
    interiorHeight (min k (N - k)) N (Nat.log 2 (N - 1)) < k * (N - k) := by
  have hl := Nat.pow_log_le_self 2 (show N - 1 ≠ 0 by omega)
  have hprod : 3 * N ≤ k * (N - k) + 9 := by
    have h := Nat.mul_le_mul_left (k - 3) hc
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at h
    have h' : k * (N - k) ≥ 3 * (N - k) := Nat.mul_le_mul_right _ hk
    omega
  by_cases hn : N = 6
  · have hk3 : k = 3 := by omega
    subst N k
    decide
  unfold interiorHeight
  rw [pow_succ]
  split <;> omega

/-- The numerical height reaches the dimension exactly in the following two cases. -/
theorem dimension_le_stongHeight_iff {k N : ℕ} (hk : 0 < k) (hN : k < N) :
    k * (N - k) ≤ stongHeight k N ↔
      min k (N - k) = 1 ∨
        (min k (N - k) = 2 ∧ ∃ s : ℕ, N - 1 = 2 ^ s) := by
  rw [stongHeight, ite_eq_right hN.ne]
  split
  next h =>
    refine iff_of_true ?_ (Or.inl (by omega))
    rcases h with rfl | rfl <;> simp
  next h =>
    by_cases hm : min k (N - k) = 2
    · have hd : k * (N - k) = 2 * (N - 2) := by
        rcases (show k = 2 ∨ N - k = 2 by omega) with rfl | hc
        · rfl
        · rw [hc, mul_comm]
          congr 1
          omega
      have hl := Nat.pow_log_le_self 2 (show N - 1 ≠ 0 by omega)
      rw [hd, hm, interiorHeight, ite_eq_left (Or.inl rfl), pow_succ]
      constructor
      · intro hle
        exact Or.inr ⟨rfl, Nat.log 2 (N - 1), by omega⟩
      · rintro (h' | ⟨_, s, hs⟩)
        · omega
        rw [hs, Nat.log_pow (by decide : 1 < 2)]
        omega
    · exact iff_of_false (not_le_of_gt (interior_strict (by omega) (by omega)))
        (by rintro (h' | ⟨h', -⟩) <;> omega)

/-- Criterion for the top power of the mod-two orientation class of the
Grassmannian of real `k`-planes in dimension `N` to be nonzero. -/
theorem orientation_top_power_ne_zero_iff {k : ℕ+} {N : ℕ} (hk : k.val < N) :
    Height.mono (grassmannOrientationClass k N) (k.val * (N - k.val)) ≠ 0 ↔
      min k.val (N - k.val) = 1 ∨
        (min k.val (N - k.val) = 2 ∧ ∃ s : ℕ, N - 1 = 2 ^ s) :=
  (grassmann_orientation_mono_ne_zero_iff hk.le _).trans
    (dimension_le_stongHeight_iff k.property hk)

end TopComb.Geometry
