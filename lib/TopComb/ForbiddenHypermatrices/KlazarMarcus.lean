module

public import TopComb.ForbiddenHypermatrices.Recurrence

@[expose] public section

/-!
# The multidimensional permutation theorem

First use the block recurrence at powers of the chosen side length.
Rounding an arbitrary positive side up to the next power only changes
the constant.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

variable {S : Finset ι} {M : Finset (ι → ℕ)} {R : Pattern ι P} {s d C t L : ℕ}

/-- Bound at exact powers of the block side. -/
lemma at_powers (dim : #S = d + 2) (len : L = 2 * (d + 2) * C + 2)
    (width : t = C * L ^ (d + 1) + 1) (size : s = L * t)
    (lower : ∀ T : Finset ι, #T = d + 1 → ∀ N, N ⊆ cube T s →
      ¬Contains R T N → #N ≤ C * s ^ d)
    (r) (sub : M ⊆ cube S (s ^ r)) (avoid : ¬Contains R S M) :
    #M ≤ (expense d s (Fintype.card P) + 1) * (s ^ r) ^ (d + 1) := by
  induction r generalizing M with
  | zero =>
    exact (card_le_card sub).trans (by simp [card_cube])
  | succ r ih =>
    have hs : 0 < s := by rw [size, width, len]; positivity
    rw [pow_succ s r] at sub ⊢
    have hrec := recurrence dim len width size sub avoid lower
    have small := ih (coarse_cube hs sub) (avoid_coarse avoid s)
    let B := expense d s (Fintype.card P)
    let m := s ^ r
    have rest : B * m ^ (d + 1) ≤ (B + 1) * m ^ (d + 1) * s ^ (d + 1) :=
      (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ (pow_pos hs _))
    have bound := hrec.trans (Nat.add_le_add (Nat.mul_le_mul_right _ small) rest)
    rw [mul_pow, ← mul_assoc]
    exact Nat.le_of_mul_le_mul_left (show 2 * #M ≤ 2 * _ by
      simpa only [two_mul] using bound) (by decide : 0 < 2)

/-- A uniform constant on all choices of the active axes in a fixed dimension. -/
lemma axes_bound (R : Pattern ι P) (d : ℕ) :
    ∃ C : ℕ, ∀ S : Finset ι, #S = d + 1 → ∀ n M,
      M ⊆ cube S n → ¬Contains R S M → #M ≤ C * n ^ d := by
  induction d with
  | zero =>
    refine ⟨Fintype.card P, fun S h n M sub avoid => ?_⟩
    obtain ⟨i, rfl⟩ := card_eq_one.mp h
    simpa using one_axis sub avoid
  | succ d ih =>
    obtain ⟨C, lower⟩ := ih
    let L := 2 * (d + 2) * C + 2
    let t := C * L ^ (d + 1) + 1
    let s := L * t
    have hs : 1 < s := lt_of_lt_of_le (by unfold L; omega : 1 < L)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    let B := expense d s (Fintype.card P) + 1
    refine ⟨B * s ^ (d + 1), fun S dim n M sub avoid => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (card_le_card sub).trans (by simp [card_cube, dim])
    let r := Nat.log s n
    have sub' : M ⊆ cube S (s ^ (r + 1)) :=
      fun _ m => cube_mono (sub m) (Nat.lt_pow_succ_log_self hs n).le
    have h : #M ≤ B * (s ^ (r + 1)) ^ (d + 1) :=
      at_powers (C := C) (L := L) (t := t) dim rfl rfl rfl
        (fun T u => lower T u s) _ sub' avoid
    rw [pow_succ' s r, mul_pow, ← mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self s hn.ne') _))

/-- Theorem 3 of Methuku and Pálvölgyi, the Klazar–Marcus theorem. -/
theorem klazar_marcus [Nonempty ι] (R : Pattern ι P) :
    ∃ C : ℕ, ∀ n M, M ⊆ cube univ n → ¬Contains R univ M →
      #M ≤ C * n ^ (Fintype.card ι - 1) := by
  obtain ⟨C, h⟩ := axes_bound R (Fintype.card ι - 1)
  have pos : 0 < Fintype.card ι := Fintype.card_pos
  exact ⟨C, h univ (by rw [card_univ]; omega)⟩

end TopComb.ForbiddenHypermatrices
