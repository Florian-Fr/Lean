module

public import TopComb.ForbiddenHypermatrices.Count
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-!
# Transferring the hypermatrix estimate to the Boolean lattice

Summing over all possible shortest sides gives a factor of
`(d+1) / choose(2d,d)` in dimension `d+1` before shifting the central
coefficient. The resulting estimate implies the stated constant.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

variable {n d : ℕ}

lemma next_row (n r : ℕ) : (n + 1).choose r ≤ 2 * n.choose (n / 2) := by
  rw [two_mul]
  cases r with
  | zero =>
    rw [Nat.choose_zero_right]
    exact (Nat.choose_pos (Nat.div_le_self _ _)).trans_le (Nat.le_add_right _ _)
  | succ r =>
    rw [Nat.choose_succ_succ]
    exact Nat.add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)

lemma shift (n d r : ℕ) : (n + 2 * d).choose r ≤ 4 ^ d * n.choose (n / 2) := by
  induction d generalizing r with
  | zero => simpa using Nat.choose_le_middle r n
  | succ d ih =>
    rw [show n + 2 * (d + 1) = n + 2 * d + 1 + 1 by omega]
    refine (next_row _ _).trans ?_
    have h := Nat.mul_le_mul_left 2 ((next_row (n + 2 * d) ((n + 2 * d + 1) / 2)).trans
      (Nat.mul_le_mul_left 2 (ih _)))
    exact h.trans_eq (by ring)

lemma factor (d : ℕ) : (d + 1) * 4 ^ d ≤ 2 ^ (d + 1) * d.centralBinom := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | pos
    · decide
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d + 1 by omega)
    calc
      _ = 4 * (d + 2) * ((d + 1) * 4 ^ d) := by ring
      _ ≤ 4 * (2 * d + 1) * (2 ^ (d + 1) * d.centralBinom) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) ih
      _ = 2 ^ (d + 1 + 1) * ((d + 1) * (d + 1).centralBinom) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ = _ := by ring

lemma factorial_bridge (n d : ℕ) :
    n.factorial * (n + 2 * d).choose n * (d.factorial ^ 2 * d.centralBinom) =
      (n + 2 * d).factorial := by
  have e : d.factorial ^ 2 * d.centralBinom = (2 * d).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2 * d by omega)
    rw [show 2 * d - d = d by omega] at h
    rw [← h]
    ring
  rw [e, mul_comm n.factorial]
  simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n (2 * d))

variable [PartialOrder P] {F : Finset (Finset (Fin n))}
  {R : Pattern ι P} {K : ℝ}

lemma count_upper [Nonempty ι] (dim : Fintype.card ι = d + 1)
    (r : Realizes R) (bound : CubeBound R K) (free : Free P F) (pos : 0 ≤ K) :
    (#(incidences ι F) : ℝ) ≤ n.factorial * K * ↑((d + 1) * (n + 2 * d).choose n) := by
  rw [incidences, card_sigma, Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_area dim n))
    (by positivity))
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun l m => ?_
  rw [card_sigma, Nat.cast_sum, mul_assoc]
  refine (sum_le_sum (fun σ _ => grid_bound r bound free m σ)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

omit [Fintype P] in
lemma Free.nonempty (h : Free P F) : Nonempty P := by
  by_contra! empty
  exact h ⟨OrderEmbedding.ofMapLEIff (fun p => isEmptyElim p) (fun p => isEmptyElim p)⟩

/-- The double count before shifting the central binomial coefficient. -/
theorem shifted_bound (dim : Fintype.card ι = d + 1)
    (r : Realizes R) (bound : CubeBound R K) (free : Free P F) :
    (#F : ℝ) * d.centralBinom ≤ K * ↑(d + 1 : ℕ) * (n + 2 * d).choose ((n + 2 * d) / 2) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty P := free.nonempty
  have pos : 0 ≤ K := bound.nonneg (M := ∅) (by
    rintro ⟨f, m, _⟩
    exact notMem_empty _ (m (Classical.arbitrary P)))
  let b := (n + 2 * d).choose ((n + 2 * d) / 2)
  have lower : (#F : ℝ) * (n + 2 * d).factorial ≤
      #(incidences ι F) * ((d.factorial : ℝ) ^ 2 * b) := by
    exact_mod_cast count_lower dim F
  have both := lower.trans (mul_le_mul_of_nonneg_right (count_upper dim r bound free pos)
    (by positivity))
  have fact : (n.factorial : ℝ) * (n + 2 * d).choose n *
      ((d.factorial : ℝ) ^ 2 * d.centralBinom) = (n + 2 * d).factorial := by
    exact_mod_cast factorial_bridge n d
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.factorial_pos (n + 2 * d)) :
    (0 : ℝ) < (n + 2 * d).factorial)
  calc
    _ = (#F : ℝ) * (n + 2 * d).factorial * d.centralBinom := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right both (Nat.cast_nonneg _)
    _ = _ := by
      conv_rhs => rw [← fact]
      rw [Nat.cast_mul]
      unfold b
      ring

/-- Lemma 2 with the factor `2^dim` for any positive-dimensional realizer. -/
theorem transfer [Nonempty ι] (r : Realizes R) (bound : CubeBound R K) (free : Free P F) :
    (#F : ℝ) ≤ 2 ^ Fintype.card ι * K * n.choose (n / 2) := by
  obtain ⟨d, dim⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have : Nonempty P := free.nonempty
  have pos : 0 ≤ K := bound.nonneg (M := ∅) (by
    rintro ⟨f, m, _⟩
    exact notMem_empty _ (m (Classical.arbitrary P)))
  rw [dim, Nat.succ_eq_add_one]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.centralBinom_pos d) :
    (0 : ℝ) < d.centralBinom)
  have est : (↑(d + 1 : ℕ) : ℝ) * ↑((n + 2 * d).choose ((n + 2 * d) / 2)) ≤
      2 ^ (d + 1) * (d.centralBinom : ℝ) * n.choose (n / 2) := by
    exact_mod_cast (Nat.mul_le_mul_left (d + 1) (shift n d ((n + 2 * d) / 2))).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (factor d))
  refine (shifted_bound dim r bound free).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left est pos).trans_eq (by ring)

end TopComb.ForbiddenHypermatrices
