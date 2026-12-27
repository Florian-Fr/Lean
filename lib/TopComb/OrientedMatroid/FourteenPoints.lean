module

public import TopComb.OrientedMatroid.DeterminantSigns
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Fourteen vectors with one parameter and a constant oriented matroid

The configuration `fourteenVectors s` consists of fourteen vectors in `ℝ ^ 3`, which represent
points of the projective plane. The first four are a projective basis, the fifth is a point with the
parameter `s` on the line through the third and the fourth, and each of the others is an
intersection of two lines through earlier points. The determinant of the last three vectors is
`32 * s ^ 2`, and every other determinant is identically zero or has no zero near `s = 0`. So the
signs of the determinants for small `s > 0` and for small `s < 0` are the same.

The determinants are polynomials in `s` with integer coefficients. They are computed by the kernel
as lists of coefficients. A polynomial with a constant coefficient that dominates the others has no
zero for small `s`.

## Main definitions

* `fourteenVectors s`: the configuration.
* `fourteenSwap`: the permutation of the labels that belongs to the reflection of the plane which
  exchanges the first two coordinates.

## Main results

* `sign_det₃_fourteenVectors`: the signs of all determinants for `0 < |s| < 3 - 2 * √2`.
* `ofVectors_fourteenVectors_eq`: **the oriented matroid does not depend on `s`** in this range.
* `fourteenVectors_neg`: the change of the sign of `s` is a reflection with a permutation of the
  labels.

## References

* J. Richter-Gebert, *Two interesting oriented matroids*, Documenta Mathematica 1 (1996), 137–148.
* G. M. Ziegler, *Lectures on Polytopes*, Example 6.24.
-/

@[expose] public section

open Module Set

namespace TopComb.OrientedMatroid

/-! ### Polynomials as lists of integers -/

namespace IntPoly

/-- The value of the polynomial with the given coefficients, the constant coefficient first. -/
def eval (s : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: l => a + s * eval s l

/-- The sum of two polynomials. -/
def add : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: add l m

/-- The multiple of a polynomial by an integer. -/
def smul (c : ℤ) (l : List ℤ) : List ℤ := l.map (c * ·)

/-- The product of two polynomials. -/
def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => add (smul a m) (0 :: mul l m)

/-- The difference of two polynomials. -/
def sub (l m : List ℤ) : List ℤ := add l (smul (-1) m)

variable (s : ℝ)

theorem eval_add : ∀ l m, eval s (add l m) = eval s l + eval s m
  | [], m => by simp [add, eval]
  | a :: l, [] => by simp [add, eval]
  | a :: l, b :: m => by
    rw [add, eval, eval, eval, eval_add l m]
    push_cast
    ring

theorem eval_smul (c : ℤ) : ∀ l, eval s (smul c l) = c * eval s l
  | [] => by simp [smul, eval]
  | a :: l => by
    have := eval_smul c l
    rw [smul] at this ⊢
    rw [List.map_cons, eval, eval, this]
    push_cast
    ring

theorem eval_mul : ∀ l m, eval s (mul l m) = eval s l * eval s m
  | [], m => by simp [mul, eval]
  | a :: l, m => by
    rw [mul, eval_add, eval_smul, eval, eval, eval_mul l m]
    push_cast
    ring

theorem eval_sub (l m : List ℤ) : eval s (sub l m) = eval s l - eval s m := by
  rw [sub, eval_add, eval_smul]
  push_cast
  ring

/-- An upper bound for the absolute value on `|s| ≤ 43 / 250`, as a fraction: the pair `(a, b)`
stands for `a / b`. -/
def bound : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | a :: l => (|a| * (250 * (bound l).2) + 43 * (bound l).1, 250 * (bound l).2)

theorem bound_snd_pos : ∀ l, 0 < (bound l).2
  | [] => one_pos
  | _ :: l => mul_pos (by norm_num) (bound_snd_pos l)

variable {s}

theorem abs_eval_le (hs : |s| ≤ 43 / 250) :
    ∀ l, |eval s l| ≤ ((bound l).1 : ℝ) / (bound l).2
  | [] => by simp [eval, bound]
  | a :: l => by
    have h1 := abs_eval_le hs l
    have h2 : (0 : ℝ) < (bound l).2 := Int.cast_pos.2 (bound_snd_pos l)
    have h3 : ((bound (a :: l)).1 : ℝ) / (bound (a :: l)).2 =
        |(a : ℝ)| + 43 / 250 * ((bound l).1 / (bound l).2) := by
      rw [bound]
      push_cast
      field_simp
    rw [h3, eval]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    exact mul_le_mul hs h1 (abs_nonneg _) (by norm_num)

/-- The constant coefficient dominates the others. -/
def dominant : List ℤ → Bool
  | [] => false
  | a :: l => decide (43 * (bound l).1 < |a| * (250 * (bound l).2))

theorem sign_eval_of_dominant (hs : |s| ≤ 43 / 250) {a : ℤ} {l : List ℤ}
    (h : dominant (a :: l) = true) : SignType.sign (eval s (a :: l)) = SignType.sign a := by
  have h1 := abs_eval_le hs l
  have h2 : (0 : ℝ) < (bound l).2 := Int.cast_pos.2 (bound_snd_pos l)
  have h3 : (43 : ℝ) * (bound l).1 < |(a : ℝ)| * (250 * (bound l).2) := by
    exact_mod_cast of_decide_eq_true h
  have h4 : |s * eval s l| < |(a : ℝ)| := by
    rw [abs_mul]
    refine (mul_le_mul hs h1 (abs_nonneg _) (by norm_num)).trans_lt ?_
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
    exact h3
  rw [eval]
  have h5 := abs_lt.1 h4
  rcases lt_trichotomy a 0 with h0 | rfl | h0
  · have h6 : (a : ℝ) < 0 := Int.cast_lt_zero.2 h0
    rw [abs_of_neg h6] at h5
    rw [sign_neg h0, sign_neg (by linarith)]
  · rw [Int.cast_zero, abs_zero] at h4
    exact absurd h4 (abs_nonneg _).not_gt
  · have h6 : (0 : ℝ) < a := Int.cast_pos.2 h0
    rw [abs_of_pos h6] at h5
    rw [sign_pos h0, sign_pos (by linarith)]

/-- The sign of a polynomial of the lists below, for small `s ≠ 0`: the sign of the constant
coefficient, or of the quadratic coefficient if the constant coefficient is zero. -/
def lowSign : List ℤ → SignType
  | a :: l => if a = 0 then SignType.sign (l.getD 1 0) else SignType.sign a
  | [] => 0

/-- The polynomials with a sign that is constant for small `s ≠ 0`: zero, a multiple of `s ^ 2`, a
multiple of `1 + 6 * s + s ^ 2` or of `1 - 6 * s + s ^ 2`, or a dominant constant coefficient. -/
def hasLowSign (l : List ℤ) : Bool :=
  dominant l || (l.getD 0 0 == 0 && l.getD 1 0 == 0 && (l.drop 3).all (· == 0)) ||
    (l.getD 0 0 == l.getD 2 0 && (l.getD 1 0 == 6 * l.getD 0 0 || l.getD 1 0 == -6 * l.getD 0 0) &&
      (l.drop 3).all (· == 0))

theorem eval_eq_zero : ∀ {l : List ℤ}, l.all (· == 0) = true → eval s l = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [eval, h.1, eval_eq_zero h.2]
    simp

theorem eval_eq_of_drop : ∀ {l : List ℤ}, (l.drop 3).all (· == 0) = true →
    eval s l = l.getD 0 0 + l.getD 1 0 * s + l.getD 2 0 * s ^ 2
  | [], _ => by simp [eval]
  | [a], _ => by simp [eval]
  | [a, b], _ => by
    simp only [eval, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    push_cast
    ring
  | a :: b :: c :: l, h => by
    have h1 := eval_eq_zero (s := s) h
    simp only [eval, List.getD_cons_zero, List.getD_cons_succ]
    rw [show eval s l = 0 from h1]
    ring

theorem sign_eval (h0 : s ≠ 0) (hs : |s| ≤ 43 / 250) (h1 : 0 < s ^ 2 + 6 * s + 1)
    (h2 : 0 < s ^ 2 - 6 * s + 1) {l : List ℤ} (h : hasLowSign l = true) :
    SignType.sign (eval s l) = lowSign l := by
  have hcast : ∀ a : ℤ, SignType.sign (a : ℝ) = SignType.sign a := fun a => by
    rcases lt_trichotomy a 0 with h0 | rfl | h0
    · rw [sign_neg h0, sign_neg (Int.cast_lt_zero.2 h0)]
    · simp
    · rw [sign_pos h0, sign_pos (Int.cast_pos.2 h0)]
  cases l with
  | nil => simp [eval, lowSign]
  | cons a l =>
    rw [hasLowSign, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · have ha : a ≠ 0 := by
        rintro rfl
        have := of_decide_eq_true h
        rw [abs_zero, zero_mul] at this
        have h3 := (abs_nonneg _).trans (abs_eval_le hs l)
        rw [le_div_iff₀ (Int.cast_pos.2 (bound_snd_pos l)), zero_mul] at h3
        have h4 : 0 ≤ (bound l).1 := by exact_mod_cast h3
        omega
      rw [sign_eval_of_dominant hs h, lowSign, ite_eq_right ha]
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [eval_eq_of_drop h.2, h.1.1, h.1.2]
      rw [List.getD_cons_zero] at h
      rw [lowSign, ite_eq_left h.1.1, List.getD_cons_succ, Int.cast_zero, zero_mul, add_zero,
        zero_add, sign_mul, sign_pos (pow_two_pos_of_ne_zero h0), mul_one, hcast]
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rw [eval_eq_of_drop h.2, ← h.1.1]
      have h4 : SignType.sign (((a :: l).getD 0 0 : ℤ) + ((a :: l).getD 1 0 : ℤ) * s +
          ((a :: l).getD 0 0 : ℤ) * s ^ 2 : ℝ) = SignType.sign a := by
        rw [List.getD_cons_zero]
        rcases h.1.2 with h3 | h3
        · rw [h3, List.getD_cons_zero]
          push_cast
          rw [show (a : ℝ) + 6 * a * s + a * s ^ 2 = a * (s ^ 2 + 6 * s + 1) by ring, sign_mul,
            sign_pos h1, mul_one, hcast]
        · rw [h3, List.getD_cons_zero]
          push_cast
          rw [show (a : ℝ) + -6 * a * s + a * s ^ 2 = a * (s ^ 2 - 6 * s + 1) by ring, sign_mul,
            sign_pos h2, mul_one, hcast]
      rw [h4, lowSign]
      split_ifs with ha
      · have h5 : l.getD 1 0 = (a :: l).getD 2 0 := (List.getD_cons_succ).symm
        rw [h5, ← h.1.1, List.getD_cons_zero, ha]
      · rfl

end IntPoly

open IntPoly

/-! ### The configuration -/

/-- The coordinates of the fourteen vectors as polynomials in `s`. -/
def fourteenPolys : Fin 14 → Fin 3 → List ℤ :=
  ![![[1], [], []], ![[], [1], []], ![[1], [-1], [1]], ![[-1], [1], [1]],
    ![[0, 1], [0, -1], [1]], ![[0, 1], [1], [1]], ![[1], [0, -1], [1]],
    ![[1, 2, -1], [0, -2], [2]], ![[0, 2], [1, -2, -1], [2]],
    ![[1, 2, -1], [-1, -2, 1], [2]], ![[-1, 2, 1], [1, -2, -1], [2]],
    ![[-1, 2, 1], [-3, -6, -1], [2]], ![[-3, 6, -1], [-1, -2, 1], [2]], ![[-1], [-1], [1]]]

/-- **Fourteen vectors with a parameter**: homogeneous coordinates of the points. The vectors `0`
and `1` are the directions of the coordinate axes, `2 = (1, -1)`, `3 = (-1, 1)` and `4 = (s, -s)`.
-/
def fourteenVectors (s : ℝ) : Fin 14 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![1, -1, 1], ![-1, 1, 1], ![s, -s, 1], ![s, 1, 1], ![1, -s, 1],
    ![-s ^ 2 + 2 * s + 1, -2 * s, 2], ![2 * s, -s ^ 2 - 2 * s + 1, 2],
    ![-s ^ 2 + 2 * s + 1, s ^ 2 - 2 * s - 1, 2], ![s ^ 2 + 2 * s - 1, -s ^ 2 - 2 * s + 1, 2],
    ![s ^ 2 + 2 * s - 1, -s ^ 2 - 6 * s - 3, 2], ![-s ^ 2 + 6 * s - 3, s ^ 2 - 2 * s - 1, 2],
    ![-1, -1, 1]]

theorem eval_fourteenPolys (s : ℝ) (i : Fin 14) (j : Fin 3) :
    eval s (fourteenPolys i j) = fourteenVectors s i j := by
  fin_cases i <;> fin_cases j <;>
    simp [fourteenPolys, fourteenVectors, eval] <;> ring

/-- The determinants of the configuration as polynomials. -/
def fourteenDet (i j k : Fin 14) : List ℤ :=
  let p := fourteenPolys
  add (sub (mul (p i 0) (sub (mul (p j 1) (p k 2)) (mul (p j 2) (p k 1))))
    (mul (p i 1) (sub (mul (p j 0) (p k 2)) (mul (p j 2) (p k 0)))))
    (mul (p i 2) (sub (mul (p j 0) (p k 1)) (mul (p j 1) (p k 0))))

theorem eval_fourteenDet (s : ℝ) (i j k : Fin 14) : eval s (fourteenDet i j k) =
    det₃ (fourteenVectors s i) (fourteenVectors s j) (fourteenVectors s k) := by
  simp only [fourteenDet, eval_add, eval_sub, eval_mul, eval_fourteenPolys, det₃]

private theorem hasLowSign_fourteenDet : ∀ i j k, hasLowSign (fourteenDet i j k) = true := by
  decide +kernel

/-- For `|s| < 3 - 2 * √2` the two quadratic determinants are positive. -/
theorem quadratics_pos {s : ℝ} (hs : |s| < 3 - 2 * √2) :
    0 < s ^ 2 + 6 * s + 1 ∧ 0 < s ^ 2 - 6 * s + 1 ∧ |s| < 43 / 250 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 2
  have h3 : (1.414 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  obtain ⟨h4, h5⟩ := abs_lt.1 hs
  refine ⟨?_, ?_, by linarith⟩
  · nlinarith
  · nlinarith

/-- **The signs of all determinants** for small `s ≠ 0`. -/
theorem sign_det₃_fourteenVectors {s : ℝ} (h0 : s ≠ 0) (hs : |s| < 3 - 2 * √2) (i j k : Fin 14) :
    SignType.sign (det₃ (fourteenVectors s i) (fourteenVectors s j) (fourteenVectors s k)) =
      lowSign (fourteenDet i j k) := by
  obtain ⟨h1, h2, h3⟩ := quadratics_pos hs
  rw [← eval_fourteenDet]
  exact sign_eval h0 h3.le h1 h2 (hasLowSign_fourteenDet i j k)

theorem span_fourteenVectors (s : ℝ) : Submodule.span ℝ (range (fourteenVectors s)) = ⊤ := by
  have h : LinearIndependent ℝ (fourteenVectors s ∘ ![0, 1, 2]) := by
    refine Matrix.linearIndependent_rows_of_det_ne_zero
      (A := Matrix.of fun i => fourteenVectors s (![0, 1, 2] i)) ?_
    rw [det_of_eq_det₃]
    simp [det₃, fourteenVectors]
  refine top_le_iff.1 ((h.span_eq_top_of_card_eq_finrank' (by simp)).ge.trans
    (Submodule.span_mono (range_comp_subset_range _ _)))

/-- **The oriented matroid does not depend on the parameter**: for all `s` with
`0 < |s| < 3 - 2 * √2` the fourteen vectors have the same oriented matroid. -/
theorem ofVectors_fourteenVectors_eq {s t : ℝ} (hs0 : s ≠ 0) (hs : |s| < 3 - 2 * √2)
    (ht0 : t ≠ 0) (ht : |t| < 3 - 2 * √2) :
    ofVectors ℝ (fourteenVectors s) = ofVectors ℝ (fourteenVectors t) := by
  refine ofVectors_eq_of_chirotope_eq (span_fourteenVectors s) (span_fourteenVectors t)
    (funext fun x => ?_)
  rw [chirotope, chirotope, det_of_eq_det₃, det_of_eq_det₃, sign_det₃_fourteenVectors hs0 hs,
    sign_det₃_fourteenVectors ht0 ht]

theorem abs_one_div_ten_lt : |(1 / 10 : ℝ)| < 3 - 2 * √2 := by
  have h : √2 < 1.415 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [abs_of_pos (by norm_num)]
  linarith

/-- The determinant of the last three vectors. -/
theorem det₃_fourteenVectors_last (s : ℝ) :
    det₃ (fourteenVectors s 11) (fourteenVectors s 12) (fourteenVectors s 13) = 32 * s ^ 2 := by
  simp [det₃, fourteenVectors]
  ring

/-! ### The reflection -/

/-- The permutation of the labels for the exchange of the first two coordinates. -/
def fourteenSwap : Equiv.Perm (Fin 14) where
  toFun := ![1, 0, 3, 2, 4, 6, 5, 8, 7, 10, 9, 12, 11, 13]
  invFun := ![1, 0, 3, 2, 4, 6, 5, 8, 7, 10, 9, 12, 11, 13]
  left_inv := by decide
  right_inv := by decide

/-- **The change of the sign of the parameter** is the reflection that exchanges the first two
coordinates, together with a permutation of the labels. -/
theorem fourteenVectors_neg (s : ℝ) (i : Fin 14) :
    fourteenVectors (-s) i =
      LinearMap.funLeft ℝ ℝ (Equiv.swap (0 : Fin 3) 1) (fourteenVectors s (fourteenSwap i)) := by
  funext j
  rw [LinearMap.funLeft_apply]
  fin_cases i <;> fin_cases j <;>
    simp [fourteenVectors, fourteenSwap, Equiv.swap_apply_of_ne_of_ne] <;> ring

end TopComb.OrientedMatroid
