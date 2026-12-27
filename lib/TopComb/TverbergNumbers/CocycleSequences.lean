module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Cochains on sequences of points

A cochain of degree `k` on a set `E` is a function of `k + 1` points. In this module it is a
function of a sequence `x : ℕ → E` that uses only the entries `x 0, …, x k`; the sequences avoid
casts between the types `Fin (k + 1)`.

* `skip i x`: the sequence without the entry `x i`; `push b x`: the sequence `b, x 0, x 1, …`;
* `alternatingSum m β`: the function `x ↦ ∑ i < m, (-1) ^ i β (skip i x)`. For a cochain `β` of
  degree `k` the coboundary is `alternatingSum (k + 2) β`;
* `alternatingSum_alternatingSum`: the composition of two consecutive coboundaries is zero;
* `cup p α β`: the cup product with a cochain `α` of degree `p`, and
  `alternatingSum_cup`, the Leibniz rule.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

open Finset

variable {E R : Type*} [CommRing R]

/-- The sequence `x` without the entry with the index `i`. -/
def skip (i : ℕ) (x : ℕ → E) : ℕ → E := fun m => if m < i then x m else x (m + 1)

/-- The sequence `b, x 0, x 1, …`. -/
def push (b : E) (x : ℕ → E) : ℕ → E
  | 0 => b
  | m + 1 => x m

@[simp] theorem push_zero (b : E) (x : ℕ → E) : push b x 0 = b := rfl

@[simp] theorem push_succ (b : E) (x : ℕ → E) (m : ℕ) : push b x (m + 1) = x m := rfl

theorem skip_of_lt {i m : ℕ} (h : m < i) (x : ℕ → E) : skip i x m = x m := by simp [skip, h]

theorem skip_of_le {i m : ℕ} (h : i ≤ m) (x : ℕ → E) : skip i x m = x (m + 1) := by
  simp [skip, Nat.not_lt.mpr h]

theorem skip_zero (x : ℕ → E) : skip 0 x = fun m => x (m + 1) := rfl

@[simp] theorem skip_zero_push (b : E) (x : ℕ → E) : skip 0 (push b x) = x := rfl

@[simp] theorem skip_succ_push (i : ℕ) (b : E) (x : ℕ → E) :
    skip (i + 1) (push b x) = push b (skip i x) := by
  funext m
  cases m with
  | zero => simp [skip]
  | succ m => simp [skip]

theorem push_head (x : ℕ → E) : push (x 0) (fun m => x (m + 1)) = x := by
  funext m
  cases m <;> rfl

/-- The alternating sum `∑ i < m, (-1) ^ i β (skip i x)`. For a cochain `β` of degree `k` and
`m = k + 2` this is the coboundary of `β`. -/
def alternatingSum (m : ℕ) (β : (ℕ → E) → R) : (ℕ → E) → R :=
  fun x => ∑ i ∈ range m, (-1) ^ i * β (skip i x)

theorem alternatingSum_apply (m : ℕ) (β : (ℕ → E) → R) (x : ℕ → E) :
    alternatingSum m β x = ∑ i ∈ range m, (-1) ^ i * β (skip i x) := rfl

theorem alternatingSum_sub (m : ℕ) (β γ : (ℕ → E) → R) :
    alternatingSum m (fun x => β x - γ x) =
      fun x => alternatingSum m β x - alternatingSum m γ x := by
  funext x
  simp only [alternatingSum, mul_sub, sum_sub_distrib]

theorem alternatingSum_add (m : ℕ) (β γ : (ℕ → E) → R) :
    alternatingSum m (fun x => β x + γ x) =
      fun x => alternatingSum m β x + alternatingSum m γ x := by
  funext x
  simp only [alternatingSum, mul_add, sum_add_distrib]

@[simp] theorem alternatingSum_zero (m : ℕ) :
    alternatingSum m (fun _ : ℕ → E => (0 : R)) = fun _ => 0 := by
  funext x
  simp [alternatingSum]

/-- The alternating sum on a sequence with the first entry `b`. -/
theorem alternatingSum_push (m : ℕ) (β : (ℕ → E) → R) (b : E) (x : ℕ → E) :
    alternatingSum (m + 1) β (push b x) = β x - alternatingSum m (fun y => β (push b y)) x := by
  rw [alternatingSum, sum_range_succ']
  simp only [skip_succ_push, skip_zero_push, pow_succ, pow_zero, one_mul, alternatingSum]
  rw [add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The coboundary of a cochain on a cone. -/
theorem alternatingSum_cone (m : ℕ) (β : (ℕ → E) → R) (b : E) :
    (fun y => alternatingSum (m + 1) β (push b y)) =
      fun y => β y - alternatingSum m (fun y => β (push b y)) y :=
  funext fun y => alternatingSum_push m β b y

/-- The composition of two consecutive coboundaries is zero. -/
theorem alternatingSum_alternatingSum (m : ℕ) (β : (ℕ → E) → R) :
    alternatingSum (m + 1) (alternatingSum m β) = fun _ => 0 := by
  induction m generalizing β with
  | zero => funext x; simp [alternatingSum]
  | succ m ih =>
    funext x
    rw [← push_head x, alternatingSum_push]
    have h : (fun y => alternatingSum (m + 1) β (push (x 0) y)) =
        fun y => β y - alternatingSum m (fun y => β (push (x 0) y)) y :=
      funext fun y => alternatingSum_push m β (x 0) y
    rw [h, alternatingSum_sub, ih]
    simp

/-- The cup product of a cochain `α` of degree `p` and a cochain `β`. -/
def cup (p : ℕ) (α β : (ℕ → E) → R) : (ℕ → E) → R := fun x => α x * β fun m => x (p + m)

/-- **The Leibniz rule** for the cup product of a cochain `α` of degree `p`, that is, a function of
the first `p + 1` entries, and a function `β`. -/
theorem alternatingSum_cup (p r : ℕ) (α β : (ℕ → E) → R)
    (hα : ∀ x y : ℕ → E, (∀ i ≤ p, x i = y i) → α x = α y) (x : ℕ → E) :
    alternatingSum (p + 1 + r) (cup p α β) x =
      alternatingSum (p + 2) α x * β (fun m => x (p + 1 + m)) +
        (-1) ^ p * α x * alternatingSum (r + 1) β (fun m => x (p + m)) := by
  have h1 : ∑ i ∈ range (p + 1), (-1) ^ i * cup p α β (skip i x) =
      (∑ i ∈ range (p + 1), (-1) ^ i * α (skip i x)) * β (fun m => x (p + 1 + m)) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have : (fun m => skip i x (p + m)) = fun m => x (p + 1 + m) := by
      funext m
      rw [skip_of_le (by omega)]
      congr 1
      omega
    rw [cup, this, mul_assoc]
  have h2 (j : ℕ) : cup p α β (skip (p + 1 + j) x) =
      α x * β (skip (j + 1) fun m => x (p + m)) := by
    rw [cup, hα (skip (p + 1 + j) x) x fun i hi => skip_of_lt (by omega) x]
    congr 2
    funext m
    by_cases hm : m < j + 1
    · rw [skip_of_lt hm, skip_of_lt (by omega)]
    · rw [skip_of_le (by omega), skip_of_le (by omega)]
      congr 1
  have h3 : α (skip (p + 1) x) = α x := hα _ _ fun i hi => skip_of_lt (by omega) x
  have h4 : skip 0 (fun m => x (p + m)) = fun m => x (p + 1 + m) := by
    funext m
    change x (p + (m + 1)) = _
    congr 1
    omega
  rw [alternatingSum, sum_range_add, h1]
  simp only [h2, alternatingSum]
  rw [sum_range_succ (n := p + 1), h3, sum_range_succ' _ r, h4]
  have h5 : ∑ j ∈ range r, (-1 : R) ^ (p + 1 + j) * (α x * β (skip (j + 1) fun m => x (p + m))) =
      (-1) ^ p * α x * ∑ j ∈ range r, (-1) ^ (j + 1) * β (skip (j + 1) fun m => x (p + m)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h5]
  ring

end TopComb.TverbergNumbers
