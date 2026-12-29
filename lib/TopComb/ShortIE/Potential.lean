module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A deterministic choice of a small hitting set

For Theorem 1.1 of arXiv:1207.2591, expose the elements in a fixed order.
A two-term potential controls the number selected in each region and
penalizes missing any region large enough to require a hit.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- A region that must be hit at the current stage. -/
def required (m : ℕ) (p : ℚ) (A : Finset ι) : Prop :=
  (m : ℚ) * (1-p)^#A ≤ 1

instance (m : ℕ) (p : ℚ) (A : Finset ι) : Decidable (required m p A) :=
  inferInstanceAs (Decidable ((m : ℚ) * (1-p)^#A ≤ 1))

/-- The missed-region penalty with `H` selected and `P` undecided. -/
def miss (m : ℕ) (p : ℚ) (A H P : Finset ι) : ℚ :=
  if required m p A ∧ Disjoint A H then (1-p)^#(A ∩ P) else 0

/-- The contribution of a single region to the potential. -/
def weight (m b : ℕ) (p : ℚ) (A H P : Finset ι) : ℚ :=
  2^#(A ∩ H) * (1+p)^#(A ∩ P) + 2^b * miss m p A H P

/-- The sum of the contributions of the regions of a Venn diagram. -/
def energy (V : Finset (Finset ι)) (m b : ℕ) (p : ℚ) (H P : Finset ι) : ℚ :=
  ∑ A ∈ V, weight m b p A H P

variable (V : Finset (Finset ι)) (m b : ℕ) (p : ℚ)

private theorem balance (A H P : Finset ι) (x : ι) (hx : x ∉ H) (hx' : x ∉ P) :
    weight m b p A H (insert x P) =
      p * weight m b p A (insert x H) P + (1-p) * weight m b p A H P := by
  by_cases ha : x ∈ A
  · simp only [weight,miss,inter_insert_of_mem ha,
      card_insert_of_notMem (show x ∉ A ∩ H by simp [hx]),
      card_insert_of_notMem (show x ∉ A ∩ P by simp [hx']),
      disjoint_insert_right,ha,not_true_eq_false,false_and,and_false,ite_false,pow_succ]
    split <;> ring
  simp only [weight,miss,inter_insert_of_notMem ha,disjoint_insert_right,ha,
    not_false_eq_true,true_and]
  ring

/-- Greedily include or exclude the next element according to the lower potential. -/
def pick : List ι → Finset ι → Finset ι
  | [], H => H
  | x :: xs, H =>
    let P := xs.toFinset
    let H' := if energy V m b p (insert x H) P ≤ energy V m b p H P then insert x H else H
    pick xs H'

theorem pick_le (hp : 0 ≤ p) (hp' : p ≤ 1) (L : List ι) (hl : L.Nodup)
    (H : Finset ι) (hd : Disjoint H L.toFinset) :
    energy V m b p (pick V m b p L H) ∅ ≤ energy V m b p H L.toFinset := by
  induction L generalizing H with
  | nil => simp [pick]
  | cons x xs ih =>
    rw [List.toFinset_cons,disjoint_insert_right] at hd
    rw [List.nodup_cons] at hl
    have hx : x ∉ xs.toFinset := by simpa using hl.1
    have he : energy V m b p H (insert x xs.toFinset) =
        p * energy V m b p (insert x H) xs.toFinset + (1-p) * energy V m b p H xs.toFinset := by
      unfold energy
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun A _ => balance m b p A H xs.toFinset x hd.1 hx)
    rw [List.toFinset_cons,he,pick]
    split
    next h =>
      apply (ih hl.2 _ (disjoint_insert_left.mpr ⟨hx,hd.2⟩)).trans
      linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp')]
    next h =>
      apply (ih hl.2 _ hd.2).trans
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hp]

end TopComb.ShortIE
