module

public import TopComb.QuantitativeDBS.Closed
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Powerset

/-! # Signed supports for the sharp one-point example -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

open AlgebraicHelly
variable {n k h : ℕ} {I : Type}

theorem sum_rows (s : Finset I) (f : I → Row n) (x : Fin n → ℝ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,ContinuousAffineMap.add_apply,ih]

/-- A choice of sign and a nonempty coordinate support. -/
abbrev Label (n : ℕ) := Bool × {s : Finset (Fin n) // s.Nonempty}

theorem labels (n : ℕ) : Fintype.card (Label n) = 2 * (2^n - 1) := by
  have he : Fintype.card {s : Finset (Fin n) // ¬ s.Nonempty} = 1 := by
    rw [Fintype.card_subtype]
    rw [show univ.filter (fun x : Finset (Fin n) => ¬ x.Nonempty) = {∅} by ext; simp]
    exact card_singleton _
  simp only [Label,Fintype.card_prod,Fintype.card_bool]
  have hc := Fintype.card_subtype_compl (fun s : Finset (Fin n) => s.Nonempty)
  rw [Fintype.card_finset,Fintype.card_fin,he] at hc
  congr 1
  omega

/-- The sign changes a point to the opposite orthant. -/
def orient (b : Bool) (x : Fin n → ℝ) := if b then x else -x

/-- Indicator of a coordinate set. -/
def flag (s : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ s then 1 else 0

/-- The lattice witness of a signed support. -/
def witness (a : Label n) := orient a.1 (flag a.2.val)

/-- The sum of the signed excesses over one on the support, with weight
`n+1`, minus the sum of the other signed coordinates. -/
def test (a : Label n) : Row n :=
  let X (i) : Row n := if a.1 then coord i else -coord i
  ((n : ℝ)+1) • (∑ i ∈ a.2.val, (X i - fixed 1)) - ∑ i ∈ a.2.valᶜ, X i

theorem test_apply (a : Label n) (x : Fin n → ℝ) :
    test a x = (n+1 : ℝ) * ∑ i ∈ a.2.val, (orient a.1 x i - 1) -
      ∑ i ∈ a.2.valᶜ, orient a.1 x i := by
  rcases a with ⟨b,s⟩
  cases b <;> simp [test,sum_rows,orient,coord,fixed]

theorem flag_mem (s : Finset (Fin n)) : flag s ∈ lattice n := by
  refine ⟨(fun i => if i ∈ s then 1 else 0),?_⟩
  ext i
  simp [grid,flag,apply_ite]

theorem signed_mem {x : Fin n → ℝ} (hx : x ∈ lattice n) (b : Bool) :
    orient b x ∈ lattice n := by
  obtain ⟨z,rfl⟩ := hx
  cases b
  · exact ⟨-z, by ext; simp [grid,orient]⟩
  exact ⟨z,rfl⟩

theorem witness_nonzero (a : Label n) : witness a ≠ 0 := by
  obtain ⟨i,hi⟩ := a.2.property
  intro h
  have he := congrFun h i
  cases h' : a.1 <;> simp [witness,orient,h',flag,hi] at he

theorem witness_mem (a : Label n) : witness a ∈ lattice n :=
  signed_mem (flag_mem _) _

theorem orient_self (b : Bool) (x : Fin n → ℝ) : orient b (orient b x) = x := by
  cases b <;> simp [orient]

theorem test_tight (a : Label n) : test a (witness a) = 0 := by
  rw [test_apply]
  simp only [witness,orient_self]
  have hi : ∑ i ∈ a.2.val, (flag a.2.val i - 1) = 0 :=
    sum_eq_zero fun i h => by simp [flag,h]
  have hj : ∑ i ∈ a.2.valᶜ, flag a.2.val i = 0 :=
    sum_eq_zero fun i h => by simp [flag,mem_compl.mp h]
  rw [hi,hj,mul_zero,sub_zero]

theorem test_zero (a : Label n) : test a 0 < 0 := by
  rw [test_apply]
  have h : orient a.1 (0 : Fin n → ℝ) = 0 := by simp [orient]
  have ht : (0 : ℝ) < #a.2.val := by exact_mod_cast card_pos.mpr a.2.property
  simp only [h,Pi.zero_apply,zero_sub,sum_const,smul_neg,nsmul_eq_mul,mul_one,mul_zero,
    sub_zero,mul_neg,neg_lt_zero]
  positivity

end TopComb.QuantitativeDBS
