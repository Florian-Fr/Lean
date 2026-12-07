module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TopologicalFLM.Algorithms.BinaryElimination

abbrev F := ZMod 2
abbrev Row (d : ℕ) := Vector F d × F

/-- Evaluation of the left side of a binary linear equation. -/
def eval {d : ℕ} (r : Row d) (x : Fin d → F) : F := ∑ i, r.1.get i * x i

def Solves {d : ℕ} (x : Fin d → F) (rows : List (Row d)) := ∀ r ∈ rows, eval r x = r.2

/-- Drop the leading column. -/
def strip {d : ℕ} (r : Row (d+1)) : Row d := (Vector.ofFn (fun i => r.1.get i.succ), r.2)

/-- Subtract a multiple of a unit pivot row and drop the cleared column. -/
def clear {d : ℕ} (p r : Row (d+1)) : Row d :=
  (Vector.ofFn (fun i => r.1.get i.succ - r.1.get 0 * p.1.get i.succ), r.2 - r.1.get 0 * p.2)

private theorem eval_split {d : ℕ} (r : Row (d+1)) (x : Fin (d+1) → F) :
    eval r x = r.1.get 0 * x 0 + eval (strip r) (fun i => x i.succ) := by
  rw [eval, Fin.sum_univ_succ]
  simp [eval, strip, Vector.get]
  rfl

private theorem eval_cons {d : ℕ} (r : Row (d+1)) (a : F) (x : Fin d → F) :
    eval r (Fin.cons a x) = r.1.get 0 * a + eval (strip r) x := by
  rw [eval_split]
  simp

private theorem eval_clear {d : ℕ} (p r : Row (d+1)) (x : Fin d → F) :
    eval (clear p r) x = eval (strip r) x - r.1.get 0 * eval (strip p) x := by
  simp [eval, clear, strip, Vector.get, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rfl

/-- Solving a system with a unit pivot is equivalent to solving its elimination step.
The first coordinate is recovered from the pivot equation. -/
theorem clear_iff {d : ℕ} {rows : List (Row (d+1))} {p : Row (d+1)} (hp : p ∈ rows)
    (h₁ : p.1.get 0 = 1) :
    (∃ x, Solves x (rows.map (clear p))) ↔ ∃ x, Solves x rows := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨Fin.cons (p.2 - eval (strip p) x) x, fun r hr => ?_⟩
    have h := hx (clear p r) (List.mem_map_of_mem hr)
    rw [eval_clear] at h
    change _ = r.2 - r.1.get 0 * p.2 at h
    rw [eval_cons]
    linear_combination h
  · rintro ⟨x,hx⟩
    refine ⟨fun i => x i.succ, ?_⟩
    rintro z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    have hp' := hx p hp
    rw [eval_split, h₁, one_mul] at hp'
    have hr' := hx r hr
    rw [eval_split] at hr'
    rw [eval_clear]
    change _ = r.2 - r.1.get 0 * p.2
    linear_combination hr' - r.1.get 0 * hp'

private theorem strip_iff {d : ℕ} {rows : List (Row (d+1))}
    (h : ∀ r ∈ rows, r.1.get 0 = 0) :
    (∃ x, Solves x (rows.map strip)) ↔ ∃ x, Solves x rows := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨Fin.cons 0 x, fun r hr => ?_⟩
    simpa [eval_cons, strip] using hx (strip r) (List.mem_map_of_mem hr)
  · rintro ⟨x,hx⟩
    refine ⟨fun i => x i.succ, fun z hz => ?_⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    simpa [eval_split r x, h r hr, strip] using hx r hr

/-- Binary Gaussian elimination. Alongside the answer, count the coefficient entries
written when constructing the successively shorter rows. -/
def run : (d : ℕ) → List (Row d) → Bool × ℕ
  | 0, rows => (rows.all (fun r => decide (r.2 = 0)), 0)
  | d+1, rows =>
    let next := match rows.find? (fun r => decide (r.1.get 0 = 1)) with
      | some p => rows.map (clear p)
      | none => rows.map strip
    let result := run d next
    (result.1, result.2 + rows.length * d)

theorem zero_or_one : ∀ z : F, z = 0 ∨ z = 1 := by decide

/-- The executable test answers true exactly for consistent systems, including systems
with no equations, no variables or contradictory constant rows. -/
theorem run_correct (d : ℕ) (rows : List (Row d)) :
    (run d rows).1 = true ↔ ∃ x, Solves x rows := by
  induction d with
  | zero =>
    simp only [run, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨Fin.elim0, fun r hr => by simp [eval, h r hr]⟩
    · rintro ⟨x,hx⟩ r hr
      simpa [eval] using (hx r hr).symm
  | succ d ih =>
    simp only [run]
    split
    next p h =>
      apply (ih _).trans
      apply clear_iff (List.mem_of_find?_eq_some h)
      simpa only [decide_eq_true_eq] using List.find?_some h
    next h =>
      apply (ih _).trans
      apply strip_iff
      intro r hr
      have hn : r.1.get 0 ≠ 1 := fun he => by
        have := List.find?_eq_none.mp h r hr
        simp [he] at this
      exact (zero_or_one _).resolve_right hn

/-- A run on `s` rows and `d` variables writes at most `s*d²` field coefficients. -/
theorem coefficient_write_bound (d : ℕ) (rows : List (Row d)) : (run d rows).2 ≤ rows.length * d^2 := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    simp only [run]
    split <;> rename_i h
    all_goals
      apply (Nat.add_le_add_right (ih _) _).trans
      rw [List.length_map]
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left rows.length (by nlinarith)

end TopologicalFLM.Algorithms.BinaryElimination
