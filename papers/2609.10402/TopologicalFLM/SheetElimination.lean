module

public import TopologicalFLM.BinaryElimination
public import TopologicalFLM.SheetComparison
public import Mathlib.Data.List.Basic

public section
namespace TopologicalFLM.Algorithms.BinaryElimination

abbrev Equation (α : Type) := List α × Bool

/-- Interpret a Boolean right-hand side in the field with two elements. -/
def bit : Bool → F | false => 0 | true => 1
private theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide
private theorem bit_inj : Function.Injective bit := by decide
private theorem bit_read (a : F) : bit (decide (a = 1)) = a := by
  rcases zero_or_one a with rfl | rfl <;> decide

private theorem bit_fold (xs : List Bool) (b : Bool) :
    bit (xs.foldl xor b) = bit b + (xs.map bit).sum := by
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih => simp [ih, bit_xor, add_assoc]

/-- Coefficient of one column, with repeated occurrences added modulo two. -/
def weight {α : Type} {d : ℕ} (col : α → Fin d) (i : Fin d) : List α → F
  | [] => 0
  | a::as => (if col a = i then 1 else 0) + weight col i as

def rowOf {α : Type} {d : ℕ} (col : α → Fin d) (e : Equation α) : Row d :=
  (Vector.ofFn (fun i => weight col i e.1), bit e.2)

private theorem sum_weights {α : Type} {d : ℕ} (col : α → Fin d) (x : Fin d → F) (xs : List α) :
    ∑ i, weight col i xs * x i = (xs.map (fun a => x (col a))).sum := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih => simp [weight, add_mul, Finset.sum_add_distrib, ih, ite_mul]

private theorem eval_row {α : Type} {d : ℕ} (col : α → Fin d) (x : Fin d → F) (e : Equation α) :
    eval (rowOf col e) x = (e.1.map (fun a => x (col a))).sum := by
  change (∑ i, (Vector.ofFn (fun i => weight col i e.1)).get i * x i) = _
  convert sum_weights col x e.1 using 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Vector.get]
  rfl

/-- Column lookup; the final zero column handles missing labels, so lookup is total even
when the list is empty. Only the recorded labels occur in the compiled system. -/
def column {α : Type} [DecidableEq α] (cols : List α) (a : α) : Fin (cols.length+1) :=
  ⟨cols.idxOf a, Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩

def columns {α : Type} [DecidableEq α] (es : List (Equation α)) : List α :=
  (es.flatMap Prod.fst).eraseDups

/-- Run the dense elimination backend on equations specified by variable occurrences. -/
def runList {α : Type} [DecidableEq α] (es : List (Equation α)) : Bool × ℕ :=
  let cols := columns es
  run (cols.length+1) (es.map (rowOf (column cols)))

/-- The elimination-stage coefficient writes for an explicitly listed system, including
the one extra column reserved by the total lookup function. -/
theorem runList_write_bound {α : Type} [DecidableEq α] (es : List (Equation α)) :
    (runList es).2 ≤ es.length * ((columns es).length+1)^2 := by
  simpa only [runList, List.length_map] using
    coefficient_write_bound ((columns es).length+1) (es.map (rowOf (column (columns es))))

/-- Executable consistency test for a list of XOR equations. -/
def testList {α : Type} [DecidableEq α] (es : List (Equation α)) : Bool := (runList es).1

/-- The coefficient construction and elimination decide exactly the original XOR equations. -/
theorem testList_correct {α : Type} [DecidableEq α] (es : List (Equation α)) :
    testList es = true ↔ ∃ f : α → Bool, ∀ e ∈ es, (e.1.map f).foldl xor false = e.2 := by
  let cols := columns es
  let c := column cols
  change (run _ (es.map (rowOf c))).1 = true ↔ _
  rw [run_correct]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun a => decide (x (c a) = 1), fun e he => bit_inj ?_⟩
    have h := hx (rowOf c e) (List.mem_map_of_mem he)
    rw [eval_row] at h
    rw [bit_fold]
    change _ = bit e.2 at h
    simpa only [show bit false = 0 from rfl, zero_add, List.map_map, Function.comp_def, bit_read] using h
  · rintro ⟨f,hf⟩
    let x (i : Fin (cols.length+1)) := (cols[i.val]?).elim 0 (fun a => bit (f a))
    refine ⟨x, fun r hr => ?_⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have hmap : e.1.map (fun a => x (c a)) = e.1.map (fun a => bit (f a)) := by
      apply List.map_congr_left
      intro a ha
      have hc : a ∈ cols := by
        simp only [cols, columns, List.mem_eraseDups, List.mem_flatMap]
        exact ⟨e,he,ha⟩
      simp [x,c,column,List.getElem?_idxOf hc]
    rw [eval_row, hmap]
    have eqn := congrArg bit (hf e he)
    rw [bit_fold] at eqn
    change _ = bit e.2
    simpa only [show bit false = 0 from rfl, zero_add, List.map_map, Function.comp_def] using eqn

end TopologicalFLM.Algorithms.BinaryElimination

namespace TopologicalFLM.Algorithms.Sheets

/-- Lexicographic order on the sorted elements, used to enumerate nested simplex-orbit keys. -/
@[instance_reducible] private def setOrder (α : Type) [LinearOrder α] : LinearOrder (Finset α) :=
  LinearOrder.lift' (fun s : Finset α => s.sort (· ≤ ·)) fun s t h => by
    simpa using congrArg List.toFinset h

private def linearList {α : Type} [LinearOrder α] (s : Finset α) := s.sort (· ≤ ·)

private def equationList {V : Type} [LinearOrder V] (es : Finset (Equation V)) : List (Equation V) :=
  letI := setOrder V
  letI := setOrder (Finset V)
  letI : LinearOrder (Equation V) := LinearOrder.lift' (fun e : Equation V => toLex e) toLex.injective
  linearList es

private theorem mem_equationList {V : Type} [LinearOrder V] {es : Finset (Equation V)} {e : Equation V} :
    e ∈ equationList es ↔ e ∈ es := by simp [equationList, linearList]

/-- Gaussian elimination specialized to the simplex-orbit equations used by the height algorithm. -/
def gaussian {V : Type} [LinearOrder V] : Solver V := fun es => BinaryElimination.testList (equationList es)

theorem gaussian_correct {V : Type} [LinearOrder V] : EliminationInput (gaussian (V := V)) := by
  intro es
  simp only [gaussian, BinaryElimination.testList_correct, mem_equationList, Solvable, Satisfies]

/-- The height computation with a concrete solver. The two remaining hypotheses identify
its sheet class in singular cohomology and bound its height by the mapping index. -/
theorem height_with_elimination {V : Type} [LinearOrder V] [Fintype V] {K : AbstractSimplicialComplex V}
    (t : Involution K) (w : Height.H (QuotientSpace t) 1) (c : ComparisonInput t w) (ind : IndexInput t w)
    (fs : Facets V) (hp : Presents K fs) (L : ℕ) (hn : 2 ≤ Fintype.card V)
    (hl : Fintype.card V ≤ L) (hf : Fits fs L) :
    Maximum (PowerNonzero t w) (compute t.s gaussian fs L) :=
  (height_algorithm t w c ind gaussian gaussian_correct fs hp L hn hl hf).1

end TopologicalFLM.Algorithms.Sheets
