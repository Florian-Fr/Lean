module

public import TopComb.BigradedReduction.Recovery
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Matrix multiplication using one minimal presentation

Theorem 17 of arXiv:2612.05934v1. The decoder locates each row and
column by an explicit grade scan and uses four entries per product entry.
Only the presentation matrix and its two lists of grades are read.
-/

@[expose] public section

noncomputable section

open TopComb.BigradedReduction

namespace TopComb.MatrixLower

variable {I : Type} [Fintype I]

/-- Enumerate the indices in the given finite encoding. -/
def listing (I : Type) [Fintype I] : List I := List.ofFn (Fintype.equivFin I).symm

/-- One scan for a target grade. -/
def hits (a : I → Grade) (s : Grade) :=
  (listing I).filter (fun i => decide (a i = s))

theorem hits_nonempty (a : I → Grade) (s : Grade) (h : ∃ i, a i = s) : hits a s ≠ [] := by
  obtain ⟨i,rfl⟩ := h
  have hi : i ∈ listing I := List.mem_ofFn.mpr ((Fintype.equivFin I).symm.surjective i)
  have hs : i ∈ hits a (a i) := List.mem_filter.mpr ⟨hi,by simp⟩
  exact List.ne_nil_of_mem hs

/-- Locate an index with a prescribed grade. -/
def findGrade (a : I → Grade) (s : Grade) (h : ∃ i, a i = s) : I :=
  (hits a s).head (hits_nonempty a s h)

theorem findGrade_eq (a : I → Grade) (s : Grade) (h : ∃ i, a i = s) :
    a (findGrade a s h) = s :=
  of_decide_eq_true (List.mem_filter.mp (List.head_mem (hits_nonempty a s h))).2

/-- The two input matrices are square. -/
abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

variable {K : Type*} [Field K] {n : ℕ} {E D : Mat K n}

/-- A solver answer for the instance of Figure 6. Its correctness data
certify the grade searches but do not supply a permutation or scalars. -/
structure Answer (E D : Mat K n) where
  /-- Row indices of the returned matrix. -/
  I : Type
  /-- Column indices of the returned matrix. -/
  J : Type
  /-- Finite encoding of the rows. -/
  [rows : Fintype I]
  /-- Finite encoding of the columns. -/
  [cols : Fintype J]
  /-- Output presentation, including both grade arrays. -/
  Q : Boundary K I J
  /-- The output presents the input homology. -/
  correct : Nonempty (Q.Presentation (input E D).homology)
  /-- It meets the matrix minimality criterion. -/
  minimal : Q.Minimal

attribute [instance] Answer.rows Answer.cols

namespace Answer

variable (x : Answer E D) (hn : 0 < n)

include hn in
theorem grade_tables :
    (∀ v : Vertex n, ∃ i, x.Q.row i = rowGrade v) ∧
    (∀ v : Vertex n, ∃ j, x.Q.rel j = colGrade v) := by
  obtain ⟨q⟩ := x.correct
  obtain ⟨r,c,hr,hc⟩ := grade_matching E D hn q x.minimal
  exact ⟨fun v => ⟨_,hr v⟩,fun v => ⟨_,hc v⟩⟩

/-- Row lookup table, constructed once. -/
def row (v : Vertex n) := findGrade x.Q.row (rowGrade v) ((x.grade_tables hn).1 v)

/-- Column lookup table, constructed once. -/
def col (v : Vertex n) := findGrade x.Q.rel (colGrade v) ((x.grade_tables hn).2 v)

/-- Recover all entries with the negative cross ratio. -/
def decode : Mat K n := recover x.Q.mat (x.row hn) (x.col hn)

theorem decode_eq : x.decode hn = E * D := by
  obtain ⟨q⟩ := x.correct
  exact recover_eq_mul E D hn q x.minimal _ _
    (fun _ => findGrade_eq _ _ _) (fun _ => findGrade_eq _ _ _)

theorem denominator (i j : Fin n) :
    x.Q.mat (x.row hn (some i)) (x.col hn none) *
      x.Q.mat (x.row hn none) (x.col hn (some j)) ≠ 0 := by
  obtain ⟨q⟩ := x.correct
  exact denominator_ne_zero E D hn q x.minimal _ _
    (fun _ => findGrade_eq _ _ _) (fun _ => findGrade_eq _ _ _) i j

end Answer

/-- One constant-size instruction per entry of the input block matrix or grade. -/
def buildWork (n : ℕ) :=
  Fintype.card (Index n)^2 + 2 * Fintype.card (Index n)

/-- One grade comparison per index and one write to each table slot. -/
def tableWork (n : ℕ) (I : Type) [Fintype I] :=
  ∑ _ : Vertex n, ((listing I).length + 1)

/-- Per entry, four table accesses, four matrix reads, two multiplications,
a negation, a division and an output write. -/
def entryWork (n : ℕ) := ∑ _ : Fin n, ∑ _ : Fin n, 13

/-- All work besides the single call to the presentation algorithm. -/
def overhead (x : Answer E D) :=
  buildWork n + tableWork n x.I + tableWork n x.J + entryWork n

theorem overhead_eq (x : Answer E D) (hn : 0 < n) :
    overhead x = 19*n^2 + 14*n + 7 := by
  obtain ⟨q⟩ := x.correct
  obtain ⟨hi,hj⟩ := (minimal_iff_card E D hn q).mp x.minimal
  simp [overhead,buildWork,tableWork,entryWork,listing,hi,hj]
  ring

theorem overhead_le (x : Answer E D) (hn : 0 < n) : overhead x ≤ 40*n^2 := by
  rw [overhead_eq x hn]
  have hs : n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_left n hn
  omega

/-- Theorem 17 for any output ordering and any field. -/
theorem hardness (x : Answer E D) (hn : 0 < n) :
    Fintype.card (Index n) = 2*n+1 ∧ x.decode hn = E * D ∧ overhead x ≤ 40*n^2 :=
  ⟨card_index n,x.decode_eq hn,overhead_le x hn⟩

end TopComb.MatrixLower
