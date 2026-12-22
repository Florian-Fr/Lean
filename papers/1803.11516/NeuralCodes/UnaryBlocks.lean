module

public import NeuralCodes.Network

/-!
# Unary blocks in the binary encoding of formulas

Each natural number is a run of ones followed by a zero. A single scan counts the ones
since the last zero and accumulates the completed blocks in reverse order.
-/

@[expose] public section

namespace NeuralCodes.SAT

/-- Concatenate the unary representations, including a delimiter for each entry. -/
def blocks (l : List ℕ) : List Bool :=
  l.flatMap (fun i => List.replicate i true ++ [false])

/-- Read the remaining bits with a pending run of length `k` and a reversed prefix `a`. -/
def readBlocks : List Bool → ℕ → List ℕ → Option (List ℕ)
  | [], 0, a => some a.reverse
  | [], _ + 1, _ => none
  | true :: w, k, a => readBlocks w (k + 1) a
  | false :: w, k, a => readBlocks w 0 (k :: a)

/-- Decode unary blocks, rejecting an unterminated run of ones. -/
def unblocks (w : List Bool) : Option (List ℕ) := readBlocks w 0 []

private theorem read_ones (n : ℕ) (w : List Bool) (k : ℕ) (a : List ℕ) :
    readBlocks (List.replicate n true ++ w) k a = readBlocks w (k + n) a := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, readBlocks, ih, Nat.add_right_comm]
    rfl

private theorem read_blocks (l a : List ℕ) :
    readBlocks (blocks l) 0 a = some (a.reverse ++ l) := by
  induction l generalizing a with
  | nil => simp [blocks, readBlocks]
  | cons n l ih =>
    have h : blocks (n :: l) = List.replicate n true ++ false :: blocks l := by
      simp [blocks]
    rw [h, read_ones, Nat.zero_add, readBlocks, ih]
    simp

theorem unblocks_blocks (l : List ℕ) : unblocks (blocks l) = some l := by
  simp [unblocks, read_blocks]

private theorem blocks_read {w : List Bool} {k : ℕ} {a l : List ℕ}
    (h : readBlocks w k a = some l) :
    blocks l = blocks a.reverse ++ List.replicate k true ++ w := by
  induction w generalizing k a with
  | nil =>
    cases k with
    | zero =>
      rw [readBlocks, Option.some.injEq] at h
      simp [← h]
    | succ => simp [readBlocks] at h
  | cons b w ih =>
    cases b with
    | false =>
      rw [readBlocks] at h
      simpa [blocks] using ih h
    | true =>
      rw [readBlocks] at h
      simpa [List.replicate_succ'] using ih h

theorem blocks_unblocks {w : List Bool} {l : List ℕ} (h : unblocks w = some l) :
    blocks l = w := by
  simpa [blocks] using blocks_read h

/-- The number of bits includes a zero for every block, including a block of value zero. -/
theorem blocks_length (l : List ℕ) : (blocks l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [blocks, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_nil, List.sum_cons, List.length_cons] at *
    omega

end NeuralCodes.SAT
