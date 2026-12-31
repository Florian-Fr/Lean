module

public import TopComb.StrassenProduct.Seven

/-!
# Counting the field operations in multiplication

A charged block consists of a value and the number of arithmetic
operations used to produce it. Repeated uses of a previously computed
block read the stored value. Splitting, joining and reindexing are
views of the same entries.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.StrassenProduct

open Matrix

variable {k : Type} [Field k] {n : ℕ}

/-- A square matrix together with its arithmetic cost. -/
abbrev Charged (k : Type) (n : ℕ) := Tile k n × ℕ

/-- Read a stored block without repeating any field arithmetic. -/
def load (a : Tile k n) : Charged k n := (a,0)

/-- Pointwise addition, one operation for each ordered pair of indices. -/
def add (a b : Charged k n) : Charged k n := (a.1+b.1,a.2+b.2+n^2)

/-- Pointwise subtraction. -/
def sub (a b : Charged k n) : Charged k n := (a.1-b.1,a.2+b.2+n^2)

/-- Attribute the cost of both inputs to a recursive multiplication. -/
def call (f : Tile k n → Tile k n → Charged k n)
    (a b : Charged k n) : Charged k n :=
  let c := f a.1 b.1
  (c.1,a.2+b.2+c.2)

/-- The charged block algorithm. Each of p,q,r,s,t is charged at its
first use in an output quadrant and read from storage at its second. -/
def evaluate (f : Tile k n → Tile k n → Charged k n)
    (A B C D E F G H : Tile k n) :=
  let a := load A
  let b := load B
  let c := load C
  let d := load D
  let e := load E
  let g := load G
  let h := load H
  let j := load F
  let p := call f (add a d) (add e h)
  let q := call f (add c d) e
  let r := call f a (sub j h)
  let s := call f d (sub g e)
  let t := call f (add a b) h
  let u := call f (sub c a) (add e j)
  let v := call f (sub b d) (add g h)
  let tl := add (sub (add p s) t) v
  let tr := add r (load t.1)
  let bl := add q (load s.1)
  let br := add (add (sub (load p.1) (load q.1)) (load r.1)) u
  (fromBlocks tl.1 tr.1 bl.1 br.1, tl.2+tr.2+bl.2+br.2)

theorem evaluate_eq (f : Tile k n → Tile k n → Tile k n) (w : ℕ)
    (A B C D E F G H : Tile k n) :
    evaluate (fun x y => (f x y,w)) A B C D E F G H =
      (block f A B C D E F G H,7*w + 18*n^2) := by
  apply Prod.ext
  · rfl
  simp only [evaluate,call,add,sub,load]
  ring

/-- Arithmetic-counting version of the multiplication. -/
def program : (d : ℕ) → Tile k (2^d) → Tile k (2^d) → Charged k (2^d)
  | 0, A, B => (Matrix.of fun _ _ => A 0 0 * B 0 0,1)
  | d+1, A, B =>
    let e := halves d
    let x := A.submatrix e e
    let y := B.submatrix e e
    let z := evaluate (program d) x.toBlocks₁₁ x.toBlocks₁₂ x.toBlocks₂₁ x.toBlocks₂₂
      y.toBlocks₁₁ y.toBlocks₁₂ y.toBlocks₂₁ y.toBlocks₂₂
    (z.1.submatrix e.symm e.symm,z.2)

theorem program_pair (d : ℕ) (A B : Tile k (2^d)) :
    program d A B = (product d A B,arithmetic d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : program (k := k) d = fun x y => (product d x y,arithmetic d) :=
      funext fun x => funext fun y => ih x y
    rw [program]
    simp only [h,evaluate_eq]
    rfl

theorem program_spec (d : ℕ) (A B : Tile k (2^d)) :
    (program d A B).1 = A * B ∧
    (program d A B).2 + 6 * (2^d)^2 = 7^(d+1) := by
  rw [program_pair]
  exact ⟨product_eq d A B,exact_cost d⟩

end TopComb.StrassenProduct
