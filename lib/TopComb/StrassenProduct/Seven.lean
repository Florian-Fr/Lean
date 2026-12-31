module

public import TopComb.FastReduction.Tower

/-!
# Strassen multiplication for dyadic tiles

The seven-product identity is valid over arbitrary fields. Splitting a
power-of-two index set into halves gives the recursive multiplication,
with a count of all scalar additions, subtractions and multiplications.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.StrassenProduct

open Matrix

variable {k : Type} [Field k] {n : ℕ}

/-- Square tile. -/
abbrev Tile (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

/-- One recursive substitution of Strassen's seven products. -/
def block (f : Tile k n → Tile k n → Tile k n)
    (A B C D E F G H : Tile k n) :=
  let p := f (A+D) (E+H)
  let q := f (C+D) E
  let r := f A (F-H)
  let s := f D (G-E)
  let t := f (A+B) H
  let u := f (C-A) (E+F)
  let v := f (B-D) (G+H)
  fromBlocks (p+s-t+v) (r+t) (q+s) (p-q+r+u)

/-- The seven-product identity in block form. -/
theorem identity (A B C D E F G H : Tile k n) :
    block (· * ·) A B C D E F G H = fromBlocks A B C D * fromBlocks E F G H := by
  rw [fromBlocks_multiply]
  unfold block
  simp only [fromBlocks_inj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  exact ⟨by abel,by abel,by abel,by abel⟩

/-- Split the index type into two equal halves. -/
def halves (d : ℕ) : (Fin (2^d) ⊕ Fin (2^d)) ≃ Fin (2^(d+1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ,mul_two]))

/-- The complete dyadic multiplication. -/
def product : (d : ℕ) → Tile k (2^d) → Tile k (2^d) → Tile k (2^d)
  | 0, A, B => Matrix.of fun _ _ => A 0 0 * B 0 0
  | d+1, A, B =>
    let e := halves d
    let x := A.submatrix e e
    let y := B.submatrix e e
    (block (product d) x.toBlocks₁₁ x.toBlocks₁₂ x.toBlocks₂₁ x.toBlocks₂₂
      y.toBlocks₁₁ y.toBlocks₁₂ y.toBlocks₂₁ y.toBlocks₂₂).submatrix e.symm e.symm

theorem product_eq (d : ℕ) (A B : Tile k (2^d)) : product d A B = A * B := by
  induction d with
  | zero =>
    ext i j
    have hi : i = 0 := Fin.eq_zero _
    have hj : j = 0 := Fin.eq_zero _
    simp [hi,hj,product,Matrix.mul_apply]
  | succ d ih =>
    have he : product (k := k) d = (· * ·) := funext fun A => funext fun B => ih A B
    rw [product]
    simp only [he,identity,fromBlocks_toBlocks,submatrix_mul_equiv,submatrix_submatrix]
    ext i j
    simp

/-- Ten input and eight output additions or subtractions per block. -/
def arithmetic : ℕ → ℕ
  | 0 => 1
  | d+1 => 7 * arithmetic d + 18 * (2^d)^2

theorem exact_cost (d : ℕ) : arithmetic d + 6 * (2^d)^2 = 7^(d+1) := by
  induction d with
  | zero => norm_num [arithmetic]
  | succ d ih =>
    rw [arithmetic,pow_succ 2,pow_succ 7 (d+1),← ih]
    ring

end TopComb.StrassenProduct
