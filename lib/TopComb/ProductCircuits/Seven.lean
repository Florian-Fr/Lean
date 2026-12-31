module

public import TopComb.ProductCircuits.Share

/-!
# A circuit for dyadic multiplication

Use the seven-product identity at each recursive step. The two stages
share wires and the arithmetic cost matches the block program.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.StrassenProduct
open scoped Classical


namespace TopComb.ProductCircuits

variable {k X : Type} [Field k] {R S T U : Set (X → k)} {a b n : ℕ}

variable {t : ℕ} {A B C D E F G H : X → Tile k n}

theorem combine (ih : Computes k X n t)
    (a : Circuit S (wires A) 0) (b : Circuit S (wires B) 0)
    (c : Circuit S (wires C) 0) (d : Circuit S (wires D) 0)
    (e : Circuit S (wires E) 0) (f : Circuit S (wires F) 0)
    (g : Circuit S (wires G) 0) (h : Circuit S (wires H) 0) :
    Circuit S (wires (fun x =>
      block (· * ·) (A x) (B x) (C x) (D x) (E x) (F x) (G x) (H x))) (7*t+18*n^2) := by
  rw [show 7*t+18*n^2 = 7*t+10*n^2+8*n^2 by ring]
  exact (prepare ih a b c d e f g h).seq
    (assemble ((A+D)*(E+H)) ((C+D)*E) (A*(F-H)) (D*(G-E)) ((A+B)*H)
      ((C-A)*(E+F)) ((B-D)*(G+H)))

theorem split (d : ℕ) (ih : Computes k X (2^d) (arithmetic d)) :
    Computes k X (2^(d+1)) (arithmetic (d+1)) := by
  intro M N
  let e := halves d
  let L := fun i : Fin (2^d) => e (Sum.inl i)
  let R := fun i : Fin (2^d) => e (Sum.inr i)
  have m : Circuit (wires M ∪ wires N) (wires M) 0 := .read Set.subset_union_left
  have n : Circuit (wires M ∪ wires N) (wires N) 0 := .read Set.subset_union_right
  have h := combine ih (m.slice L L) (m.slice L R) (m.slice R L) (m.slice R R)
    (n.slice L L) (n.slice L R) (n.slice R L) (n.slice R R)
  rw [arithmetic]
  refine (h.slice e.symm e.symm).keep ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  refine ⟨(i,j),?_⟩
  funext x
  let A := (M x).submatrix e e
  let B := (N x).submatrix e e
  change (block (· * ·) A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
    B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂).submatrix e.symm e.symm i j =
      (M x * N x) i j
  rw [identity,fromBlocks_toBlocks,fromBlocks_toBlocks]
  simp [A,B,submatrix_mul_equiv]

theorem seven (d : ℕ) : Computes k X (2^d) (arithmetic d) := by
  induction d with
  | zero => exact unit
  | succ d ih => exact split d ih

end TopComb.ProductCircuits
