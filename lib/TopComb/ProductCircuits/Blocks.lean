module

public import TopComb.ProductCircuits.Circuit

/-!
# Circuit rules for operations on square blocks

The scalar gate rules give block operations with exact costs.
Selecting submatrices and joining quadrants are changes of wires.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.StrassenProduct
open scoped Classical


namespace TopComb.ProductCircuits

variable {k X : Type} [Field k] {R S T U : Set (X → k)} {a b n : ℕ}

/-- Multiplication on arbitrary matrices of source wires. -/
def Computes (k X : Type) [Field k] (n t : ℕ) : Prop :=
  ∀ (A B : X → Tile k n), Circuit (wires A ∪ wires B) (wires (A * B)) t

variable {A B C D : X → Tile k n} {t c d : ℕ}

theorem Circuit.plus (u : Circuit S (wires A) a) (v : Circuit S (wires B) b) :
    Circuit S (wires (A+B)) (a+b+n^2) := by
  refine (u.pair v).seq (gates _ ?_)
  intro i j
  exact Circuit.add (Set.mem_union_left _ (member A i j)) (Set.mem_union_right _ (member B i j))

theorem Circuit.minus (u : Circuit S (wires A) a) (v : Circuit S (wires B) b) :
    Circuit S (wires (A-B)) (a+b+n^2) := by
  refine (u.pair v).seq (gates _ ?_)
  intro i j
  exact Circuit.sub (Set.mem_union_left _ (member A i j)) (Set.mem_union_right _ (member B i j))

theorem Computes.multiply (h : Computes k X n t)
    (u : Circuit S (wires A) a) (v : Circuit S (wires B) b) :
    Circuit S (wires (A*B)) (a+b+t) :=
  (u.pair v).seq (h A B)

theorem Circuit.four (u : Circuit S (wires A) a) (v : Circuit S (wires B) b)
    (w : Circuit S (wires C) c) (z : Circuit S (wires D) d) :
    Circuit S (wires (fun x => fromBlocks (A x) (B x) (C x) (D x))) (a+b+(c+d)) := by
  refine ((u.pair v).pair (w.pair z)).keep ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  cases i with
  | inl i =>
    cases j with
    | inl j => exact Or.inl (Or.inl (member A i j))
    | inr j => exact Or.inl (Or.inr (member B i j))
  | inr i =>
    cases j with
    | inl j => exact Or.inr (Or.inl (member C i j))
    | inr j => exact Or.inr (Or.inr (member D i j))

theorem Circuit.slice {ι κ : Type} {M : X → Matrix ι ι k}
    (u : Circuit S (wires M) a) (f g : κ → ι) :
    Circuit S (wires (fun x => (M x).submatrix f g)) a := by
  refine u.keep ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact member M (f i) (g j)

theorem unit : Computes k X 1 1 := by
  intro A B
  have h := Circuit.mul (Set.mem_union_left (wires B) (member A 0 0))
    (Set.mem_union_right (wires A) (member B 0 0))
  refine h.keep ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  apply Set.mem_singleton_iff.mpr
  funext x
  simp [Fin.eq_zero i,Fin.eq_zero j,Matrix.mul_apply]

end TopComb.ProductCircuits
