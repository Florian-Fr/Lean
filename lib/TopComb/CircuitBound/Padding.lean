module

public import TopComb.ProductCircuits.Main

/-!
# Monotonicity of the minimum gate count

Precomposing all scalar wires specializes a circuit to any pair of
matrices depending on a common input. Specializing to zero-padded blocks
and retaining the top left block compares arbitrary square orders.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.StrassenProduct TopComb.ProductCircuits
open scoped Classical

namespace TopComb.CircuitBound

variable {k X Y : Type} [Field k] {a b c d : ℕ}

theorem specialize {S T : Set (X → k)} (h : Circuit S T c) (u : Y → X) :
    Circuit ((fun f => f ∘ u) '' S) ((fun f => f ∘ u) '' T) c := by
  induction h with
  | read h => exact .read (Set.image_mono h)
  | constant z =>
    rw [Set.image_singleton]
    exact .constant z
  | add hf hg =>
    rw [Set.image_singleton]
    exact .add (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg)
  | sub hf hg =>
    rw [Set.image_singleton]
    exact .sub (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg)
  | mul hf hg =>
    rw [Set.image_singleton]
    exact .mul (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg)
  | pair _ _ ih jh =>
    rw [Set.image_union]
    exact ih.pair jh
  | seq _ _ ih jh => exact ih.seq jh

theorem computes (h : Square k b c) : Computes k X b c := by
  intro A B
  let u := fun x => (A x,B x)
  have h' := specialize h u
  rw [Set.image_union] at h'
  refine (h'.more (Set.union_subset_union ?_ ?_)).keep ?_
  · rintro _ ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
    exact member A i j
  · rintro _ ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
    exact member B i j
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨_,⟨(i,j),rfl⟩,rfl⟩

variable (e : Fin a ⊕ Fin d ≃ Fin b)

/-- A single nonzero block, with indices transported along a bijection. -/
def pad (A : Tile k a) : Tile k b :=
  (fromBlocks A (0 : Matrix (Fin a) (Fin d) k) 0 (0 : Tile k d)).submatrix e.symm e.symm

theorem pad_read (A : X → Tile k a) :
    Circuit (wires A) (wires (fun x => pad e (A x))) 0 := by
  have h : Circuit (wires A) (wires A) 0 := .read Set.Subset.rfl
  refine (h.pair (.constant 0)).keep ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change (fun x => fromBlocks (A x) (0 : Matrix (Fin a) (Fin d) k) 0
    (0 : Tile k d) (e.symm i) (e.symm j)) ∈ _
  cases e.symm i with
  | inl p =>
    cases e.symm j with
    | inl q => exact Or.inl (member A p q)
    | inr => exact Or.inr rfl
  | inr => cases e.symm j <;> exact Or.inr rfl

theorem pad_prod (A B : Tile k a) (i j : Fin a) :
    (pad e A * pad e B) (e (Sum.inl i)) (e (Sum.inl j)) = (A * B) i j := by
  simp [pad,submatrix_mul_equiv,fromBlocks_multiply]

theorem restrict (h : Square k b c) (e : Fin a ⊕ Fin d ≃ Fin b) : Square k a c := by
  let A : Tile k a × Tile k a → Tile k a := Prod.fst
  let B : Tile k a × Tile k a → Tile k a := Prod.snd
  have g := (pad_read e A).more (Set.subset_union_left (t := wires B))
  have f := (pad_read e B).more (Set.subset_union_right (s := wires A))
  have z := (g.pair f).seq (computes h (fun x => pad e (A x)) (fun x => pad e (B x)))
  rw [Nat.zero_add] at z
  refine z.keep ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨(e (Sum.inl i),e (Sum.inl j)),funext fun x => pad_prod e (A x) (B x) i j⟩

theorem monotone (k : Type) [Field k] {a b : ℕ} (h : a ≤ b) : price k a ≤ price k b := by
  let e : Fin a ⊕ Fin (b-a) ≃ Fin b := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega)
  exact least k a _ (restrict (spec_at k b) e)

end TopComb.CircuitBound
