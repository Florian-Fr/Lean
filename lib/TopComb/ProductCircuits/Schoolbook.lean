module

public import TopComb.ProductCircuits.Seven

/-!
# Existence at arbitrary square orders

An entrywise computation suffices to define a minimum at every size,
including zero. The sharper dyadic bound uses the shared recursion.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.StrassenProduct
open scoped Classical


namespace TopComb.ProductCircuits

variable {k X : Type} [Field k] {R S T U : Set (X → k)} {a b n : ℕ}

variable {ι : Type} {t : ℕ}

/-- Juxtapose a family of circuits of equal size. -/
theorem together (f : ι → X → k) (op : ∀ i, Circuit S {f i} t) (s : Finset ι) :
    Circuit S (f '' (s : Set ι)) (t*s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty,Set.image_empty,Finset.card_empty,mul_zero]
    exact .read (Set.empty_subset _)
  | @insert i s hi ih =>
    rw [Finset.coe_insert,Set.image_insert_eq,Finset.card_insert_of_notMem hi,Nat.mul_succ,
      Nat.add_comm]
    simpa only [Set.singleton_union] using (op i).pair ih

/-- Sum a family of products with a zero initial accumulator. -/
theorem dot (f g : ι → X → k) (hf : ∀ i, f i ∈ S) (hg : ∀ i, g i ∈ S)
    (s : Finset ι) : Circuit S {∑ i ∈ s, f i * g i} (2*s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,mul_zero]
    exact .constant 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,show 2*(s.card+1) = 1+2*s.card+1
      by omega]
    refine ((Circuit.mul (hf i) (hg i)).pair ih).seq ?_
    exact Circuit.add (Or.inl rfl) (Or.inr rfl)

theorem entry (A B : X → Tile k n) (i j : Fin n) :
    Circuit (wires A ∪ wires B) {fun x => (A x * B x) i j} (2*n) := by
  have h := dot (fun l x => A x i l) (fun l x => B x l j)
    (fun l => Set.mem_union_left (wires B) (member A i l))
    (fun l => Set.mem_union_right (wires A) (member B l j)) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at h
  refine h.keep ?_
  apply Set.singleton_subset_iff.mpr
  apply Set.mem_singleton_iff.mpr
  funext x
  simp [Matrix.mul_apply]

theorem schoolbook : Computes k X n (2*n*n^2) := by
  intro A B
  have h := together (fun p : Fin n × Fin n => fun x => (A x * B x) p.1 p.2)
    (fun p => entry A B p.1 p.2) Finset.univ
  rw [Finset.coe_univ,Set.image_univ,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at h
  rw [pow_two]
  exact h

end TopComb.ProductCircuits
