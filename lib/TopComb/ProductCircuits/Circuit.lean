module

public import TopComb.StrassenProduct.Seven

/-!
# Arithmetic circuits with shared wires

Each wire denotes a function of all the inputs. A single gate produces
one function by a field operation. A wire can feed many subsequent
gates, including several parallel branches. The set of possible inputs
has no effect on the number of gates.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.StrassenProduct
open scoped Classical


namespace TopComb.ProductCircuits

/-- A circuit from a set of input wires to a set of output wires.
Reading, copying, omitting wires and introducing constants are free.
Every arithmetic constructor consumes one gate. -/
inductive Circuit {k X : Type} [Field k] : Set (X → k) → Set (X → k) → ℕ → Prop
  | read {S T : Set (X → k)} (h : T ⊆ S) : Circuit S T 0
  | constant {S : Set (X → k)} (c : k) : Circuit S {fun _ => c} 0
  | add {S : Set (X → k)} {f g : X → k} (u : f ∈ S) (v : g ∈ S) :
      Circuit S {f + g} 1
  | sub {S : Set (X → k)} {f g : X → k} (u : f ∈ S) (v : g ∈ S) :
      Circuit S {f - g} 1
  | mul {S : Set (X → k)} {f g : X → k} (u : f ∈ S) (v : g ∈ S) :
      Circuit S {f * g} 1
  | pair {S T U : Set (X → k)} {a b : ℕ} (left : Circuit S T a) (right : Circuit S U b) :
      Circuit S (T ∪ U) (a+b)
  | seq {S T U : Set (X → k)} {a b : ℕ} (first : Circuit S T a) (next : Circuit T U b) :
      Circuit S U (a+b)

variable {k X : Type} [Field k] {R S T U : Set (X → k)} {a b n : ℕ}

theorem Circuit.keep (h : Circuit S T a) (u : U ⊆ T) : Circuit S U a :=
  by simpa only [Nat.add_zero] using h.seq (.read u)

theorem Circuit.more (h : Circuit S T a) (u : S ⊆ R) : Circuit R T a :=
  by simpa only [Nat.zero_add] using (Circuit.read u).seq h

/-- Parallel composition of one gate for each element of a finite index set. -/
theorem Circuit.family {ι : Type} (f : ι → X → k)
    (op : ∀ i, Circuit S {f i} 1) (s : Finset ι) :
    Circuit S (f '' (s : Set ι)) s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty,Set.image_empty,Finset.card_empty]
    exact .read (Set.empty_subset _)
  | @insert i s hi ih =>
    rw [Finset.coe_insert,Set.image_insert_eq,Finset.card_insert_of_notMem hi]
    simpa only [Set.singleton_union,Nat.add_comm 1] using (op i).pair ih

/-- All entries of a matrix as functions of the same input. -/
def wires {ι : Type} (A : X → Matrix ι ι k) : Set (X → k) :=
  Set.range (fun p : ι × ι => fun x => A x p.1 p.2)

omit [Field k] in
theorem member {ι : Type} (A : X → Matrix ι ι k) (i j : ι) :
    (fun x => A x i j) ∈ wires A := ⟨(i,j),rfl⟩

theorem gates (A : X → Tile k n) (h : ∀ i j, Circuit S {fun x => A x i j} 1) :
    Circuit S (wires A) (n^2) := by
  simpa only [wires,Finset.coe_univ,Set.image_univ,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,pow_two] using Circuit.family
      (fun p : Fin n × Fin n => fun x => A x p.1 p.2) (fun p => h p.1 p.2) Finset.univ

end TopComb.ProductCircuits
