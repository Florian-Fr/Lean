module

public import TopComb.Kneser.Family
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Equitable s-disjoint colorability defect

R. Abyazi Sani and M. Alishahi, *A new lower bound for the chromatic number of
general Kneser hypergraphs*, arXiv:1704.07052. A hypergraph is represented by
a set of nonempty finite subsets of its vertex type. Tuples allow repetitions.
-/

@[expose] public section

namespace TopComb.EquitableKneser

open Finset

variable {α β ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

/-- The sets have sizes differing by at most one. -/
def Balanced (A : ι → Finset α) : Prop := ∀ i j, #(A i) ≤ #(A j) + 1

/-- A vertex belongs to at most its prescribed number of sets, counting repetitions. -/
def Admissible (s : α → ℕ) (A : ι → Finset α) : Prop :=
  ∀ x, #{i | x ∈ A i} ≤ s x

/-- A coloring of the Kneser multihypergraph with no monochromatic edge. -/
def Proper (r : ℕ) (s : α → ℕ) (F : Set (Finset α)) (c : Finset α → β) : Prop :=
  ∀ A : Fin r → Finset α, (∀ i, A i ∈ F) → Admissible s A → ∃ i j, c (A i) ≠ c (A j)

/-- A proper coloring by natural numbers strictly below `k`. -/
def Colorable (r k : ℕ) (s : α → ℕ) (F : Set (Finset α)) : Prop :=
  ∃ c : Finset α → ℕ, (∀ E ∈ F, c E < k) ∧ Proper r s F c

/-- The chromatic number for uniformity `r` and multiplicities `s`. -/
noncomputable def chromatic (r : ℕ) (s : α → ℕ) (F : Set (Finset α)) : ℕ :=
  sInf {k | Colorable r k s F}

variable {s : α → ℕ} {A B : ι → Finset α}

theorem Admissible.mono (h : Admissible s A) (hBA : ∀ i, B i ⊆ A i) : Admissible s B :=
  fun x => (card_le_card (fun i hi => mem_filter.mpr
    ⟨mem_univ _,hBA i (mem_filter.mp hi).2⟩)).trans (h x)

theorem Admissible.reindex (h : Admissible s A) (e : κ ≃ ι) :
    Admissible s (fun k => A (e k)) := by
  intro x
  have hx := h x
  rw [card_filter] at hx ⊢
  exact (Equiv.sum_comp e (fun i => if x ∈ A i then (1 : ℕ) else 0)).le.trans hx

theorem admissible_one : Admissible (fun _ => 1) A ↔
    ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
  constructor
  · intro h i j hij
    exact disjoint_left.mpr fun x hx hy => hij
      (card_le_one_iff.mp (h x) (mem_filter.mpr ⟨mem_univ _, hx⟩)
        (mem_filter.mpr ⟨mem_univ _, hy⟩))
  · intro h x
    refine card_le_one_iff.mpr fun {i j} hi hj => ?_
    by_contra hne
    exact disjoint_left.mp (h i j hne) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem chromatic_one (r : ℕ) (F : Set (Finset α)) :
    chromatic r (fun _ => 1) F = familyChromatic r F := by
  simp only [chromatic, Colorable, Proper, admissible_one, familyChromatic, FamilyColorable]

variable [Fintype α]

theorem Admissible.sum_card (h : Admissible s A) :
    (∑ i, #(A i)) ≤ ∑ x, s x := by
  have hsum : (∑ i, #(A i)) = ∑ x, #{i | x ∈ A i} := by
    simp_rw [card_filter]
    rw [sum_comm (s := (univ : Finset α))]
    simp
  rw [hsum]
  exact sum_le_sum fun x _ => h x

/-- The admissible equitable tuples of independent sets. -/
def Avoids (s : α → ℕ) (F : Set (Finset α)) (A : ι → Finset α) : Prop :=
  Admissible s A ∧ Balanced A ∧ ∀ i, ∀ E ∈ F, ¬ E ⊆ A i

/-- Maximum total cardinality of an equitable admissible tuple avoiding all edges. -/
noncomputable def covered (r : ℕ) (s : α → ℕ) (F : Set (Finset α)) : ℕ := by
  classical
  exact (univ.filter (Avoids (ι := Fin r) s F)).sup fun A => ∑ i, #(A i)

/-- The equitable colorability defect with multiplicities. -/
noncomputable def defect (r : ℕ) (s : α → ℕ) (F : Set (Finset α)) : ℕ :=
  (∑ x, s x) - covered r s F

variable {r : ℕ} {F : Set (Finset α)}

theorem Avoids.le {A : Fin r → Finset α} (h : Avoids s F A) :
    (∑ i, #(A i)) ≤ covered r s F := by
  classical
  exact le_sup (f := fun A : Fin r → Finset α => ∑ i, #(A i))
    (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem maximal (r : ℕ) (s : α → ℕ) (hF : ∅ ∉ F) :
    ∃ A : Fin r → Finset α, Avoids s F A ∧ (∑ i, #(A i)) = covered r s F := by
  classical
  have h0 : Avoids (ι := Fin r) s F (fun _ => ∅) := by
    refine ⟨fun _ => by simp, fun _ _ => by simp, fun _ E he hs => ?_⟩
    exact hF (subset_empty.mp hs ▸ he)
  obtain ⟨A,ha,he⟩ := exists_mem_eq_sup (univ.filter (Avoids (ι := Fin r) s F))
    ⟨fun _ => ∅, mem_filter.mpr ⟨mem_univ _, h0⟩⟩ (fun A => ∑ i, #(A i))
  exact ⟨A, (mem_filter.mp ha).2,he.symm⟩

end TopComb.EquitableKneser
