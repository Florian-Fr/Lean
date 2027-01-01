module

public import TopComb.PresentationReduction.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Fintype.Sort

/-!
# Splitting an ordered column set

The recursion works with indices of cardinality at most a power of two.
Cutting at half this capacity gives two smaller problems. No numerical
padding or extension of the reduction to the padded indices is needed.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TopComb.PresentationReduction

variable (κ : Type*) [LinearOrder κ] [Fintype κ] (b : ℕ)

/-- The position of an index in increasing order, starting at zero. -/
def rank (j : κ) : Fin (Fintype.card κ) := (monoEquivOfFin κ rfl).symm j

/-- Indices in the first interval, of capacity b. -/
abbrev L := {j : κ // (rank κ j).val < b}
/-- Indices after the first interval. -/
abbrev R := {j : κ // ¬ (rank κ j).val < b}

/-- Identify the two consecutive intervals with the original ordered indices. -/
def cut : L κ b ⊕ R κ b ≃ κ :=
  Equiv.sumCompl (fun j => (rank κ j).val < b)

theorem before (i : L κ b) (j : R κ b) : i.val < j.val := by
  apply (monoEquivOfFin κ rfl).symm.lt_iff_lt.mp
  change (rank κ i.val).val < (rank κ j.val).val
  exact lt_of_lt_of_le i.property (le_of_not_gt j.property)

theorem left_le : Fintype.card (L κ b) ≤ b := by
  let f : L κ b → Fin b := fun j => ⟨_,j.property⟩
  have h : Function.Injective f := by
    intro i j he
    have hv := congrArg Fin.val he
    exact Subtype.ext ((monoEquivOfFin κ rfl).symm.injective (Fin.ext hv))
  simpa using Fintype.card_le_of_injective f h

theorem right_le (h : Fintype.card κ ≤ b+b) : Fintype.card (R κ b) ≤ b := by
  let f : R κ b → Fin b := fun j => ⟨(rank κ j.val).val-b,by
    have hj := (rank κ j.val).isLt
    omega⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply (monoEquivOfFin κ rfl).symm.injective
    apply Fin.ext
    have hi := i.property
    have hj := j.property
    change (rank κ i.val).val = (rank κ j.val).val
    have hv : (rank κ i.val).val-b = (rank κ j.val).val-b := congrArg Fin.val he
    omega
  simpa using Fintype.card_le_of_injective f hf

variable {κ b} {K : Type*} [Field K]

/-- Assemble four blocks on the original indices. -/
def pack (A : Matrix (L κ b) (L κ b) K) (B : Matrix (L κ b) (R κ b) K)
    (C : Matrix (R κ b) (L κ b) K) (D : Matrix (R κ b) (R κ b) K) : Matrix κ κ K :=
  (fromBlocks A B C D).submatrix (cut κ b).symm (cut κ b).symm

omit [Field K] in
@[simp] theorem pack_cut (A : Matrix (L κ b) (L κ b) K) (B : Matrix (L κ b) (R κ b) K)
    (C : Matrix (R κ b) (L κ b) K) (D : Matrix (R κ b) (R κ b) K) :
    (pack A B C D).submatrix (cut κ b) (cut κ b) = fromBlocks A B C D := by
  ext i j
  simp [pack]

theorem pack_diag (A : Matrix (L κ b) (L κ b) K) (B : Matrix (L κ b) (R κ b) K)
    (D : Matrix (R κ b) (R κ b) K) (ha : ∀ i, A i i = 1) (hd : ∀ i, D i i = 1) :
    ∀ i, pack A B 0 D i i = 1 := by
  intro i
  obtain ⟨i,rfl⟩ := (cut κ b).surjective i
  cases i <;> simp [pack,ha,hd]

theorem pack_upper (A : Matrix (L κ b) (L κ b) K) (B : Matrix (L κ b) (R κ b) K)
    (D : Matrix (R κ b) (R κ b) K) (ha : ∀ i j, j < i → A i j = 0)
    (hd : ∀ i j, j < i → D i j = 0) :
    ∀ i j, j < i → pack A B 0 D i j = 0 := by
  intro i j h
  obtain ⟨i,rfl⟩ := (cut κ b).surjective i
  obtain ⟨j,rfl⟩ := (cut κ b).surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [pack]
  · exact ha i j h
  · exact ((before κ b i j).asymm h).elim
  · exact hd i j h

end TopComb.PresentationReduction
