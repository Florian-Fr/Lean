module

public import TopComb.PuzzleStability.Tangent
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Free and rightmost labels

The labels outside the marked list form a finite index set of
size n minus m. Forgetting the marked points has a continuous
section placing them on a common vertical line.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

variable {m : ℕ} (l : Fin m ↪ Fin n)

open scoped Classical

/-- An enumeration of the unmarked labels. -/
def remainder : Fin (n-m) ≃ ↥((Set.range l)ᶜ : Set (Fin n)) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_compl_set,Fintype.card_fin,Fintype.card_range l,
      Fintype.card_fin])).symm

/-- Projection forgetting the rightmost list. -/
def forget : C(MarkedPoints l,Points (n-m)) where
  toFun p := ⟨fun i => p.val.val (remainder l i).val,
    p.val.property.comp (Subtype.val_injective.comp (remainder l).injective)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (remainder l i).val).comp
      (continuous_subtype_val.comp (continuous_subtype_val (p := Rightmost l ∘ Subtype.val)))

/-- A line strictly to the right of all free points. -/
def rightLine (p : Points n) := 1 + ∑ i, (p.val i).1 ^ 2

theorem line_above (p : Points n) (i : Fin n) : (p.val i).1 < rightLine p := by
  have hu : (p.val i).1 ^ 2 ≤ ∑ j, (p.val j).1 ^ 2 :=
    Finset.single_le_sum (f := fun j => (p.val j).1 ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ _)
  unfold rightLine
  nlinarith [sq_nonneg ((p.val i).1 - 1/2)]

/-- Reinsert the marked points on the chosen line at descending integral heights. -/
def extend (p : Points (n-m)) (x : Fin n) : ℝ × ℝ :=
  if hx : x ∈ Set.range l then (rightLine p,-((Classical.choose hx).val:ℝ))
  else p.val ((remainder l).symm ⟨x,hx⟩)

theorem extend_mark (p : Points (n-m)) (i : Fin m) :
    extend l p (l i) = (rightLine p,-(i.val:ℝ)) := by
  have hi : l i ∈ Set.range l := ⟨i,rfl⟩
  rw [extend,dite_eq_left hi,l.injective (Classical.choose_spec hi)]

theorem extend_free (p : Points (n-m)) (i : Fin (n-m)) :
    extend l p (remainder l i).val = p.val i := by
  rw [extend,dite_eq_right (remainder l i).property]
  simp

theorem labels (x : Fin n) :
    (∃ i, x = l i) ∨ (∃ j, x = (remainder l j).val) := by
  by_cases hx : x ∈ Set.range l
  · exact .inl (by obtain ⟨i,rfl⟩ := hx; exact ⟨i,rfl⟩)
  exact .inr ⟨(remainder l).symm ⟨x,hx⟩,by simp⟩

theorem extend_injective (p : Points (n-m)) : Function.Injective (extend l p) := by
  intro x y hxy
  rcases labels l x with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases labels l y with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [extend_mark,extend_mark] at hxy
    exact congrArg l (Fin.ext (by exact_mod_cast neg_injective (Prod.mk.inj hxy).2))
  · rw [extend_mark,extend_free] at hxy
    exact absurd (congrArg Prod.fst hxy).symm (line_above p j).ne
  · rw [extend_free,extend_mark] at hxy
    exact absurd (congrArg Prod.fst hxy) (line_above p i).ne
  rw [extend_free,extend_free] at hxy
  rw [p.property hxy]

end TopComb.PuzzleStability
