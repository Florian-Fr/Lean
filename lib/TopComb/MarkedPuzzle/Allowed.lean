module

public import TopComb.PuzzleStability.Grid

/-!
# Restricting slides to permitted sites

The sites outside the permitted set remain frozen. Completeness of
the puzzle in a region means that any two placements agreeing on
the frozen sites are connected by legal slides in that region.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop} {S T : Set α}
    {f g : Fin n ↪ α} {a b c x : α}

/-- Slides whose two endpoints belong to the region. -/
def Within (E : α → α → Prop) (S : Set α) (u v : α) := E u v ∧ u ∈ S ∧ v ∈ S

/-- Every vacancy is in the region. -/
def Covered (S : Set α) (f : Fin n ↪ α) := ∀ z, Free f z → z ∈ S

/-- Keep the tiles outside the region in place. -/
def Fixed (S : Set α) (f g : Fin n ↪ α) := ∀ i, f i ∉ S → g i = f i

/-- Arbitrary rearrangements of the unfrozen tiles by slides. -/
def Flexible (E : α → α → Prop) (n : ℕ) (S : Set α) :=
  ∀ f g : Fin n ↪ α, Covered S f → Fixed S f g → Slide (Within E S) f g

omit [DecidableEq α] in
theorem Fixed.preserves (hf : Covered S f) (h : Fixed S f g) {i : Fin n} (hi : f i ∈ S) :
    g i ∈ S := by
  by_contra hn
  have hn' : ¬Free f (g i) := mt (hf _) hn
  unfold Free at hn'
  push Not at hn'
  obtain ⟨j,he⟩ := hn'
  have heq := h j (he.symm ▸ hn)
  have hj := g.injective (heq.trans he)
  subst j
  exact hn (he ▸ hi)

omit [DecidableEq α] in
theorem Fixed.covered (hf : Covered S f) (h : Fixed S f g) : Covered S g := by
  intro z hz
  by_contra hn
  apply hn (hf z _)
  intro i he
  exact hz i ((h i (he.symm ▸ hn)).trans he)

theorem frozen (h : Slide (Within E S) f g) (z : α) (hz : z ∉ S) (i : Fin n) :
    f i = z ↔ g i = z := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih hk => exact ih.trans hk
  | @step f a b he _ =>
    have ha : z ≠ a := by rintro rfl; exact hz he.2.1
    have hb : z ≠ b := by rintro rfl; exact hz he.2.2
    rw [flip_eq,swap_apply_eq_iff,swap_apply_of_ne_of_ne ha hb]

theorem fixes (h : Slide (Within E S) f g) : Fixed S f g :=
  fun i hi => (frozen h _ hi i).mp rfl

theorem stays (hf : Covered S f) (h : Slide (Within E S) f g) : Covered S g :=
  Fixed.covered hf (fixes h)

theorem weaken (hs : S ⊆ T) (h : Slide (Within E S) f g) : Slide (Within E T) f g := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | step he hf => exact .step ⟨he.1,hs he.2.1,hs he.2.2⟩ hf

theorem Flexible.exchange (h : Flexible E n S) (hf : Covered S f) (ha : a ∈ S) (hb : b ∈ S) :
    Slide (Within E S) f (flipAt a b f) := by
  apply h _ _ hf
  intro i hi
  exact swap_apply_of_ne_of_ne (by rintro e; exact hi (e.symm ▸ ha))
    (by rintro e; exact hi (e.symm ▸ hb))

end TopComb.MarkedPuzzle
