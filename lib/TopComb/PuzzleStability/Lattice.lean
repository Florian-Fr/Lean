module

public import TopComb.PuzzleStability.Grid
public import TopComb.PuzzleStability.Segment

/-!
# Grid sites as placements

The coordinate of a site is the center of the unit interval with
integral endpoints. A unit separation is equivalent to strict
order of the corresponding indices.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

/-- Center coordinate at an integer index. -/
def center (i : Fin w) := -(i.val:ℝ) - 1/2

theorem center_inside (i : Fin w) : Inside w (center i) := by
  have he : (i.val:ℝ) + 1 ≤ w := by exact_mod_cast i.isLt
  unfold Inside center
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem center_step {i j : Fin w} : 1 ≤ center i - center j ↔ i < j := by
  have he : i < j ↔ (i.val:ℝ) + 1 ≤ j.val := by
    change i.val + 1 ≤ j.val ↔ _
    exact_mod_cast Iff.rfl
  rw [he,center,center]
  constructor <;> intro h <;> linarith

/-- The pair of center coordinates. -/
def location (x : Site w h) := (center x.1,center x.2)

theorem location_gap {x y : Site w h} (hxy : x ≠ y) :
    1 ≤ gap (location x) (location y) := by
  rw [gap_iff]
  simp only [location,center_step]
  by_contra! hu
  exact hxy (Prod.ext (le_antisymm hu.2.1 hu.1) (le_antisymm hu.2.2.2 hu.2.2.1))

/-- Place a tile at the center of its site. -/
def place (f : Fin n ↪ Site w h) : Squares n w h :=
  ⟨location ∘ f,fun _ => ⟨center_inside _,center_inside _⟩,
    fun _ _ hij => location_gap (f.injective.ne hij)⟩

theorem Agrees.symm {x y a b : ℝ × ℝ} (h : Agrees x y a b) : Agrees y x b a := by
  unfold Agrees at *
  tauto

theorem stays {a b y : Site w h} (e : Adj a b) (ha : y ≠ a) (hb : y ≠ b) :
    Agrees (location a) (location y) (location b) (location y) := by
  simp only [Agrees,location,center_step]
  rcases e with ⟨hm,he⟩ | ⟨he,hm⟩
  · by_cases h : y.2 = a.2
    · have h₁ : y.1 ≠ a.1 := fun k => ha (Prod.ext k h)
      have h₂ : y.1 ≠ b.1 := fun k => hb (Prod.ext k (h.trans he))
      unfold Next at hm
      omega
    rw [← he]
    rcases lt_or_gt_of_ne h with h|h
    · exact .inr (.inr (.inr ⟨h,h⟩))
    exact .inr (.inr (.inl ⟨h,h⟩))
  by_cases h : y.1 = a.1
  · have h₁ : y.2 ≠ a.2 := fun k => ha (Prod.ext h k)
    have h₂ : y.2 ≠ b.2 := fun k => hb (Prod.ext (h.trans he) k)
    unfold Next at hm
    omega
  rw [← he]
  rcases lt_or_gt_of_ne h with h|h
  · exact .inr (.inl ⟨h,h⟩)
  exact .inl ⟨h,h⟩

theorem agrees_swap {a b : Site w h} (he : Adj a b)
    {x y : Site w h} (hne : x ≠ y) (hx : x ≠ a ∧ y ≠ a ∨ x ≠ b ∧ y ≠ b) :
    Agrees (location x) (location y) (location (swap a b x)) (location (swap a b y)) := by
  have eh : Adj b a := he.imp (fun t => ⟨t.1.symm,t.2.symm⟩) (fun t => ⟨t.1.symm,t.2.symm⟩)
  by_cases hx₁ : x = a
  · subst x
    have hy : y ≠ b := (hx.resolve_left (fun h => h.1 rfl)).2
    rw [swap_apply_left,swap_apply_of_ne_of_ne hne.symm hy]
    exact stays he hne.symm hy
  by_cases hx₂ : x = b
  · subst x
    have hy : y ≠ a := (hx.resolve_right (fun h => h.1 rfl)).2
    rw [swap_apply_right,swap_apply_of_ne_of_ne hy hne.symm]
    exact stays eh hne.symm hy
  rw [swap_apply_of_ne_of_ne hx₁ hx₂]
  by_cases hy₁ : y = a
  · subst y
    rw [swap_apply_left]
    exact (stays he hx₁ hx₂).symm
  by_cases hy₂ : y = b
  · subst y
    rw [swap_apply_right]
    exact (stays eh hx₂ hx₁).symm
  rw [swap_apply_of_ne_of_ne hy₁ hy₂]
  simpa only [Agrees,and_self] using gap_iff.mp (location_gap hne)
theorem realize {f g : Fin n ↪ Site w h} (p : Slide Adj f g) : Joined (place f) (place g) := by
  induction p with
  | refl => exact Joined.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @step f a b he hf =>
    apply straight
    intro i j hij
    apply agrees_swap he (f.injective.ne hij)
    exact hf.imp (fun h => ⟨h i,h j⟩) (fun h => ⟨h i,h j⟩)

end TopComb.PuzzleStability
