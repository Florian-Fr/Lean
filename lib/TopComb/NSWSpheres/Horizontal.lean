module

public import TopComb.NSWSpheres.Sheets

/-!
# The two facets incident to a ridge without an apex

Every grid ridge has two potential completions, one on either side.
An outside cell contributes the closing apex. An active cell contributes
its slab apex. A flat cell contributes its own missing endpoint.
The ridge occurs exactly when these two completions differ.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres
open Tile

variable {d : ℕ} {x y z : Cell d} {i j r : Fin d} {n k l : ℤ} {a b t : Bool}
    {c : Cell d → Prop} {F G R : Finset (V d)}

/-- Incident panel. -/
def Incident (n : ℤ) (c : Cell d → Prop) (R F : Finset (V d)) := Panel n c F ∧ R ⊆ F

/-- Precisely two incident panels. -/
def Double (n : ℤ) (c : Cell d → Prop) (R : Finset (V d)) :=
  ∃ A B, A ≠ B ∧ ∀ F, Incident n c R F ↔ F = A ∨ F = B

/-- The label contributed by a cell to each ridge, unless the cell is flat. -/
def Label (n : ℤ) (c : Cell d → Prop) (x : Cell d) (k : ℤ) :=
  if k = -1 then ¬ Inside n x else Active n c k x

theorem Label.unique (h : Label n c x k) (g : Label n c x l) : k = l := by
  unfold Label at h g
  split at h <;> split at g
  · omega
  · exact (h ⟨_, g.toBlock⟩).elim
  · exact (g ⟨_, h.toBlock⟩).elim
  exact h.toBlock.unique g.toBlock

theorem Label.not_flat (h : Label n c x k) : ¬ Flat n c x := by
  unfold Label at h
  split at h
  · rintro ⟨u, hu, _⟩; exact h ⟨u, hu⟩
  exact h.not_flat

theorem label_or_flat (n : ℤ) (c : Cell d → Prop) (x : Cell d) :
    (∃ k, Label n c x k) ∨ Flat n c x := by
  by_cases hx : Inside n x
  · obtain ⟨k, h⟩ := hx
    have hh : k ≠ -1 := by have := h.band.1; omega
    exact (h.active_or_flat c).imp_left fun g => ⟨k, by rwa [Label, ite_eq_right hh]⟩
  exact .inl ⟨-1, by simpa [Label]⟩

/-- The contribution to a given ridge. -/
def Contribution (n : ℤ) (c : Cell d → Prop) (R : Finset (V d)) (x : Cell d)
    (F : Finset (V d)) :=
  (Flat n c x ∧ F = cube x) ∨ ∃ k, Label n c x k ∧ F = insert (ap k) R

theorem contribution_unique (n : ℤ) (c : Cell d → Prop) (R : Finset (V d)) (x : Cell d) :
    ∃! F, Contribution n c R x F := by
  rcases label_or_flat n c x with ⟨k, h⟩ | h
  · refine ⟨_, .inr ⟨_, h, rfl⟩, ?_⟩
    rintro F (⟨g, _⟩ | ⟨l, g, rfl⟩)
    · exact (h.not_flat g).elim
    rw [g.unique h]
  refine ⟨_, .inl ⟨h, rfl⟩, ?_⟩
  rintro F (⟨_, rfl⟩ | ⟨l, g, rfl⟩)
  · rfl
  exact (g.not_flat h).elim

theorem cube_ne_shift (x : Cell d) (i : Fin d) (b : Bool) :
    cube x ≠ cube (shift x i b) := by
  intro he
  have h := congrFun (cube_eq he) i
  cases b <;> simp at h

theorem contribution_cube :
    Contribution n c (ridge x i b) y (cube z) ↔ Flat n c y ∧ cube z = cube y := by
  refine ⟨?_, Or.inl⟩
  rintro (h|⟨k, _, h⟩)
  · exact h
  exact (not_ap_cube (x := z) (k := k) (by rw [h]; exact mem_insert_self _ _)).elim

theorem contribution_apex :
    Contribution n c (ridge x i b) y (insert (ap k) (ridge x i b)) ↔ Label n c y k := by
  refine ⟨?_, fun g => .inr ⟨_, g, rfl⟩⟩
  rintro (⟨_, h⟩ | ⟨l, g, h⟩)
  · exact (not_ap_cube (x := y) (k := k) (by rw [← h]; exact mem_insert_self _ _)).elim
  have he : ap k ∈ insert (ap l) (ridge x i b) := by rw [← h]; exact mem_insert_self _ _
  obtain rfl : k = l := Sum.inl.inj ((mem_insert.mp he).resolve_right ap_not_ridge)
  exact g

theorem cube_incident :
    Incident n c (ridge x i b) (cube y) ↔ Flat n c y ∧ (y = x ∨ y = shift x i b) := by
  refine ⟨fun h => ⟨panel_cube.mp h.1, contains_ridge h.2⟩, ?_⟩
  rintro ⟨h, rfl|rfl⟩
  · exact ⟨.flat h, ridge_sub _ _ _⟩
  exact ⟨.flat h, ridge_sub_shift _ _ _⟩

theorem wall_incident :
    Incident n c (ridge x i b) (insert (ap k) (ridge x i b)) ↔
      (Label n c x k ∧ ¬ Label n c (shift x i b) k) ∨
      (Label n c (shift x i b) k ∧ ¬ Label n c x k) := by
  rw [Incident, panel_wall, and_iff_left (subset_insert _ _)]
  unfold Label Region
  by_cases hk : k = -1 <;> simp only [hk, ↓reduceIte]; tauto

theorem horizontal_iff :
    Incident n c (ridge x i b) F ↔
      (Contribution n c (ridge x i b) x F ∧ ¬ Contribution n c (ridge x i b) (shift x i b) F) ∨
      (Contribution n c (ridge x i b) (shift x i b) F ∧ ¬ Contribution n c (ridge x i b) x F) := by
  constructor
  · rintro ⟨hf, hr⟩
    cases hf with
    | @flat y hy =>
      rw [contribution_cube, contribution_cube]
      rcases contains_ridge hr with h|h
      · subst y; exact .inl ⟨⟨hy, rfl⟩, fun g => cube_ne_shift _ _ _ g.2⟩
      · subst y; exact .inr ⟨⟨hy, rfl⟩, fun g => cube_ne_shift _ _ _ g.2.symm⟩
    | @wall y j a l hy hz =>
      have hs : ridge x i b ⊆ ridge y j a := by
        intro u hu
        exact (mem_insert.mp (hr hu)).resolve_left
          (fun h => ap_not_ridge (h ▸ hu))
      have he := eq_of_subset_of_card_le hs (by rw [ridge_size, ridge_size])
      have hinc : Incident n c (ridge x i b) (insert (ap l) (ridge x i b)) := by
        rw [he]; exact ⟨.wall hy hz, subset_insert _ _⟩
      rw [← he, contribution_apex, contribution_apex]
      exact wall_incident.mp hinc
  rintro (⟨⟨h, rfl⟩ | ⟨k, h, rfl⟩, g⟩ | ⟨⟨h, rfl⟩ | ⟨k, h, rfl⟩, g⟩)
  · exact ⟨.flat h, ridge_sub _ _ _⟩
  · exact wall_incident.mpr (.inl ⟨h, mt contribution_apex.mpr g⟩)
  · exact ⟨.flat h, ridge_sub_shift _ _ _⟩
  exact wall_incident.mpr (.inr ⟨h, mt contribution_apex.mpr g⟩)

theorem horizontal (h : Incident n c (ridge x i b) F) : Double n c (ridge x i b) := by
  obtain ⟨A, ha, hu⟩ := contribution_unique n c (ridge x i b) x
  obtain ⟨B, hb, hv⟩ := contribution_unique n c (ridge x i b) (shift x i b)
  have h₁ (G) : Contribution n c (ridge x i b) x G ↔ G = A :=
    ⟨hu _, fun h => h.symm ▸ ha⟩
  have h₂ (G) : Contribution n c (ridge x i b) (shift x i b) G ↔ G = B :=
    ⟨hv _, fun h => h.symm ▸ hb⟩
  have he : A ≠ B := by
    rw [horizontal_iff, h₁, h₂] at h
    grind
  refine ⟨A, B, he, fun G => ?_⟩
  rw [horizontal_iff, h₁, h₂]
  grind

end TopComb.NSWSpheres
