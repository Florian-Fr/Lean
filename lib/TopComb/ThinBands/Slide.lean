module

public import TopComb.GraphDiagrams.Morse

/-!
# Sliding the two regular parts of a band to one level

Each half-open interval has finitely many continuous branches.
Only the value at the common level can identify distinct branches.
Linear interpolation in the height coordinate fixes that level pointwise.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TauCeti AlgebraicTopology CategoryTheory
open scoped ContinuousMap Classical

universe u

namespace TopComb.ThinBands

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ}
variable {a b c : ℝ}

/-- The closed band, including both ends. -/
abbrev Slab (f : X → ℝ) (a b : ℝ) := {x : X // f x ∈ Icc a b}

/-- The middle level. -/
abbrev Level (f : X → ℝ) (c : ℝ) := {x : X // f x = c}

/-- Product descriptions off the middle level, with continuous extensions. -/
structure Split (f : X → ℝ) (a b c : ℝ) where
  height : Continuous f
  middle : c ∈ Icc a b
  /-- Branches below the central level. -/
  left : Branches f (Ico a c)
  /-- Branches above the central level. -/
  right : Branches f (Ioc c b)

/-- From the center at time zero to the original point at time one. -/
def move (c : ℝ) (t : unitInterval) (r : ℝ) : ℝ := (1 - t.val) * c + t.val * r

theorem move_mem {d e r : ℝ} (hc : c ∈ Icc d e) (hr : r ∈ Icc d e) (t : unitInterval) :
    move c t r ∈ Icc d e := by
  have ht := sub_nonneg.mpr t.property.2
  unfold move
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hc.1 ht,
      mul_le_mul_of_nonneg_left hr.1 t.property.1],
    by nlinarith only [mul_le_mul_of_nonneg_left hc.2 ht,
      mul_le_mul_of_nonneg_left hr.2 t.property.1]⟩

theorem move_center (t : unitInterval) : move c t c = c := by unfold move; ring

namespace Split

variable (S : Split f a b c)

/-- The extension along the branch containing the given point. -/
def slide (p : unitInterval × Slab f a b) : X :=
  if h : f p.2.val < c then
    S.left.curve (S.left.cover p.2.val ⟨p.2.property.1,h⟩).choose
      (move c p.1 (f p.2.val))
  else if h' : c < f p.2.val then
    S.right.curve (S.right.cover p.2.val ⟨h',p.2.property.2⟩).choose
      (move c p.1 (f p.2.val))
  else p.2.val

theorem slide_eq (p : unitInterval × Slab f a b) (h : f p.2.val = c) :
    S.slide p = p.2.val := by simp [slide,h]

theorem slide_left (p : unitInterval × Slab f a b) (h : f p.2.val ≤ c)
    (i : S.left.Tag) (hi : S.left.curve i (f p.2.val) = p.2.val) :
    S.slide p = S.left.curve i (move c p.1 (f p.2.val)) := by
  rcases h.eq_or_lt with he | hl
  · rw [S.slide_eq p he,he,move_center]
    rw [he] at hi
    exact hi.symm
  let h' : f p.2.val ∈ Ico a c := ⟨p.2.property.1,hl⟩
  have hu := S.left.unique _ i _ h' ((S.left.cover _ h').choose_spec.trans hi.symm)
  rw [slide,dite_eq_left hl,hu]

theorem slide_right (p : unitInterval × Slab f a b) (h : c ≤ f p.2.val)
    (i : S.right.Tag) (hi : S.right.curve i (f p.2.val) = p.2.val) :
    S.slide p = S.right.curve i (move c p.1 (f p.2.val)) := by
  rcases h.eq_or_lt with he | hl
  · rw [S.slide_eq p he.symm,← he,move_center]
    rw [← he] at hi
    exact hi.symm
  let h' : f p.2.val ∈ Ioc c b := ⟨hl,p.2.property.2⟩
  have hu := S.right.unique _ i _ h' ((S.right.cover _ h').choose_spec.trans hi.symm)
  rw [slide,dite_eq_right hl.not_gt,dite_eq_left hl,hu]

theorem slide_height (p : unitInterval × Slab f a b) :
    f (S.slide p) = move c p.1 (f p.2.val) := by
  rcases lt_trichotomy (f p.2.val) c with hl | he | hr
  · obtain ⟨i,hi⟩ := S.left.cover p.2.val ⟨p.2.property.1,hl⟩
    rw [S.slide_left p hl.le i hi]
    apply S.left.closure_height S.height i
    rw [closure_Ico (p.2.property.1.trans_lt hl).ne]
    exact move_mem ⟨S.middle.1,le_rfl⟩ ⟨p.2.property.1,hl.le⟩ _
  · rw [S.slide_eq p he,he,move_center]
  obtain ⟨i,hi⟩ := S.right.cover p.2.val ⟨hr,p.2.property.2⟩
  rw [S.slide_right p hr.le i hi]
  apply S.right.closure_height S.height i
  rw [closure_Ioc (hr.trans_le p.2.property.2).ne]
  exact move_mem ⟨le_rfl,S.middle.2⟩ ⟨hr.le,p.2.property.2⟩ _

theorem slide_one (x : Slab f a b) : S.slide (1,x) = x.val := by
  rcases lt_trichotomy (f x.val) c with hl | he | hr
  · obtain ⟨i,hi⟩ := S.left.cover x.val ⟨x.property.1,hl⟩
    rw [S.slide_left (1,x) hl.le i hi]
    simpa [move] using hi
  · exact S.slide_eq _ he
  obtain ⟨i,hi⟩ := S.right.cover x.val ⟨hr,x.property.2⟩
  rw [S.slide_right (1,x) hr.le i hi]
  simpa [move] using hi

end Split

end TopComb.ThinBands
