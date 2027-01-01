module

public import TopComb.RipsOperations.Profile

/-!
# Interleaving through a fixed object

For Theorem D(1) of arXiv:2503.17130, use the fixed shift π/5. The maps at
early parameters project onto a common homology group and sample back
into the diagram. A contraction kills the late transitions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory Real
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

namespace TopComb.RipsOperations

/-- Fixed sample scale. -/
abbrev fine : ℝ := π / 20

/-- The shift for the homology interleaving. -/
abbrev step : ℝ := π / 5

/-- End of the range requiring a projection. -/
abbrev cutoff : ℝ := π / 2

theorem fine_pos : 0 < fine := by unfold fine; positivity

theorem step_pos : 0 < step := by unfold step; positivity

theorem fine_le_step : fine ≤ step := by unfold fine step; linarith [pi_pos]

theorem before {s : ℝ} (h : 0 < s) : fine ≤ s + step :=
  fine_le_step.trans (le_add_of_nonneg_left h.le)

theorem forward (s : ℝ) : s ≤ s + step + step := by linarith [step_pos]

theorem before_twice {s : ℝ} (h : 0 < s) : fine ≤ s + step + step :=
  (before h).trans (le_add_of_nonneg_right step_pos.le)

variable {C : Type*} [Category C] [HasZeroMorphisms C]

/-- Comparison with a fixed object at early scales. -/
structure Approximation (V : ℝ ⥤ C) (A : C) where
  /-- Projection of the early part of the diagram. -/
  p : ∀ s, 0 < s → s < cutoff → (V.obj s ⟶ A)
  /-- Sampling into a fixed small scale. -/
  j : A ⟶ V.obj fine
  /-- The projections agree under transition. -/
  natural : ∀ {s t} (hs : 0 < s) (h : s ≤ t) (ht : t < cutoff),
    V.map (homOfLE h) ≫ p t (hs.trans_le h) ht = p s hs (h.trans_lt ht)
  /-- Projecting the sample recovers the original class. -/
  retract : ∀ {t} (ht : fine ≤ t) (ha : t < cutoff),
    j ≫ V.map (homOfLE ht) ≫ p t (fine_pos.trans_le ht) ha = 𝟙 A
  /-- Sampling after projection agrees with the double shift. -/
  factor : ∀ {s} (hs : 0 < s) (ha : s < cutoff),
    p s hs ha ≫ j ≫ V.map (homOfLE (before_twice hs)) = V.map (homOfLE (forward s))
  /-- The sample has trivial image past the middle range. -/
  dies : ∀ {t} (h : fine ≤ t), cutoff + step ≤ t → j ≫ V.map (homOfLE h) = 0
  /-- Late double shifts vanish. -/
  late : ∀ s, cutoff ≤ s → V.map (homOfLE (forward s)) = 0
  /-- The nonpositive scales are zero. -/
  empty : ∀ s, s ≤ 0 → IsZero (V.obj s)

namespace Approximation

variable {V W : ℝ ⥤ C} {A B : C} (D : Approximation V A) (E : Approximation W B)

include D in
theorem dead (hA : IsZero A) (s : ℝ) : V.map (homOfLE (forward s)) = 0 := by
  rcases le_or_gt s 0 with h | h
  · exact (D.empty s h).eq_of_src _ _
  rcases lt_or_ge s cutoff with hs | hs
  · rw [← D.factor h hs, hA.eq_of_tgt (D.p s h hs) 0, zero_comp]
  exact D.late s hs

variable (e : A ≅ B)

/-- A shift morphism through the common object at early parameters. -/
def shift (s : ℝ) : V.obj s ⟶ W.obj (s + step) :=
  if h : 0 < s ∧ s < cutoff then
    D.p s h.1 h.2 ≫ e.hom ≫ E.j ≫ W.map (homOfLE (before h.1))
  else 0

theorem shift_natural {s t : ℝ} (h : s ≤ t) :
    V.map (homOfLE h) ≫ D.shift E e t =
      D.shift E e s ≫ W.map (homOfLE (add_le_add_left h step)) := by
  by_cases hs : 0 < s ∧ s < cutoff
  · rw [shift.eq_def D E e s, dite_eq_left hs]
    simp only [Category.assoc, ← W.map_comp, homOfLE_comp]
    by_cases ht : t < cutoff
    · rw [shift, dite_eq_left ⟨hs.1.trans_le h, ht⟩, ← Category.assoc, D.natural]
    · rw [shift, dite_eq_right (by tauto), E.dies _ (by linarith)]
      simp
  rcases le_or_gt s 0 with hp | hp
  · exact (D.empty s hp).eq_of_src _ _
  have ht : ¬ (0 < t ∧ t < cutoff) := fun h' => hs ⟨hp, h.trans_lt h'.2⟩
  rw [shift, dite_eq_right ht, shift, dite_eq_right hs, comp_zero, zero_comp]

theorem shift_shift (s : ℝ) :
    D.shift E e s ≫ E.shift D e.symm (s + step) = V.map (homOfLE (forward s)) := by
  rcases le_or_gt s 0 with hs | hs
  · exact (D.empty s hs).eq_of_src _ _
  rcases lt_or_ge s cutoff with ha | ha
  · rw [shift, dite_eq_left ⟨hs, ha⟩]
    rcases lt_or_ge (s + step) cutoff with hb | hb
    · have hp := fine_pos.trans_le (before hs)
      rw [shift, dite_eq_left ⟨hp, hb⟩]
      simp only [Category.assoc, Iso.symm_hom]
      rw [← Category.assoc (W.map _), ← Category.assoc E.j, E.retract,
        Category.id_comp, Iso.hom_inv_id_assoc, D.factor]
    · rw [shift, dite_eq_right (fun h => hb.not_gt h.2), comp_zero,
        ← D.factor hs ha, D.dies _ (by linarith), comp_zero]
  rw [shift, dite_eq_right (fun h => ha.not_gt h.2), zero_comp, D.late _ ha]

/-- Explicit interleaving for two diagrams admitting comparison with isomorphic objects. -/
def interleave : Interleaving V W step_pos.le where
  φ := D.shift E e
  ψ := E.shift D e.symm
  naturality_φ := D.shift_natural E e
  naturality_ψ := E.shift_natural D e.symm
  φ_ψ := D.shift_shift E e
  ψ_φ := E.shift_shift D e.symm

include D E e in
theorem distance :
    dI V W ≤ ENNReal.ofReal (π / 5) ∧ dI V W < ENNReal.ofReal (π / 4) := by
  have h : dI V W ≤ ENNReal.ofReal step := by
    rw [ENNReal.ofReal_eq_coe_nnreal step_pos.le]
    exact interleavingDist_le_of_interleaving (δ := ⟨_, step_pos.le⟩) (D.interleave E e)
  exact ⟨h, h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg step_pos.le).mpr
    (by unfold step; linarith [pi_pos]))⟩

/-- Extend the comparison across a split inclusion. The complementary part
is only required to vanish after shifting twice. -/
def extend (i : V ⟶ W) (r : W ⟶ V) (hir : ∀ t, i.app t ≫ r.app t = 𝟙 _)
    (he : ∀ t, t ≤ 0 → IsZero (W.obj t))
    (h : ∀ s, 0 < s → r.app s ≫ i.app s ≫ W.map (homOfLE (forward s)) =
      W.map (homOfLE (forward s))) : Approximation W A where
  p s hs ha := r.app s ≫ D.p s hs ha
  j := D.j ≫ i.app fine
  natural hs h ht := by rw [← Category.assoc, r.naturality, Category.assoc, D.natural]
  retract ht ha := by
    rw [Category.assoc, ← Category.assoc (W.map _), r.naturality,
      ← Category.assoc (i.app _), ← Category.assoc (i.app _), hir, Category.id_comp, D.retract]
  factor hs ha := by
    rw [Category.assoc, Category.assoc D.j, ← i.naturality, ← Category.assoc D.j,
      ← Category.assoc (D.p _ _ _), D.factor, i.naturality, h _ hs]
  dies ht ha := by rw [Category.assoc, ← i.naturality, ← Category.assoc, D.dies _ ha, zero_comp]
  late s hs := by
    rw [← h s (by unfold cutoff at hs; linarith [pi_pos]), ← i.naturality,
      D.late _ hs, zero_comp, comp_zero]
  empty := he

end Approximation

end TopComb.RipsOperations
