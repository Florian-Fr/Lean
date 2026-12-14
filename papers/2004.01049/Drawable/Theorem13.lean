module

public import Drawable.Cardinality
public import Drawable.Counterexample
public import Drawable.Lebesgue

/-! # Closed-disk drawability and Lebesgue sets

Theorem 1.3 of arXiv:2004.01049, including the cardinality comparison between the two
drawing models and the explicit checkerboard counterexample.
-/

@[expose] public section

noncomputable section

open Set Cardinal MeasureTheory
open scoped Cardinal

namespace Drawable

/-- The cardinality of Lebesgue subsets of the plane, used in Theorem 1.3
of arXiv:2004.01049. -/
theorem cardinal_nullMeasurableSet :
    #{L : Set P // NullMeasurableSet L volume} = 2 ^ 𝔠 := by
  apply le_antisymm ((mk_subtype_le _).trans_eq cardinal_sets_plane)
  rw [← cardinal_drawableLe]
  exact mk_subtype_le_of_subset (fun {_} hD => hD.nullMeasurableSet)

/-- Theorem 1.3 of arXiv:2004.01049. Every closed-disk drawable set is a Lebesgue set;
the inclusion is strict, the families have equal cardinalities, and there are strictly more
closed-disk drawable sets than open-disk drawable sets. -/
theorem theorem_1_3 :
    (∀ D, DrawableLe D → NullMeasurableSet D volume) ∧
    (∃ L : Set P, NullMeasurableSet L volume ∧ ¬DrawableLe L) ∧
    #{D : Set P // DrawableLe D} = #{L : Set P // NullMeasurableSet L volume} ∧
    #{D : Set P // Drawable D} < #{D : Set P // DrawableLe D} := by
  refine ⟨fun _ hD => hD.nullMeasurableSet, ?_, ?_, ?_⟩
  · exact ⟨fineCheckerboard, measurableSet_fineCheckerboard.nullMeasurableSet,
      not_drawableLe_fineCheckerboard⟩
  · rw [cardinal_drawableLe, cardinal_nullMeasurableSet]
  · rw [cardinal_drawableLe]
    exact cardinal_drawable_le_continuum.trans_lt (cantor 𝔠)

end Drawable
