import RandomThresholds.LocalGlobalPureComponentGeometry
import RandomThresholds.PruningMinimumNull

/-! The lexicographic minimum support supplies exactly the earlier
minimum-face state used by the actual cap-swap/clean-leaf theory. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {S : FaceState X.incident}
variable {a : V} {w : List (Dart E)}

theorem nullSupportingState_iff_stateNull :
    NullSupportingState X a w S ↔ StateNull X S a w := Iff.rfl

def MinimalNullState.toMinimumNullState (H : MinimalNullState X a w S) :
    MinimumNullState X a w :=
  ⟨S,H.null,H.faces_min⟩

@[simp] theorem MinimalNullState.toMinimumNullState_state (H : MinimalNullState X a w S) :
    H.toMinimumNullState.state = S := rfl

#print axioms MinimalNullState.toMinimumNullState
end RandomThresholds.Pruning
