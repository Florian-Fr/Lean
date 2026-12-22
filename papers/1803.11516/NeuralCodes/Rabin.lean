module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option

/-!
# Two copies of a presentation in the Adian–Rabin construction

Each side has two extra letters. Half the gluing words are conjugates of a
commutator with the test word. The other half normally generate that side.
The two copies are glued with the roles of the two halves exchanged.
-/

@[expose] public section

namespace NeuralCodes.Rabin

/-- Extra letters `none` and `some none`, followed by the original generators. -/
abbrev B (A : Type) := Option (Option A)

/-- The first coordinate distinguishes the two families of gluing words. -/
abbrev L (A : Type) := Bool × B A

variable {A G : Type} [Group G]

def body (v : B A → G) (w : G) : L A → G
  | (true, _) => w⁻¹ * v (some none) * w * (v (some none))⁻¹
  | (false, none) => (v (some none))⁻¹ * v none * v (some none)
  | (false, some none) => v (some none)
  | (false, some (some i)) => v (some (some i)) * v (some none)

def glue (d : L A → ℕ) (v : B A → G) (w : G) (l : L A) :=
  (v none ^ d l)⁻¹ * body v w l * v none ^ d l

def turn (l : L A) : L A := (!l.1, l.2)

def original (v : B A → G) (i : A) := v (some (some i))

def side (v : Bool × B A → G) (b : Bool) (i : B A) := v (b, i)

def image (b : Bool) : FreeGroup A →* FreeGroup (Bool × B A) :=
  FreeGroup.lift (original (side FreeGroup.of b))

def joinRel (d : L A → ℕ) (w : FreeGroup A) (l : L A) : FreeGroup (Bool × B A) :=
  glue d (side FreeGroup.of false) (image false w) l *
    (glue d (side FreeGroup.of true) (image true w) (turn l))⁻¹

/-- Two sets of original relators and the relations identifying the gluing words. -/
def relations (S : Set (FreeGroup A)) (d : L A → ℕ) (w : FreeGroup A) :
    Set (FreeGroup (Bool × B A)) :=
  (image false '' S ∪ image true '' S) ∪ Set.range (joinRel d w)

end NeuralCodes.Rabin
