module

public import NeuralCodes.TriangleLabels
public import TopComb.Simplicial.OrientedChains

/-!
# Edge words and triangular fillings

A polygon has two specified endpoints. The list records the intermediate
vertices in order. A filling records an oriented two-chain. The image of a
triangle with coincident vertices is zero.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain

variable {V : Type} [LinearOrder V]

def dart (a b : V) : List ((V × V) × Bool) :=
  if a < b then [((a, b), true)] else if b < a then [((b, a), false)] else []

def spell (a : V) : List V → List ((V × V) × Bool)
  | [] => []
  | b :: l => dart a b ++ spell b l

inductive Route (K : AbstractSimplicialComplex V) : V → V → FreeGroup (V × V) → Prop
  | refl (a : V) : Route K a a 1
  | step {a b c : V} {w : FreeGroup (V × V)} :
      K.IsEdge a b → Route K b c w → Route K a c (FreeGroup.mk (dart a b) * w)

/-- A triangulation relative to the closing edge, with its signed image. -/
inductive Fill (K : AbstractSimplicialComplex V) : V → V → List V → (Finset V →₀ ℤ) → Prop
  | edge {a b : V} : K.IsEdge a b → Fill K a b [] 0
  | split {a b c : V} {p q : List V} {s t : Finset V →₀ ℤ} :
      Fill K a b p s → Fill K b c q t → K.IsTriangle a b c →
      Fill K a c (p ++ b :: q) (s + t + oriented ℤ [a, b, c])

end NeuralCodes.Cells
