module

public import TopComb.Piercing.IntersectingBoxPairs
import Mathlib.Order.UpperLower.Closure

/-!
# Boxes as intersections of chains of sets

Each coordinate of an interval product gives two chains of conditions. The lower and
upper closures of the interval handle all endpoint conventions. This is the form of the
extremal coordinate argument used for Theorems 1.2, 2.8 and 3.1 of arXiv:2404.14308.
-/

@[expose] public section

open Finset

namespace TopComb.DiscreteBoxes

variable {V X D : Type*}

/-- A presentation of a family by intersections of chains indexed by `D`. For each direction
`i`, all conditions `U i v` are comparable by inclusion. -/
structure ChainPresentation (B : V → Set X) (D : Type*) where
  /-- The condition on the point imposed by a vertex in a given direction. -/
  U : D → V → Set X
  total : ∀ i v w, U i v ⊆ U i w ∨ U i w ⊆ U i v
  mem_iff : ∀ v x, x ∈ B v ↔ ∀ i, x ∈ U i v

/-- Every nonempty finite subfamily has a strongest condition in each direction. -/
theorem ChainPresentation.exists_least {B : V → Set X} (A : ChainPresentation B D)
    (i : D) {s : Finset V} (hs : s.Nonempty) :
    ∃ v ∈ s, ∀ w ∈ s, A.U i v ⊆ A.U i w := by
  obtain ⟨v, hv, hmin⟩ := s.exists_minimalFor (A.U i) hs
  exact ⟨v, hv, fun w hw => (A.total i v w).elim id (hmin hw)⟩

/-- A family of boxes admits two chains per coordinate, one in each direction.
The coordinate orders can be arbitrary linear orders. -/
theorem nonempty_chainPresentation_of_isIntervalProduct {κ : Type*} {Y : κ → Type*}
    [∀ i, LinearOrder (Y i)] {B : V → Set (∀ i, Y i)}
    (hB : ∀ v, Piercing.IsIntervalProduct (B v)) :
    Nonempty (ChainPresentation B (Bool × κ)) := by
  choose I hI hBI using hB
  let U : Bool × κ → V → Set (∀ i, Y i)
    | (false, i), v => {x | x i ∈ upperClosure (I v i)}
    | (true, i), v => {x | x i ∈ lowerClosure (I v i)}
  refine ⟨⟨U, ?_, ?_⟩⟩
  · rintro ⟨b, i⟩ v w
    cases b
    · exact ((upperClosure (I v i)).2.total (upperClosure (I w i)).2).imp
        (fun h x hx => @h (x i) hx) (fun h x hx => @h (x i) hx)
    · exact ((lowerClosure (I v i)).2.total (lowerClosure (I w i)).2).imp
        (fun h x hx => @h (x i) hx) (fun h x hx => @h (x i) hx)
  · intro v x
    rw [hBI, Set.mem_univ_pi]
    constructor
    · rintro hx ⟨b, i⟩
      have hi := hx i
      rw [← (hI v i).upperClosure_inter_lowerClosure] at hi
      cases b
      · exact hi.1
      · exact hi.2
    · intro hx i
      rw [← (hI v i).upperClosure_inter_lowerClosure]
      exact ⟨hx (false, i), hx (true, i)⟩

end TopComb.DiscreteBoxes
