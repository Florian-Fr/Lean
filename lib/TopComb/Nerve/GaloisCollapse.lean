module

public import Mathlib.Order.GaloisConnection.Basic
public import TopComb.Morse.CollapseRealization
public import TopComb.Nerve.ClosureCollapse

/-!
# Collapses from Galois insertions

Let `l : P → Q` and `u : Q → P` form a Galois insertion between posets, where `P` is finite. Then
`u ∘ l` is an ascending closure operator on `P` whose image is a copy of `Q`, and the order complex
of `P` collapses to the order complex of this image.

* `collapsesTo_map_orderComplex_of_galoisInsertion`: the collapse.
* `exists_homotopyEquiv_orderComplexMap_of_galoisInsertion`: the map of order complexes induced by
  `u` is a homotopy equivalence.
-/

@[expose] public section

open TauCeti TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Nerve

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [DecidableEq P]
  {l : P → Q} {u : Q → P}

/-- **Collapses from Galois insertions.** The order complex of `P` collapses to the image of the
order complex of `Q`. -/
theorem collapsesTo_map_orderComplex_of_galoisInsertion (gi : GaloisInsertion l u) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      ((orderComplex Q).toPreAbstractSimplicialComplex.map u) := by
  let c : P →o P := ⟨u ∘ l, gi.gc.monotone_u.comp gi.gc.monotone_l⟩
  have hc : ∀ x, c (c x) = c x := fun x => congrArg u (gi.l_u_eq (l x))
  have h := collapsesTo_range_of_ascending c hc gi.gc.le_u_l
  let e : Q ↪o P := OrderEmbedding.ofMapLEIff u fun _ _ => gi.u_le_u_iff
  have he : Set.range c = Set.range e := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨l x, rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨u y, congrArg u (gi.l_u_eq y)⟩
  rw [he, ← map_orderComplex_eq_fullSub e] at h
  exact h

/-- The map of order complexes induced by the upper adjoint of a Galois insertion is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_orderComplexMap_of_galoisInsertion (gi : GaloisInsertion l u) :
    ∃ e : (orderComplex Q).Realization ≃ₕ (orderComplex P).Realization,
      e.toFun = (orderComplexMap ⟨u, gi.gc.monotone_u⟩).realizationMap :=
  exists_homotopyEquiv_realizationMap_of_collapsesTo _
    (by rw [coe_orderComplexMap]; exact gi.u_injective)
    (by rw [coe_orderComplexMap]; exact collapsesTo_map_orderComplex_of_galoisInsertion gi)

end TopComb.Nerve
