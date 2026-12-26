module

public import TopComb.SimpleHomotopyTypes.Overview

/-!
# Section 11: Whitehead's theorem on simply connected complexes

A. Björner, *Topological methods*, item 11.1, p. 1853.

`FormalDeformation K L` says that `K` can be transformed into `L` by a finite sequence of elementary
collapses and anticollapses.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti TopComb TopComb.Nerve
open scoped ContinuousMap

namespace TopologicalMethods

/-- **11.1** (p. 1853), the theorem of Whitehead: two simply connected finite complexes are homotopy
equivalent if and only if one can be transformed into the other by a sequence of elementary
collapses and anticollapses. The vertices are elements of an infinite set, so that there are always
enough new vertices for the anticollapses. -/
theorem item_11_1_whitehead {ι : Type*} [Infinite ι] {K L : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (h : SimplyConnectedSpace (Poly K))
    (_h' : SimplyConnectedSpace (Poly L)) :
    Nonempty (Poly K ≃ₕ Poly L) ↔ FormalDeformation K L :=
  (SimpleHomotopy.formalDeformation_iff_nonempty_homotopyEquiv hK hL).symm

/-- **11.1** (p. 1853), the theorem of Whitehead for complexes with arbitrary vertex sets: the
sequence of elementary collapses and anticollapses joins copies of the complexes with vertices in
`ℕ`. -/
theorem item_11_1_whitehead_sameSimpleHomotopyType {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (h : SimplyConnectedSpace (Poly K))
    (_h' : SimplyConnectedSpace (Poly L)) :
    Nonempty (Poly K ≃ₕ Poly L) ↔ SameSimpleHomotopyType K L :=
  (SimpleHomotopy.sameSimpleHomotopyType_iff_nonempty_homotopyEquiv hK hL).symm

/-- **11.1** (p. 1853): the finite contractible complexes are precisely the complexes that can be
transformed into a point by elementary collapses and anticollapses. -/
theorem item_11_1_contractible_iff {ι : Type*} [Infinite ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (v : ι) :
    ContractibleSpace (Poly K) ↔ FormalDeformation K (point v) :=
  SimpleHomotopy.contractibleSpace_iff_formalDeformation hK v

end TopologicalMethods
