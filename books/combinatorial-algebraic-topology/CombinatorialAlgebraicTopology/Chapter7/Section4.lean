module

public import TopComb.Homotopy.MappingCylinderRetract

/-!
# Chapter 7, Section 4: the relative homotopy equivalence

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 7.4, p. 110.

The mapping cylinder `M(f)` of a continuous map `f : X ⟶ Y` is `TauCeti.MappingCylinder f`, and
`MappingCylinder.incl f` is the embedding of `X` at its free end.
-/

@[expose] public section

open Set Topology TauCeti TopComb ContinuousMap
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Corollary 7.16** (p. 110). A map `f : X ⟶ Y` is a homotopy equivalence if and only if `X` is a
strong deformation retract of the mapping cylinder `M(f)`: there are a retraction `r` of `M(f)` onto
`X` and a homotopy from the identity of `M(f)` to `r` that is constant on `X`. -/
theorem corollary_7_16 (f : C(X, Y)) :
    (∃ e : X ≃ₕ Y, e.toFun = f) ↔
      ∃ r : C(MappingCylinder f, range (MappingCylinder.incl f)),
        (∀ a : range (MappingCylinder.incl f), r a = a) ∧
        (ContinuousMap.id (MappingCylinder f)).HomotopicRel
          ((subtypeVal (range (MappingCylinder.incl f))).comp r)
          (range (MappingCylinder.incl f)) :=
  exists_homotopyEquiv_iff_mappingCylinder f

end CombinatorialAlgebraicTopology
