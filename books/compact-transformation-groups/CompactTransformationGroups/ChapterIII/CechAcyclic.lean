module

public import TopComb.Cech.Acyclic

/-!
# Chapter III, Section 7: acyclicity of orbit spaces in Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.7.12 (p. 145). `G` is a
finite group acting on `X` by homeomorphisms (`ContinuousConstSMul G X`); a finitistic space is a
paracompact Hausdorff space (`ParacompactSpace X`, `T2Space X`) every open covering of which has a
finite-dimensional open refinement (`TopComb.Cech.Finitistic X`). The orbit space `X/G` is
`MulAction.orbitRel.Quotient G X`.

A space `X` is acyclic in integral Čech cohomology (`TopComb.Cech.IsAcyclic X`) when `X` is
nonempty and the map `X → pt` induces isomorphisms `Ȟⁿ(pt; ℤ) ≅ Ȟⁿ(X; ℤ)` for all `n`, with
`Ȟⁿ(X; ℤ)` the Čech cohomology `TopComb.Cech.cohomology PUnit.{1} X ∅ M n` with coefficients
`M = TopComb.Cech.intCoeff`, the integers `TopComb.Smith.fieldCoeff.{0, u} ℤ`.

* Theorem III.7.12: `theorem_III_7_12`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb

namespace CompactTransformationGroups

universe u

/-- **Theorem III.7.12** (p. 145). Let `G` be any finite group and let `X` be a finitistic
`G`-space which is acyclic with respect to integral Čech cohomology. Then `X/G` is also acyclic in
integral Čech cohomology. -/
theorem theorem_III_7_12 {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : Cech.Finitistic X) (hac : Cech.IsAcyclic X) :
    Cech.IsAcyclic (orbitRel.Quotient G X) :=
  hac.quotient hX

end CompactTransformationGroups
