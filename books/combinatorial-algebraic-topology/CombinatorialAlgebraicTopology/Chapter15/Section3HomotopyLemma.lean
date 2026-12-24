module

public import TopComb.Hocolim.HomotopyLemma

/-!
# Chapter 15, Section 3: the homotopy lemma

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 15.3, pp. 265–266: a diagram map that is a
homotopy equivalence at every vertex induces a homotopy equivalence of the homotopy colimits. The
trisp may have any dimension, and no condition on the spaces is needed.
-/

@[expose] public section

open TopComb TopComb.TrispDiagram
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

universe u

variable {S : GluingData.{u}}

/-- **Theorem 15.12** (p. 265), the homotopy lemma. Let `F : D₁ → D₂` be a diagram map such that the
map `F(v) : D₁(v) → D₂(v)` is a homotopy equivalence for every vertex `v`. Then the induced map
`hocolim F : hocolim D₁ → hocolim D₂` is a homotopy equivalence. -/
theorem theorem_15_12 {D₁ D₂ : TrispDiagram S TopCat.{u}} (F : D₁ ⟶ D₂)
    (hF : ∀ v, ∃ e : D₁.obj v ≃ₕ D₂.obj v, e.toFun = (F.app v).hom) :
    ∃ e : hocolim D₁ ≃ₕ hocolim D₂, e.toFun = (hocolimMap F).hom :=
  exists_homotopyEquiv_hocolimMap F hF

/-- **Remark 15.13** (p. 266). If all spaces of a diagram are contractible, then the base projection
from the homotopy colimit to the trisp is a homotopy equivalence. -/
theorem remark_15_13 (D : TrispDiagram S TopCat.{u}) [∀ v, ContractibleSpace (D.obj v)] :
    ∃ e : hocolim D ≃ₕ S.Space, e.toFun = (baseProjection D).hom :=
  exists_homotopyEquiv_baseProjection D

end CombinatorialAlgebraicTopology
