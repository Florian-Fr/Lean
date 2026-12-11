module

public import TopComb.Cohomology.Steenrod.Cochains
public import TopComb.Cohomology.Steenrod.CupOneEvaluation
import all TopComb.Cohomology.Steenrod.CupOne
public import TopComb.Cohomology.Steenrod.Squares
public import TopologicalFLM.CohomologyFactor
public import TopologicalFLM.Detection

/-!
# Steenrod squares on mod-two singular cohomology

A singular cochain is the function of its values on singular simplices (`vals`), so the
cup-`i` products of `SteenrodCochains` act on singular cochains (`cupI`). They satisfy
Steenrod's coboundary formula (`d_cupI`) and are natural (`cupI_natural`).

For a class `x ∈ H^q(X; F₂)` represented by a cocycle `a`, the Steenrod square
`sq i x ∈ H^{q+i}(X; F₂)` is the class of `a ∪_{q-i} a`, evaluated in degree `q + i`.
This is Steenrod's definition. It does not depend on the representative (`sq_classOf`)
or on the system of higher diagonals (`sq_eq_cupIWith`), and it is natural
(`sq_natural`). Moreover `Sq^q x = x ⌣ x` (`sq_self`) and `Sq^i = 0` on `H^q` for
`i > q` (`sq_eq_zero_of_lt`).

`sqs [i₁, …, i_t]` is the composite `Sq^{i₁} ⋯ Sq^{i_t}`. Applied to Corollary 24 it
gives the example that follows it in the paper (`Postnikov.steenrod_bound`).
-/
@[expose] public section
noncomputable section

namespace TopologicalFLM.Postnikov
open TopComb TopComb.Postnikov

open TopComb.Geometry TopComb.Geometry.CupOne

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) {r : ℕ}

/-- **The Steenrod-square example after Corollary 24.** If `α ∈ H^q(K; F₂)` with
`q ≤ r` and `Sq^{i₁} ⋯ Sq^{i_t} α ≠ 0`, then `q + i₁ + ⋯ + i_t ≤ C_r log² N`. -/
theorem steenrod_bound (hn : 2 ≤ Fintype.card V) {q : ℕ} (hq : q ≤ r) (is : List ℕ)
    (α : Class K.Realization F q) (h : sqs is α ≠ 0) :
    Estimates r (q + is.sum) (Fintype.card V) :=
  natural_operation K hn (I := Unit) (fun _ => M) M (fun _ => q) (fun _ => hq)
    (fun _ _ _ v => sqs is (v ())) (fun _ _ _ _ _ _ f v => sqs_natural f is (v ()))
    (fun _ => α) h

end TopologicalFLM.Postnikov
