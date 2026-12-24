module

public import TopComb.Nerve.CellCollapse
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Chapter 6, Section 4: deformation retracts and collapses

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 6.4, pp. 93–94.

The statements are for abstract simplicial complexes `K`, given by their nonempty faces. A sequence
of elementary collapses from `K` to `L` is TauCeti's relation `CollapsesTo K L`; the sequences of
collapses that need not be elementary are the relation `CellCollapsesTo K.faces L.faces`, which
makes sense for the cells of any complex, and which passes to the barycentric subdivision if the
cells are products of simplices. The polyhedron of `K` consists of the points of the realization of
an ambient complex `A ≥ K` whose support is a face of `K`.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb TopComb.Nerve

namespace CombinatorialAlgebraicTopology

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι} {τ σ : Finset ι}

/-- **Definition 6.13** (p. 94), the condition. Let `τ ⊂ σ` be simplices of a finite complex `K`.
Then `σ` is a maximal simplex and no other maximal simplex contains `τ` if and only if every
simplex that contains `τ` is a face of `σ`. The second form, `IsFreeCellPair`, is the condition used
for complexes that need not be finite. -/
theorem definition_6_13 (hK : K.faces.Finite) (hτ : τ ∈ K) (hτσ : τ ⊂ σ) :
    IsFreeCellPair K.faces τ σ ↔
      Maximal (· ∈ K) σ ∧ ∀ ρ, Maximal (· ∈ K) ρ → τ ⊆ ρ → ρ = σ :=
  isFreeCellPair_iff_forall_maximal hK hτ hτσ

/-- **Definition 6.13** (p. 94), the removal. The collapse removes the simplices `γ` with
`τ ⊆ γ ⊆ σ`; what remains is the complex `deletion K τ` of the simplices that do not contain
`τ`. -/
theorem definition_6_13_remove (h : IsFreeCellPair K.faces τ σ) (γ : Finset ι) :
    γ ∈ deletion K τ ↔ γ ∈ K ∧ ¬ (τ ⊆ γ ∧ γ ⊆ σ) := by
  rw [mem_deletion]
  exact and_congr_right fun hγ => not_congr ⟨fun hτγ => ⟨hτγ, h.le_upper hγ hτγ⟩, fun h => h.1⟩

/-- **Definition 6.13** (p. 94), elementary collapses: the pairs with `dim τ = dim σ - 1` are
TauCeti's free pairs. -/
theorem definition_6_13_elementary :
    IsFreePair K τ σ ↔ IsFreeCellPair K.faces τ σ ∧ σ.card = τ.card + 1 :=
  isFreePair_iff_isFreeCellPair_and_card

/-- Addition to **Definition 6.13**: a sequence of collapses leads from `K` to `L` if and only if a
sequence of elementary collapses does. -/
theorem definition_6_13_sequence [DecidableEq ι] :
    CellCollapsesTo K.faces L.faces ↔ CollapsesTo K L :=
  cellCollapsesTo_faces_iff

/-- **Proposition 6.14** (p. 94). A sequence of collapses from `K` to `L` yields a strong
deformation retraction of the polyhedron of `K` onto that of `L`: a retraction `r` such that the
identity is homotopic to the inclusion after `r`, by a homotopy that is constant on the polyhedron
of `L`. -/
theorem proposition_6_14 [DecidableEq ι] {A : AbstractSimplicialComplex ι}
    (h : CellCollapsesTo K.faces L.faces) (hK : K ≤ A.toPreAbstractSimplicialComplex) :
    let X : Set (Realization A) := {x | x.1.support ∈ K}
    let Y : Set (Realization A) := {x | x.1.support ∈ L}
    let i : C(Y, X) := ContinuousMap.inclusion fun _ hx => (cellCollapsesTo_faces_iff.1 h).le hx
    ∃ r : C(X, Y), Function.LeftInverse r i ∧
      (ContinuousMap.id X).HomotopicRel (i.comp r) (Set.range i) :=
  (cellCollapsesTo_faces_iff.1 h).exists_strong_deformation_retraction hK

/-- **Proposition 6.14** (p. 94), the second clause: a sequence of collapses yields a homotopy
equivalence. -/
theorem proposition_6_14_homotopyEquiv [DecidableEq ι] (h : CellCollapsesTo K.faces L.faces) :
    Nonempty (ContinuousMap.HomotopyEquiv (Poly K) (Poly L)) :=
  nonempty_homotopyEquiv_of_collapsesTo (cellCollapsesTo_faces_iff.1 h)

end CombinatorialAlgebraicTopology
