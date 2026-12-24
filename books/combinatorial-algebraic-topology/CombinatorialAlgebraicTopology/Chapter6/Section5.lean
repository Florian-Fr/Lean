module

public import TopComb.Simplicial.IteratedStellar

/-!
# Chapter 6, Section 5: simple homotopy type

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 6.5, p. 95.

The statements are for finite abstract simplicial complexes, given by their nonempty faces.
A formal deformation `FormalDeformation K L` is a finite sequence of elementary collapses and
expansions of complexes on one vertex set. Complexes on different vertex sets are compared after an
injective relabelling of their vertices: `SameSimpleHomotopyType K L`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb TopComb.Nerve
open TauCeti.PreAbstractSimplicialComplex

namespace CombinatorialAlgebraicTopology

variable {ι α β : Type*}

/-- **Definition 6.17** (p. 95), formal deformations: finite sequences of steps, each of which is an
elementary collapse or the inverse of one. -/
theorem definition_6_17_formalDeformation {K L : PreAbstractSimplicialComplex ι} :
    FormalDeformation K L ↔
      Relation.ReflTransGen (fun M N => ElementaryCollapsesTo M N ∨ ElementaryCollapsesTo N M)
        K L :=
  Iff.rfl

/-- **Definition 6.17** (p. 95). Finite complexes on the same infinite vertex set have the same
simple homotopy type if and only if a formal deformation leads from one to the other. -/
theorem definition_6_17 [DecidableEq ι] [Infinite ι] {K L : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) : SameSimpleHomotopyType K L ↔ FormalDeformation K L :=
  sameSimpleHomotopyType_iff_formalDeformation hK

/-- **Definition 6.17** (p. 95) for finite complexes on arbitrary vertex sets: they have the same
simple homotopy type if and only if a formal deformation leads from a copy of one, on the natural
numbers, to a copy of the other. -/
theorem definition_6_17_copies {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} : SameSimpleHomotopyType K L ↔
      K.faces.Finite ∧ L.faces.Finite ∧ ∃ (f : α → ℕ) (g : β → ℕ),
        Set.InjOn f {x | ({x} : Finset α) ∈ K} ∧ Set.InjOn g {x | ({x} : Finset β) ∈ L} ∧
          FormalDeformation (K.map f) (L.map g) :=
  Iff.rfl

/-- The text after **Definition 6.17** (p. 95), the direction that holds in general: finite
complexes of the same simple homotopy type are homotopy equivalent. -/
theorem definition_6_17_homotopyEquiv {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (h : SameSimpleHomotopyType K L) :
    Nonempty (ContinuousMap.HomotopyEquiv (Poly K) (Poly L)) :=
  h.nonempty_homotopyEquiv

/-- **Proposition 6.18** (p. 95). A finite abstract simplicial complex and its barycentric
subdivision have the same simple homotopy type. -/
theorem proposition_6_18 [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    SameSimpleHomotopyType K (barycentricSubdivision K).toPreAbstractSimplicialComplex :=
  sameSimpleHomotopyType_barycentricSubdivision hK

/-- The step in the proof of **Proposition 6.18** (p. 95): a formal deformation leads from a finite
complex to its stellar subdivision at a simplex `σ`, with a new vertex `v`. -/
theorem proposition_6_18_stellar [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {σ : Finset ι} (hσ : σ ∈ K) {v : ι} (hv : ({v} : Finset ι) ∉ K) :
    FormalDeformation K (stellarSubdivision K σ v) :=
  formalDeformation_stellarSubdivision hK hσ hv

end CombinatorialAlgebraicTopology
