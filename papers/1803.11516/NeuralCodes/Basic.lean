module

public import TopComb.Nerve.TwoCones
public import TopComb.Nerve.Gluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Neural codes and their simplicial complexes

The combinatorial definitions of arXiv:1803.11516 (Chen, Frick, Shiu, *Neural codes,
decidability, and a new local obstruction to convexity*).

A code on `n` neurons is a set of subsets of `[n]` (Definition 2.1(1)); here `[n] = Fin n`. Its
simplicial complex `Δ(C)` (Definition 2.9) is the smallest simplicial complex containing every
codeword. Complexes are Mathlib's precomplexes `PreAbstractSimplicialComplex`, whose faces are the
nonempty faces of the paper's complexes; the paper's void complex is `⊥`, whose polyhedron is
empty. Links `Lk_σ(Δ) = {τ ∈ Δ | σ ∩ τ = ∅, σ ∪ τ ∈ Δ}` are TauCeti's
`PreAbstractSimplicialComplex.link`, and "contractible" for a precomplex `P` means
`ContractibleSpace (TopComb.Nerve.Poly P)`. In particular the link of a facet is void and not
contractible.

## Main definitions

* `NeuralCodes.Code.complex`: the simplicial complex `Δ(C)` of a code.
* `NeuralCodes.mandatory`: the mandatory faces of a complex (Definition 2.17), the nonempty faces
  with non-contractible link.
* `NeuralCodes.Code.ContainsMandatory`: the code contains every mandatory face of `Δ(C)`; by
  Proposition 2.18 this is local goodness.
* `NeuralCodes.Code.LocallyGreat`: Definition 5.11.
* `NeuralCodes.Code.IsSparse`: Definition 4.1.
* `NeuralCodes.IsFacet`, `NeuralCodes.ElemDCollapse`, `NeuralCodes.ElemCollapse`,
  `NeuralCodes.PaperCollapsible`: the collapses of Definition 5.1.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace NeuralCodes

/-- A code on `n` neurons (Definition 2.1(1)): a set of codewords, each a subset of `[n]`. -/
abbrev Code (n : ℕ) := Finset (Finset (Fin n))

variable {ι : Type*}

/-- The simplicial complex of a set of finite sets: its faces are the nonempty subsets of
members. -/
def downClosure (C : Set (Finset ι)) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ∃ c ∈ C, σ ⊆ c}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, c, hc, hσc⟩
    exact ⟨hσ, fun τ hτσ hτ => ⟨hτ, c, hc, hτσ.trans hσc⟩⟩

theorem mem_downClosure {C : Set (Finset ι)} {σ : Finset ι} :
    σ ∈ downClosure C ↔ σ.Nonempty ∧ ∃ c ∈ C, σ ⊆ c :=
  Iff.rfl

/-- The simplicial complex `Δ(C)` of a code (Definition 2.9): the smallest simplicial complex
containing all codewords. -/
def Code.complex {n : ℕ} (C : Code n) : PreAbstractSimplicialComplex (Fin n) :=
  downClosure (C : Set (Finset (Fin n)))

theorem Code.mem_complex {n : ℕ} {C : Code n} {σ : Finset (Fin n)} :
    σ ∈ C.complex ↔ σ.Nonempty ∧ ∃ c ∈ C, σ ⊆ c :=
  Iff.rfl

instance {n : ℕ} (C : Code n) : DecidablePred (· ∈ C.complex) := fun σ =>
  decidable_of_iff (σ.Nonempty ∧ ∃ c ∈ C, σ ⊆ c) Iff.rfl

/-- A precomplex is contractible when its polyhedron is a contractible space. -/
def IsContractible (K : PreAbstractSimplicialComplex ι) : Prop :=
  ContractibleSpace (TopComb.Nerve.Poly K)

/-- The mandatory faces of a complex (Definition 2.17): the nonempty faces whose link is not
contractible. -/
def mandatory [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) : Set (Finset ι) :=
  {σ | σ ∈ K ∧ ¬ IsContractible (link K σ)}

/-- The code contains every mandatory face of its complex. Equivalent to local goodness by
Proposition 2.18 (`proposition_2_18`). -/
def Code.ContainsMandatory {n : ℕ} (C : Code n) : Prop :=
  mandatory C.complex ⊆ (C : Set (Finset (Fin n)))

/-- A code is `k`-sparse (Definition 4.1) when every codeword has at most `k` neurons. -/
def Code.IsSparse {n : ℕ} (k : ℕ) (C : Code n) : Prop :=
  ∀ σ ∈ C, σ.card ≤ k

/-- `τ` is a facet (maximal face) of `K`. -/
def IsFacet (K : PreAbstractSimplicialComplex ι) (τ : Finset ι) : Prop :=
  τ ∈ K ∧ ∀ ⦃ω⦄, ω ∈ K → τ ⊆ ω → ω = τ

/-- `τ` is the unique facet of `K` containing `σ`. -/
def IsUniqueFacet (K : PreAbstractSimplicialComplex ι) (σ τ : Finset ι) : Prop :=
  IsFacet K τ ∧ σ ⊆ τ ∧ ∀ ⦃ω⦄, IsFacet K ω → σ ⊆ ω → ω = τ

/-- **Definition 5.1(1).** `K → K'` is an elementary `d`-collapse induced by `σ`: `σ` is a face
with `|σ| ≤ d` (that is, `dim σ ≤ d - 1`) contained in a unique facet `τ` of `K`, and `K'` arises
from `K` by removing every face containing `σ`. The face `σ` may equal `τ`. -/
def ElemDCollapse (d : ℕ) (K K' : PreAbstractSimplicialComplex ι) (σ τ : Finset ι) : Prop :=
  σ ∈ K ∧ σ.card ≤ d ∧ IsUniqueFacet K σ τ ∧ K' = deletion K σ

/-- **Definition 5.1(2).** An elementary collapse is an elementary `d`-collapse (for some `d`)
induced by a face `σ` that is not a facet, so `σ ⊊ τ`. -/
def ElemCollapse (K K' : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ σ τ, σ ∈ K ∧ σ ⊂ τ ∧ IsUniqueFacet K σ τ ∧ K' = deletion K σ

/-- **Definition 5.1(2).** A collapse is a finite sequence of elementary collapses, and a complex
is collapsible when it collapses to a point. -/
def PaperCollapsible (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ v : ι, Relation.ReflTransGen ElemCollapse K (point v)

/-- A code is locally great (Definition 5.11) when the link of every nonempty face of `Δ(C)` that
is not a codeword is collapsible. -/
def Code.LocallyGreat {n : ℕ} (C : Code n) : Prop :=
  ∀ σ ∈ C.complex, σ ∉ C → PaperCollapsible (link C.complex σ)

end NeuralCodes
