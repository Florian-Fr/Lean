module

public import TopComb.Carriers.NerveTheorem
public import TopComb.HomotopyLemmas.BipartiteRelation
public import TopComb.HomotopyLemmas.Paracompact
public import TopComb.Nerve.ConvexNerve
public import TopComb.Nerve.Generalized

/-!
# Section 10: the nerve theorem and Dowker's theorem

A. Björner, *Topological methods*, Theorems 10.6, 10.7 and 10.9, pp. 1849–1851.

The nerve of a family of nonempty subsets `A i` of a set is the simplicial complex `nerve A h` on
the set of indices; `h` is the proof that the sets are nonempty. Complexes and families may be
infinite unless a finiteness assumption is stated. The property `ConnGE X k` is `k`-connectedness
for an integer `k`; it is no condition for `k ≤ -2`.
-/

public section

open Set Topology AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb TopComb.Nerve
open TopComb.Carriers TopComb.HomotopyLemmas TauCeti
open scoped ContinuousMap

universe u v

namespace TopologicalMethods

/-- **The definition of the nerve** (p. 1849): a finite set `J` of indices is a face if and only if
it is nonempty and the sets `A i` with `i ∈ J` have a common point. -/
theorem section_10_mem_nerve {I X : Type*} {A : I → Set X} (hA : ∀ i, (A i).Nonempty)
    {J : Finset I} : J ∈ nerve A hA ↔ J.Nonempty ∧ (⋂ i ∈ J, A i).Nonempty :=
  mem_nerve_iff

/-- **Theorem 10.6 (i)** (nerve theorem, p. 1850): let a simplicial complex `Δ` be the union of a
family of nonempty subcomplexes `Δᵢ` such that every nonempty intersection of finitely many of them
is contractible. Then `Δ` and the nerve of the family are homotopy equivalent. The covering need not
be locally finite. -/
theorem theorem_10_6_i {V I : Type*} (Δ : AbstractSimplicialComplex V)
    (A : I → PreAbstractSimplicialComplex V) (hA : ∀ i, A i ≤ Δ.toPreAbstractSimplicialComplex)
    (hne : ∀ i, (poly Δ (A i)).Nonempty) (hcover : ⋃ i, poly Δ (A i) = univ)
    (hcontr : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, poly Δ (A i)).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, poly Δ (A i))) :
    Nonempty (Δ.Realization ≃ₕ (nerve (fun i => poly Δ (A i)) hne).Realization) :=
  nonempty_homotopyEquiv_nerve_of_cover Δ A hA hne hcover hcontr

/-- **Theorem 10.6 (i) for cell complexes** (nerve theorem, p. 1850): let a CW complex `X`, regular
or not, be the union of a family of nonempty subcomplexes `Aᵢ` such that every nonempty intersection
of finitely many of them is contractible. Then `X` and the nerve of the family are homotopy
equivalent. The covering need not be locally finite. -/
theorem theorem_10_6_i_cell_complexes {X I : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (A : I → CWComplex.Subcomplex (univ : Set X))
    (hne : ∀ i, (A i : Set X).Nonempty) (hcover : ⋃ i, (A i : Set X) = univ)
    (hcontr : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, (A i : Set X)).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, (A i : Set X))) :
    Nonempty (X ≃ₕ (nerve (fun i => (A i : Set X)) hne).Realization) :=
  let ⟨p, q, _⟩ := exists_homotopyEquiv_nerve_of_subcomplexes A hne hcover hcontr
  ⟨p.symm.trans q⟩

/-- **A case of Theorem 10.6 (ii)** (nerve theorem, p. 1850): let a simplicial complex `Δ` be the
union of finitely many nonempty subcomplexes `Δᵢ` such that every nonempty intersection of `t` of
them is `(k - t + 1)`-connected. Then `Δ` is `k`-connected if and only if the nerve of the family is
`k`-connected. The complex may be infinite; the theorem allows also infinite families and regular
cell complexes. -/
theorem theorem_10_6_ii_finite {V I : Type} [Finite I] {Δ : AbstractSimplicialComplex V}
    (A : I → PreAbstractSimplicialComplex V) (hA : ∀ i, A i ≤ Δ.toPreAbstractSimplicialComplex)
    (hne : ∀ i, (A i).faces.Nonempty) (hcover : ∀ σ ∈ Δ, ∃ i, σ ∈ A i) {k : ℤ}
    (hconn : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, (A i).faces).Nonempty →
      ConnGE (Poly (⨅ i ∈ J, A i)) (k - J.card + 1)) :
    ConnGE Δ.Realization k ↔ ConnGE (nerve (fun i => (A i).faces) hne).Realization k := by
  classical
  exact connGE_realization_iff_nerve hA hcover hne fun J hJ =>
    hconn J (mem_nerve_iff.1 hJ).1 (mem_nerve_iff.1 hJ).2

/-- **Theorem 10.7 for open sets** (nerve theorem, p. 1850): let `X` be a triangulable space, that
is, homeomorphic to the realization of a simplicial complex, and let `X` be the union of a family of
nonempty open subsets such that every nonempty intersection of finitely many of them is
contractible. Then `X` and the nerve of the family are homotopy equivalent. The family need not be
locally finite. -/
theorem theorem_10_7_open {X : Type u} [TopologicalSpace X] {V : Type*}
    (Δ : AbstractSimplicialComplex V) (e : X ≃ₜ Δ.Realization) {I : Type v} (A : I → Set X)
    (hne : ∀ i, (A i).Nonempty) (hopen : ∀ i, IsOpen (A i)) (hcover : ⋃ i, A i = univ)
    (hcontr : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    Nonempty (X ≃ₕ (nerve A hne).Realization) :=
  nonempty_homotopyEquiv_nerve_of_triangulable Δ e A hne hopen hcover hcontr

/-- **A version of Theorem 10.7 for closed sets** (nerve theorem, p. 1850): let `X` be the union of
finitely many nonempty closed subsets such that every nonempty intersection of them is contractible
and has the homotopy extension property in `X`. Then `X` and the nerve of the family are homotopy
equivalent. The space `X` is arbitrary. For triangulable spaces the homotopy extension property is not
needed: `theorem_10_7_closed`. -/
theorem theorem_10_7_closed_cofibrations {X : Type u} [TopologicalSpace X] {I : Type v} [Finite I]
    (A : I → Set X) (hne : ∀ i, (A i).Nonempty) (hclosed : ∀ i, IsClosed (A i))
    (hcover : ⋃ i, A i = univ)
    (hext : ∀ J : Finset I, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, A i))
    (hcontr : ∀ J : Finset I, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    Nonempty (X ≃ₕ (nerve A hne).Realization) :=
  let ⟨e, _⟩ := exists_homotopyEquiv_nerve_of_isClosed hne hclosed hcover hext hcontr
  ⟨e⟩

/-- **Theorem 10.7 for closed convex sets** (nerve theorem, p. 1850): the union of finitely many
closed convex subsets of a finite-dimensional real normed space is homotopy equivalent to the nerve
of the family. The sets that are empty are not vertices of the nerve. -/
theorem theorem_10_7_closed_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Type*} [Finite I] (A : I → Set E) (hclosed : ∀ i, IsClosed (A i))
    (hconv : ∀ i, Convex ℝ (A i)) :
    Nonempty (↥(⋃ i, A i) ≃ₕ Poly (PreAbstractSimplicialComplex.nerve univ A)) :=
  nonempty_homotopyEquiv_iUnion_of_convex hclosed hconv

/-- **Theorem 10.9** (bipartite relation theorem, p. 1851): let `E` be the relation of adjacency of
a bipartite graph with the vertex classes `V₀` and `V₁`. Let the faces of `Δ₀` be the nonempty
finite subsets of `V₀` with a common neighbor in `V₁`, and let the faces of `Δ₁` be the nonempty
finite subsets of `V₁` with a common neighbor in `V₀`. Then `Δ₀` and `Δ₁` are homotopy
equivalent. The graph may have isolated vertices. -/
theorem theorem_10_9 {V₀ V₁ : Type*} (E : V₀ → V₁ → Prop) {Δ₀ : PreAbstractSimplicialComplex V₀}
    {Δ₁ : PreAbstractSimplicialComplex V₁}
    (h₀ : ∀ σ : Finset V₀, σ ∈ Δ₀ ↔ σ.Nonempty ∧ ∃ y, ∀ x ∈ σ, E x y)
    (h₁ : ∀ σ : Finset V₁, σ ∈ Δ₁ ↔ σ.Nonempty ∧ ∃ x, ∀ y ∈ σ, E x y) :
    Nonempty (Poly Δ₀ ≃ₕ Poly Δ₁) :=
  nonempty_homotopyEquiv_of_bipartite E h₀ h₁

end TopologicalMethods
