module

public import TopComb.Evasive.Disconnected
public import TopComb.Evasive.MonotoneMapCollapse
public import TopComb.Hom.EdgeNeighborhood
public import TopComb.Hom.NeighborhoodInvolution
public import TopComb.Morse.LatticeComplex

/-!
# Simple homotopy types of `Hom`, neighbourhood, Lovász and crosscut complexes

D. N. Kozlov, *Simple homotopy types of Hom-complexes, neighborhood complexes, Lovász complexes, and
atom crosscut complexes*, arXiv:math/0503613.

A graph on a finite set `V` is given by a symmetric relation `r`, so that loops are allowed. The
simplices of the neighbourhood complex `N(G)` are the nonempty sets of vertices with a common
neighbour (`relNeighborhoodPre r`), and `N(A)` is the set of common neighbours of `A`. For a finite
lattice `L` let `L̄` be the poset of the elements different from `⊥` and `⊤`.

* `TopComb.loComplex r`: the Lovász complex `Lo(G)`, the subcomplex of the barycentric subdivision
  `Bd N(G)` that consists of the chains of simplices of the form `N(A)`.
* `TopComb.collapsesTo_loComplex` (Theorem 4.4): `Bd N(G)` collapses onto `Lo(G)`;
  `TopComb.sameSimpleHomotopyType_loComplex` is the consequence for simple homotopy types.
* `TopComb.collapsesTo_orderComplex_of_isAtomistic` (Theorem 5.2 (a)),
  `TopComb.collapsesTo_joinsOfAtoms` (Theorem 5.2 (b)),
  `TopComb.sameSimpleHomotopyType_crosscutComplex` (Theorem 5.2): the atom crosscut complex `Γ(L)`
  and the order complex `Δ(L̄)`.
* `TopComb.collapsesTo_partitions_of_disconnectedGraphs` (Corollary 5.5): the complex of
  disconnected graphs and the partition lattice.
* `TopComb.collapsesTo_orderComplex_of_bounded_below` (Theorem 6.4): the complex `J(L)` of the sets
  with a lower bound different from `⊥` collapses onto `Δ(L̄)`.
* `TopComb.sameSimpleHomotopyType_hom_edge` (Theorem 7.2): `Hom(K₂, G)` and `N(G)` have the same
  simple homotopy type.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open TauCeti.PreAbstractSimplicialComplex TopComb.Nerve

namespace TopComb

/-! ### The neighbourhood complex and the Lovász complex -/

section Neighborhood

variable {V : Type*} [Fintype V] (r : V → V → Prop) [DecidableRel r] [Std.Symm r]

/-- The **Lovász complex** `Lo(G)` of a graph `G`, given by a symmetric relation: the subcomplex of
the barycentric subdivision of the neighbourhood complex `N(G)` that consists of the chains of
simplices of the form `N(A)`, where `A` is a simplex of `N(G)` and `N(A)` is the set of common
neighbours of `A`. -/
noncomputable def loComplex : PreAbstractSimplicialComplex (Face (relNeighborhoodPre r)) :=
  fullSub (barycentricSubdivision (relNeighborhoodPre r)).toPreAbstractSimplicialComplex
    (Set.range (commonNeighborsFace r))

/-- The simplices of the Lovász complex are the nonempty finite chains of simplices `N(A)`. -/
theorem mem_loComplex {σ : Finset (Face (relNeighborhoodPre r))} :
    σ ∈ loComplex r ↔ σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set (Face (relNeighborhoodPre r))) ∧
      ∀ A ∈ σ, ∃ B, commonNeighborsFace r B = A :=
  (and_congr_left' mem_orderComplex_iff).trans and_assoc

/-- **The neighbourhood complex and the Lovász complex**: D. N. Kozlov, *Simple homotopy types of
Hom-complexes, neighborhood complexes, Lovász complexes, and atom crosscut complexes*, Theorem 4.4
(arXiv:math/0503613). For every finite graph `G`, the barycentric subdivision of `N(G)` collapses
onto `Lo(G)`. -/
theorem collapsesTo_loComplex :
    CollapsesTo (barycentricSubdivision (relNeighborhoodPre r)).toPreAbstractSimplicialComplex
      (loComplex r) := by
  let φ : Face (relNeighborhoodPre r) →o Face (relNeighborhoodPre r) :=
    ⟨commonNeighborsFace r ∘ commonNeighborsFace r,
      (commonNeighborsFace_antitone r).comp (commonNeighborsFace_antitone r)⟩
  exact collapsesTo_orderComplex_of_monotoneMap (φ := φ)
    (fun A => Or.inr (subset_commonNeighbors_commonNeighbors A.1))
    (fun A hA => ⟨commonNeighborsFace r A, hA⟩) (Set.toFinite _) fun _ _ => Set.toFinite _

/-- D. N. Kozlov, *Simple homotopy types of Hom-complexes, neighborhood complexes, Lovász complexes,
and atom crosscut complexes*, Theorem 4.4, last clause (arXiv:math/0503613): `N(G)` and `Lo(G)` have
the same simple homotopy type. -/
theorem sameSimpleHomotopyType_loComplex :
    SameSimpleHomotopyType (relNeighborhoodPre r) (loComplex r) := by
  classical
  exact (sameSimpleHomotopyType_barycentricSubdivision (Set.toFinite _)).trans
    (.of_collapsesTo finite_faces_orderComplex (collapsesTo_loComplex r))

omit [Fintype V] [DecidableRel r] in
/-- **`Hom(K₂, G)` and the neighbourhood complex**: D. N. Kozlov, *Simple homotopy types of
Hom-complexes, neighborhood complexes, Lovász complexes, and atom crosscut complexes*, Theorem 7.2
(arXiv:math/0503613). For every finite graph `G`, the complexes `Hom(K₂, G)` and `N(G)` have the
same simple homotopy type. The polyhedral complex `Hom(K₂, G)` is represented by its barycentric
subdivision, the order complex of its poset of cells. -/
theorem sameSimpleHomotopyType_hom_edge [Finite V] :
    SameSimpleHomotopyType
      (orderComplex (HomCell (⊤ : SimpleGraph (Fin 2)).Adj r)).toPreAbstractSimplicialComplex
      (relNeighborhoodPre r) :=
  HomCell.sameSimpleHomotopyType_edge r

end Neighborhood

/-! ### Crosscut complexes -/

section Lattice

variable (L : Type*) [Lattice L] [BoundedOrder L] [Finite L]

/-- **The crosscut complex of an atomic lattice**: D. N. Kozlov, *Simple homotopy types of
Hom-complexes, neighborhood complexes, Lovász complexes, and atom crosscut complexes*, Theorem
5.2 (a) (arXiv:math/0503613). Let `L` be a finite lattice in which every element is a join of atoms.
The barycentric subdivision of `Γ(L)` collapses onto the copy of `Δ(L̄)` given by the embedding of
`L̄` into the face poset of `Γ(L)` that sends `x` to the set of the atoms below `x`. -/
theorem collapsesTo_orderComplex_of_isAtomistic [IsAtomistic L]
    [DecidableEq (Face (crosscutComplex L))] :
    ∃ e : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} ↪o Face (crosscutComplex L), (∀ x a, a ∈ (e x).1 ↔ a.1 ≤ x.1) ∧
      CollapsesTo (barycentricSubdivision (crosscutComplex L)).toPreAbstractSimplicialComplex
        ((orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex.map e) := by
  have hQ : ∀ x, x ∈ {x : L | x ≠ ⊥ ∧ x ≠ ⊤} ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x := fun x =>
    ⟨fun h => ⟨h.1, h.2, isAtomistic_iff_forall_isJoinOfAtoms.1 inferInstance x⟩,
      fun h => ⟨h.1, h.2.1⟩⟩
  refine ⟨atomsBelowEmbedding hQ, fun x a => mem_atomsBelow, ?_⟩
  rw [map_orderComplex_eq_fullSub]
  exact (closureRetraction_atomsBelow hQ).collapsesTo

/-- **The crosscut complex of a finite lattice**: D. N. Kozlov, *Simple homotopy types of
Hom-complexes, neighborhood complexes, Lovász complexes, and atom crosscut complexes*, Theorem
5.2 (b) (arXiv:math/0503613). Let `L̄_a` be the poset of all joins of atoms different from `⊥` and
`⊤`. The barycentric subdivision of `Γ(L)` collapses onto the copy of `Δ(L̄_a)` given by the
embedding that sends `x` to the set of the atoms below `x`, and `Δ(L̄)` collapses onto its
subcomplex `Δ(L̄_a)`. -/
theorem collapsesTo_joinsOfAtoms [DecidableEq (Face (crosscutComplex L))] :
    (∃ e : {x : L | x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x} ↪o Face (crosscutComplex L),
      (∀ x a, a ∈ (e x).1 ↔ a.1 ≤ x.1) ∧
      CollapsesTo (barycentricSubdivision (crosscutComplex L)).toPreAbstractSimplicialComplex
        ((orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤ ∧
          IsJoinOfAtoms x}).toPreAbstractSimplicialComplex.map e)) ∧
    CollapsesTo (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex
      (fullSub (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex
        {x | IsJoinOfAtoms x.1}) := by
  have hQ : ∀ x, x ∈ {x : L | x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x} ↔
    x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x := fun x => Iff.rfl
  refine ⟨⟨atomsBelowEmbedding hQ, fun x a => mem_atomsBelow, ?_⟩, ?_⟩
  · rw [map_orderComplex_eq_fullSub]
    exact (closureRetraction_atomsBelow hQ).collapsesTo
  · have hrange : Set.range (joinOfAtomsInclusion hQ) =
        {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} | IsJoinOfAtoms x.1} := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.2.2, fun h => ⟨⟨x.1, x.2.1, x.2.2, h⟩, rfl⟩⟩
    exact hrange ▸ (closureRetraction_atomSup hQ).collapsesTo

/-- **The crosscut complex and the lattice**: D. N. Kozlov, *Simple homotopy types of Hom-complexes,
neighborhood complexes, Lovász complexes, and atom crosscut complexes*, Theorem 5.2
(arXiv:math/0503613). For every finite lattice `L`, the atom crosscut complex `Γ(L)` and the order
complex `Δ(L̄)` have the same simple homotopy type. -/
theorem sameSimpleHomotopyType_crosscutComplex :
    SameSimpleHomotopyType (crosscutComplex L)
      (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex := by
  classical
  have hQ : ∀ x, x ∈ {x : L | x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x} ↔
    x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x := fun x => Iff.rfl
  exact (sameSimpleHomotopyType_barycentricSubdivision (Set.toFinite _)).trans
    ((closureRetraction_atomsBelow hQ).collapseRetraction.sameSimpleHomotopyType.trans
      (closureRetraction_atomSup hQ).collapseRetraction.sameSimpleHomotopyType.symm)

/-- **The complex of sets bounded from below**: D. N. Kozlov, *Simple homotopy types of
Hom-complexes, neighborhood complexes, Lovász complexes, and atom crosscut complexes*, Theorem 6.4
(arXiv:math/0503613). For a finite lattice `L` let `J(L)` be the complex whose simplices are the
nonempty subsets of `L̄` with a lower bound different from `⊥`. Then `J(L)` collapses onto its
subcomplex `Δ(L̄)`. -/
theorem collapsesTo_orderComplex_of_bounded_below :
    CollapsesTo (boundedComplex L).toPreAbstractSimplicialComplex
      (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex :=
  boundedComplex_collapsesTo L

end Lattice

/-- **Disconnected graphs and partitions**: D. N. Kozlov, *Simple homotopy types of Hom-complexes,
neighborhood complexes, Lovász complexes, and atom crosscut complexes*, Corollary 5.5
(arXiv:math/0503613). The barycentric subdivision of the complex of disconnected graphs on `n`
labelled vertices collapses onto the copy of the order complex of the proper part of the partition
lattice `Π_n` given by the embedding that sends a partition to the graph whose components are the
complete graphs on the blocks. -/
theorem collapsesTo_partitions_of_disconnectedGraphs (n : ℕ)
    [DecidableEq (Face (disconnectedGraphComplex (Fin n)))] :
    ∃ e : {s : Setoid (Fin n) | s ≠ ⊥ ∧ s ≠ ⊤} ↪o Face (disconnectedGraphComplex (Fin n)),
      (∀ s i j, s(i, j) ∈ (e s).1 ↔ i ≠ j ∧ s.1 i j) ∧
      CollapsesTo
        (barycentricSubdivision (disconnectedGraphComplex (Fin n))).toPreAbstractSimplicialComplex
        ((orderComplex {s : Setoid (Fin n) |
          s ≠ ⊥ ∧ s ≠ ⊤}).toPreAbstractSimplicialComplex.map e) := by
  refine ⟨blockEdgesEmbedding, fun s i j => mk_mem_blockEdges, ?_⟩
  rw [map_orderComplex_eq_fullSub]
  exact closureRetraction_disconnectedGraphs.collapsesTo

end TopComb
