module

public import CombinatorialAlgebraicTopology.Chapter13.Section2MonotoneMaps
public import TopComb.Evasive.ClosureMatching
public import TopComb.Evasive.Disconnected
public import TopComb.Hom.NeighborhoodInvolution
public import TopComb.Morse.PartitionLattice

/-!
# Chapter 13, Section 2: applications of closure operators

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.2, pp. 234–236: Items 13.13–13.19 and
the summary on p. 236.

The poset of faces `F(X)` of a complex `X` is `Face X`, and the barycentric subdivision `Bd(X)` is
the order complex of `F(X)`, `barycentricSubdivision X`. For a lattice `L` the poset `L̄` is
`properPart L`, the set of the elements different from the least and the largest one. The statement
that `Bd(X)` collapses onto `Δ(Q)` is formulated with an explicit embedding `e` of `Q` into `F(X)`:
the complex `Bd(X)` collapses onto the subcomplex `e(Δ(Q))`.

* An edge with the ends `i` and `j` is the unordered pair `s(i, j)`; `[n]` is `Fin n`; the lattice
  `Π_n` of the set partitions of `[n]` is the lattice `Setoid (Fin n)` of the equivalence relations.
* A graph is given by a symmetric relation `r` on a finite set, so that loops are allowed; `N(G)` is
  `relNeighborhoodPre r`, the map `N` is `commonNeighborsFace r`.
* The complex `Γ(L)` is `crosscutComplex L`. Atomic lattices in the sense of the book are called
  atomistic in Mathlib.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex TauCeti.SetLike TopComb TopComb.Nerve

namespace CombinatorialAlgebraicTopology

/-! ### The matching for Theorem 13.12 -/

section Matching

variable {P : Type*} [PartialOrder P] [DecidableEq P]

/-- **Remark 13.13** (p. 234). Let `φ` be a descending closure operator. There is an acyclic
matching on the poset of the chains of `P` whose critical elements are the chains in `φ(P)`. If `m`
is the smallest element outside `φ(P)` of a chain `σ`, and `φ(m)` is not in `σ`, then `σ` is matched
with `σ ∪ {φ(m)}`, and these are all pairs. The poset may be infinite. -/
theorem remark_13_13 {φ : P →o P} (h : IsDescendingClosureOperator φ) :
    ∃ M : PosetMatching (Face (orderComplex P).toPreAbstractSimplicialComplex), M.IsAcyclic ∧
      (∀ σ, σ ∈ M.critical ↔ (σ.1 : Set P) ⊆ Set.range φ) ∧
      ∀ σ τ, (σ, τ) ∈ M.pairs ↔ ∃ m ∈ σ.1, m ∉ Set.range φ ∧
        (∀ y ∈ σ.1, y ∉ Set.range φ → m ≤ y) ∧ φ m ∉ σ.1 ∧ τ.1 = insert (φ m) σ.1 := by
  refine ⟨closureMatching φ h.idem h.le, isAcyclic_closureMatching,
    fun σ => critical_closureMatching, fun σ τ => ⟨?_, ?_⟩⟩
  · rintro ⟨hσ, hτ⟩
    obtain ⟨h₁, h₂⟩ := mem_lower_closureMatching.1 hσ
    obtain ⟨hm, hmφ, hmin⟩ := leastMoved_spec h₁
    exact ⟨_, hm, hmφ, hmin, h₂, (congrArg Subtype.val hτ).symm.trans (up_closureMatching hσ)⟩
  · rintro ⟨m, hm, hmφ, hmin, hφm, hτ⟩
    have e := leastMoved_eq hm hmφ hmin
    have hσ : σ ∈ (closureMatching φ h.idem h.le).lower :=
      mem_lower_closureMatching.2 ⟨fun hsub => hmφ (hsub hm), e.symm ▸ hφm⟩
    exact ⟨hσ, Subtype.ext ((up_closureMatching hσ).trans (e.symm ▸ hτ.symm))⟩

/-- **Remark 13.13** (p. 234), the other elements: if `φ(m)` is in `σ`, then `σ ∖ {φ(m)}` is a chain
that is matched with `σ`, and `φ(m)` is the element of `σ` just before `m`. In the notation of the
book `m = x_i` and `φ(m) = x_{i-1}`. -/
theorem remark_13_13_erase {φ : P →o P} (h : IsDescendingClosureOperator φ)
    {σ : Face (orderComplex P).toPreAbstractSimplicialComplex} {m : P} (hm : m ∈ σ.1)
    (hmφ : m ∉ Set.range φ) (hmin : ∀ y ∈ σ.1, y ∉ Set.range φ → m ≤ y) (hφm : φ m ∈ σ.1) :
    (φ m < m ∧ ∀ y ∈ σ.1, y < m → y ≤ φ m) ∧
      ∃ hmem : σ.1.erase (φ m) ∈ (orderComplex P).toPreAbstractSimplicialComplex,
        (⟨_, hmem⟩, σ) ∈ (closureMatching φ h.idem h.le).pairs := by
  have e := leastMoved_eq hm hmφ hmin
  refine ⟨⟨lt_of_le_of_ne (h.le m) fun e => hmφ ⟨_, e⟩, fun y hy hym => ?_⟩, ?_⟩
  · obtain ⟨z, rfl⟩ := not_not.1 fun hy' => (hmin y hy hy').not_gt hym
    exact h.idem z ▸ φ.monotone hym.le
  · have := erase_mem_pairs_closureMatching (hidem := h.idem) (hle := h.le)
      (fun hsub => hmφ (hsub hm)) (σ := σ) (e.symm ▸ hφm)
    simpa only [e] using this

omit [DecidableEq P] in
/-- **Remark 13.13** (p. 234), the conclusion: discrete Morse theory gives another proof of Theorem
13.12. It is enough that only finitely many chains are not contained in `φ(P)`. -/
theorem remark_13_13_collapse {φ : P →o P} (h : IsDescendingClosureOperator φ)
    (hfin : {σ : Finset P | σ ∈ orderComplex P ∧ ¬ (σ : Set P) ⊆ Set.range φ}.Finite) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) :=
  collapsesTo_range_of_closureMatching φ h.idem h.le hfin

end Matching

/-! ### Application 1: disconnected graphs -/

/-- The poset `L̄` of the elements of `L` different from `0̂` and `1̂`. -/
abbrev properPart (L : Type*) [PartialOrder L] [BoundedOrder L] : Set L := {x | x ≠ ⊥ ∧ x ≠ ⊤}

/-- **Definition 13.14** (p. 234). The simplicial complex `DG_n` of the disconnected graphs with the
vertex set `[n]`. -/
abbrev DG (n : ℕ) : PreAbstractSimplicialComplex (Sym2 (Fin n)) := disconnectedGraphComplex (Fin n)

/-- **Definition 13.14** (p. 234). The simplices of `DG_n` are the nonempty sets of pairs `(i, j)`
with `i < j` that form a graph with at least two connected components. -/
theorem definition_13_14 {n : ℕ} {S : Finset (Sym2 (Fin n))} :
    S ∈ DG n ↔ S.Nonempty ∧ (∀ e ∈ S, ∃! p : Fin n × Fin n, p.1 < p.2 ∧ e = s(p.1, p.2)) ∧
      2 ≤ Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).ConnectedComponent := by
  rw [mem_disconnectedGraphComplex]
  refine and_congr_right' (and_congr (forall₂_congr fun e _ => ?_) ?_)
  · induction e with | h a b => ?_
    rw [Sym2.mk_isDiag_iff]
    constructor
    · intro hab
      rcases lt_or_gt_of_ne hab with h | h
      · refine ⟨(a, b), ⟨h, rfl⟩, ?_⟩
        rintro ⟨c, d⟩ ⟨hcd, e⟩
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, (h.asymm hcd).elim]
      · refine ⟨(b, a), ⟨h, Sym2.eq_swap⟩, ?_⟩
        rintro ⟨c, d⟩ ⟨hcd, e⟩
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [(h.asymm hcd).elim, rfl]
    · rintro ⟨⟨c, d⟩, ⟨hcd, e⟩, -⟩ rfl
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact lt_irrefl _ hcd
  · rw [Nat.succ_le_iff, Finite.one_lt_card_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
      not_iff_not]
    exact ⟨fun h => h.subsingleton_connectedComponent, fun h a b =>
      SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)⟩

/-- **Definition 13.14** (p. 234), the vertices: for `n ≥ 3` every edge is a vertex of `DG_n`. (For
`n = 2` the graph with one edge is connected.) -/
theorem definition_13_14_vertices {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i < j) :
    {s(i, j)} ∈ DG n := by
  refine mem_disconnectedGraphComplex.2 ⟨Finset.singleton_nonempty _, fun e he h => ?_, fun h => ?_⟩
  · rw [Finset.mem_singleton.1 he, Sym2.mk_isDiag_iff] at h
    exact hij.ne h
  · -- a third vertex has no neighbour
    obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset (Fin n)) := by
      by_contra! hall
      have := Finset.card_le_card (fun k _ => hall k : (Finset.univ : Finset (Fin n)) ⊆ {i, j})
      have h₂ := Finset.card_le_two (a := i) (b := j)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨w⟩ := h k i
    cases w with
    | nil => exact hk.1 rfl
    | cons hadj _ =>
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_singleton] at hadj
      rcases Sym2.eq_iff.1 hadj.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hk.1 rfl, hk.2 rfl]

/-- **Proposition 13.15** (p. 234), the closure operator: there is an ascending closure operator on
the poset of disconnected graphs that sends a graph to its transitive closure; its image is the
image of an embedding of the poset `Π̄_n` that sends a partition to the graph whose connected
components are the complete graphs on the blocks. -/
theorem proposition_13_15_operator (n : ℕ) :
    ∃ φ : Face (DG n) →o Face (DG n), IsAscendingClosureOperator φ ∧
      (∀ S i j, s(i, j) ∈ (φ S).1 ↔ i ≠ j ∧
        (SimpleGraph.fromEdgeSet (S.1 : Set (Sym2 (Fin n)))).Reachable i j) ∧
      ∃ e : properPart (Setoid (Fin n)) ↪o Face (DG n), Set.range φ = Set.range e ∧
        ∀ r i j, s(i, j) ∈ (e r).1 ↔ i ≠ j ∧ r.1 i j := by
  have h := closureRetraction_disconnectedGraphs (V := Fin n)
  refine ⟨(blockEdgesEmbedding (V := Fin n) : _ →o Face (DG n)).comp componentHom,
    ⟨fun S => congrArg blockEdgesEmbedding (h.left_inv _), fun S e he => ?_⟩,
    fun S i j => mk_mem_blockEdges (r := (componentHom S).1), blockEdgesEmbedding, ?_,
    fun r i j => mk_mem_blockEdges⟩
  · induction e with | h a b => ?_
    have hne : a ≠ b := fun h => S.2.2.1 _ he (Sym2.mk_isDiag_iff.2 h)
    exact mk_mem_blockEdges.2 ⟨hne, ((SimpleGraph.fromEdgeSet_adj _).2 ⟨he, hne⟩).reachable⟩
  · exact Set.Subset.antisymm (fun _ ⟨S, hS⟩ => hS ▸ ⟨_, rfl⟩)
      fun _ ⟨r, hr⟩ => ⟨blockEdgesEmbedding r, hr ▸ congrArg blockEdgesEmbedding (h.left_inv r)⟩

/-- **Proposition 13.15** (p. 234). The complex `Bd(DG_n)` collapses onto the copy of the order
complex `Δ(Π̄_n)` that is given by the embedding of `Π̄_n` into `F(DG_n)` which sends a partition to
the graph whose connected components are the complete graphs on the blocks. This holds for all `n`;
the book assumes `n ≥ 3`. -/
theorem proposition_13_15 (n : ℕ) [DecidableEq (Face (DG n))] :
    ∃ e : properPart (Setoid (Fin n)) ↪o Face (DG n),
      (∀ r i j, s(i, j) ∈ (e r).1 ↔ i ≠ j ∧ r.1 i j) ∧
      CollapsesTo (barycentricSubdivision (DG n)).toPreAbstractSimplicialComplex
        ((orderComplex (properPart (Setoid (Fin n)))).toPreAbstractSimplicialComplex.map e) := by
  refine ⟨blockEdgesEmbedding, fun r i j => mk_mem_blockEdges, ?_⟩
  rw [map_orderComplex_eq_fullSub]
  exact closureRetraction_disconnectedGraphs.collapsesTo

/-- **Proposition 13.15** (p. 234), a stronger form: the collapse is an NE-reduction. -/
theorem proposition_13_15_neReducesTo (n : ℕ) [DecidableEq (Face (DG n))] :
    NEReducesTo (barycentricSubdivision (DG n)).toPreAbstractSimplicialComplex
      ((orderComplex (properPart (Setoid (Fin n)))).toPreAbstractSimplicialComplex.map
        blockEdgesEmbedding) := by
  rw [map_orderComplex_eq_fullSub]
  exact closureRetraction_disconnectedGraphs.neReducesTo

/-- **Proposition 13.15** (p. 234), the consequence for the homotopy type: the realizations of
`Bd(DG_n)` and of `Δ(Π̄_n)` are homotopy equivalent. -/
theorem proposition_13_15_homotopyEquiv (n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (barycentricSubdivision (DG n)))
      (Realization (orderComplex (properPart (Setoid (Fin n)))))) := by
  classical
  exact ⟨(closureRetraction_disconnectedGraphs (V := Fin n)).homotopyRetraction.homotopyEquiv⟩

/-- **Proposition 13.15** (p. 234), the last clause, with the number of the spheres from Theorem
11.18: for `n ≥ 3` the realization of `Bd(DG_n)` is homotopy equivalent to a wedge of `(n - 1)!`
spheres of dimension `n - 3`. -/
theorem proposition_13_15_sphereBouquet {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (barycentricSubdivision (DG n)))
      (TopCat.sphereBouquet (n - 1).factorial (n - 3))) := by
  obtain ⟨e⟩ := proposition_13_15_homotopyEquiv n
  have hc : 3 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  have h := nonempty_homotopyEquiv_sphereBouquet_properPartition hc
  rw [Nat.card_fin] at h
  exact h.map e.trans

/-! ### Application 2: the neighbourhood complex and the Lovász complex -/

section Neighborhood

variable {V : Type*} [Fintype V] (r : V → V → Prop) [DecidableRel r] [Std.Symm r]

/-- The Lovász complex `Lo(G)` (Subsection 9.1.4 and p. 235): the subcomplex `Δ(N(F(N(G))))` of
`Bd(N(G))`, which consists of the chains of faces of the form `N(A)`. -/
noncomputable def Lo : PreAbstractSimplicialComplex (Face (relNeighborhoodPre r)) :=
  fullSub (barycentricSubdivision (relNeighborhoodPre r)).toPreAbstractSimplicialComplex
    (Set.range (commonNeighborsFace r))

/-- The text before **Proposition 13.16** (p. 235): `N²(A) ⊇ A` and `N³(A) = N(A)` for every set `A`
of vertices, `N` reverses inclusion, `N(F(N(G))) = N²(F(N(G)))`, and `N²` is an ascending closure
operator on `F(N(G))`. -/
theorem proposition_13_16_operator :
    (∀ A : Finset V, A ⊆ commonNeighbors r (commonNeighbors r A)) ∧
    (∀ A : Finset V, commonNeighbors r (commonNeighbors r (commonNeighbors r A)) =
      commonNeighbors r A) ∧
    Antitone (commonNeighborsFace r) ∧
    Set.range (commonNeighborsFace r) =
      Set.range (commonNeighborsFace r ∘ commonNeighborsFace r) ∧
    IsAscendingClosureOperator (P := Face (relNeighborhoodPre r))
      ⟨commonNeighborsFace r ∘ commonNeighborsFace r,
        (commonNeighborsFace_antitone r).comp (commonNeighborsFace_antitone r)⟩ := by
  refine ⟨subset_commonNeighbors_commonNeighbors, commonNeighbors_commonNeighbors_commonNeighbors,
    commonNeighborsFace_antitone r, Set.Subset.antisymm ?_ ?_, fun A => ?_, fun A => ?_⟩
  · rintro _ ⟨A, rfl⟩
    exact ⟨commonNeighborsFace r A, commonNeighborsFace_cube r A⟩
  · rintro _ ⟨A, rfl⟩
    exact ⟨_, rfl⟩
  · exact congrArg (commonNeighborsFace r) (commonNeighborsFace_cube r A)
  · exact subset_commonNeighbors_commonNeighbors A.1

/-- **Proposition 13.16** (p. 235). The simplicial complex `Bd(N(G))` collapses onto its subcomplex
`Lo(G)`, for every finite graph `G`, possibly with loops. -/
theorem proposition_13_16 :
    CollapsesTo (barycentricSubdivision (relNeighborhoodPre r)).toPreAbstractSimplicialComplex
      (Lo r) := by
  obtain ⟨-, -, -, hrange, h⟩ := proposition_13_16_operator r
  rw [Lo, hrange]
  exact theorem_13_12_ascending h

/-- **Proposition 13.16** (p. 235), a stronger form: the collapse is an NE-reduction. -/
theorem proposition_13_16_neReducesTo :
    NEReducesTo (barycentricSubdivision (relNeighborhoodPre r)).toPreAbstractSimplicialComplex
      (Lo r) := by
  obtain ⟨-, -, -, hrange, h⟩ := proposition_13_16_operator r
  rw [Lo, hrange]
  exact (remark_13_23_2_closure (Or.inr h)).2.2

/-- **Proposition 13.16** for a simple graph, whose neighbourhood complex is `neighborhoodPre G`. -/
theorem proposition_13_16_simpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    CollapsesTo (barycentricSubdivision (neighborhoodPre G)).toPreAbstractSimplicialComplex
      (Lo G.Adj) :=
  proposition_13_16 G.Adj

end Neighborhood

/-! ### Application 3: atom crosscut complexes -/

section Crosscut

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- **Definition 13.17** (p. 235). The simplices of the atom crosscut complex `Γ(L)` are the
nonempty finite sets of atoms whose join is different from `1̂`. -/
theorem definition_13_17 {σ : Finset {a : L // IsAtom a}} :
    σ ∈ crosscutComplex L ↔ σ.Nonempty ∧ σ.sup Subtype.val ≠ ⊤ := mem_crosscutComplex

/-- **Definition 13.17** (p. 235), the vertices: an atom is a vertex of `Γ(L)` if and only if it is
different from `1̂`. The largest element is an atom only if `L` has two elements. -/
theorem definition_13_17_vertices (a : {a : L // IsAtom a}) :
    {a} ∈ crosscutComplex L ↔ a.1 ≠ ⊤ := by
  rw [mem_crosscutComplex, Finset.sup_singleton]
  exact and_iff_right (Finset.singleton_nonempty a)

variable [Finite L]

/-- The definition before **Theorem 13.18** (p. 235): the finite lattices in which every element is
a join of atoms are the finite atomistic lattices of Mathlib. -/
theorem definition_13_17_atomic : IsAtomistic L ↔
    ∀ x : L, ∃ σ : Finset {a : L // IsAtom a}, σ.sup Subtype.val = x :=
  isAtomistic_iff_forall_isJoinOfAtoms

/-- **Theorem 13.18** (p. 235). Let `L` be a finite lattice in which every element is a join of
atoms. Then `Bd(Γ(L))` collapses onto the copy of `Δ(L̄)` that is given by the embedding of `L̄`
into `F(Γ(L))` which sends `x` to the set of the atoms below `x`. -/
theorem theorem_13_18 (hL : IsAtomistic L) [DecidableEq (Face (crosscutComplex L))] :
    ∃ e : properPart L ↪o Face (crosscutComplex L), (∀ x a, a ∈ (e x).1 ↔ a.1 ≤ x.1) ∧
      CollapsesTo (barycentricSubdivision (crosscutComplex L)).toPreAbstractSimplicialComplex
        ((orderComplex (properPart L)).toPreAbstractSimplicialComplex.map e) := by
  have hQ : ∀ x, x ∈ properPart L ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x := fun x =>
    ⟨fun h => ⟨h.1, h.2, isAtomistic_iff_forall_isJoinOfAtoms.1 hL x⟩, fun h => ⟨h.1, h.2.1⟩⟩
  refine ⟨atomsBelowEmbedding hQ, fun x a => mem_atomsBelow, ?_⟩
  rw [map_orderComplex_eq_fullSub]
  exact (closureRetraction_atomsBelow hQ).collapsesTo

/-- The poset `L̄_a` (p. 236) of the joins of atoms, without `0̂` and `1̂`. -/
def atomicPart (L : Type*) [Lattice L] [BoundedOrder L] : Set L :=
  {x | x ≠ ⊥ ∧ x ≠ ⊤ ∧ ∃ σ : Finset {a : L // IsAtom a}, σ.sup Subtype.val = x}

/-- **The summary on p. 236**, the first half, with the stronger NE-reduction. For every finite
lattice `L`, the complex `Bd(Γ(L))` collapses onto the copy of `Δ(L̄_a)` that is given by the
embedding of `L̄_a` into `F(Γ(L))` which sends `x` to the set of the atoms below `x`. -/
theorem theorem_13_18_summary_crosscut [DecidableEq (Face (crosscutComplex L))] :
    ∃ e : atomicPart L ↪o Face (crosscutComplex L), (∀ x a, a ∈ (e x).1 ↔ a.1 ≤ x.1) ∧
      CollapsesTo (barycentricSubdivision (crosscutComplex L)).toPreAbstractSimplicialComplex
        ((orderComplex (atomicPart L)).toPreAbstractSimplicialComplex.map e) ∧
      NEReducesTo (barycentricSubdivision (crosscutComplex L)).toPreAbstractSimplicialComplex
        ((orderComplex (atomicPart L)).toPreAbstractSimplicialComplex.map e) := by
  have hQ : ∀ x, x ∈ atomicPart L ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x := fun x => Iff.rfl
  refine ⟨atomsBelowEmbedding hQ, fun x a => mem_atomsBelow, ?_⟩
  rw [map_orderComplex_eq_fullSub]
  exact ⟨(closureRetraction_atomsBelow hQ).collapsesTo,
    (closureRetraction_atomsBelow hQ).neReducesTo⟩

/-- **The summary on p. 236**, the second half, with the stronger NE-reduction. For every finite
lattice `L`, the complex `Δ(L̄)` collapses onto `Δ(L̄_a)`. -/
theorem theorem_13_18_summary_lattice [DecidableEq (properPart L)] :
    ∃ e : atomicPart L ↪o properPart L, (∀ x, (e x : L) = x) ∧
      CollapsesTo (orderComplex (properPart L)).toPreAbstractSimplicialComplex
        ((orderComplex (atomicPart L)).toPreAbstractSimplicialComplex.map e) ∧
      NEReducesTo (orderComplex (properPart L)).toPreAbstractSimplicialComplex
        ((orderComplex (atomicPart L)).toPreAbstractSimplicialComplex.map e) := by
  have hQ : ∀ x, x ∈ atomicPart L ↔ x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsJoinOfAtoms x := fun x => Iff.rfl
  refine ⟨joinOfAtomsInclusion hQ, fun x => rfl, ?_⟩
  rw [map_orderComplex_eq_fullSub]
  exact ⟨(closureRetraction_atomSup hQ).collapsesTo, (closureRetraction_atomSup hQ).neReducesTo⟩

/-- The text after **Remark 13.19** (p. 236): the map `ψ` that sends `x` to the join of the atoms
below `x` is a descending closure operator on `L`, its image is the set `L_a` of all joins of atoms,
and `L_a` contains `0̂` and is closed under joins. -/
theorem remark_13_19_operator :
    ∃ ψ : L →o L, IsDescendingClosureOperator ψ ∧
      (∀ x, IsLUB {a | IsAtom a ∧ a ≤ x} (ψ x)) ∧ Set.range ψ = {x | IsJoinOfAtoms x} ∧
      IsJoinOfAtoms (⊥ : L) ∧ ∀ x y : L, IsJoinOfAtoms x → IsJoinOfAtoms y →
        IsJoinOfAtoms (x ⊔ y) := by
  refine ⟨⟨atomSup, atomSup_mono⟩, ⟨fun x => isJoinOfAtoms_iff.1 (isJoinOfAtoms_atomSup x),
    atomSup_le⟩, fun x => ⟨fun a ha => ?_, fun y hy => ?_⟩, range_atomSup, isJoinOfAtoms_bot,
    fun x y hx hy => hx.sup hy⟩
  · exact Finset.le_sup (f := Subtype.val) (b := ⟨a, ha.1⟩) (mem_atomsBelow.2 ha.2)
  · exact Finset.sup_le fun a ha => hy ⟨a.2, mem_atomsBelow.1 ha⟩

end Crosscut

/-- **Remark 13.19** (p. 236). The lattice `Π_n` is atomic; its atoms correspond to the edges, where
the edge with the ends `i` and `j` corresponds to the partition whose only block with more than one
element is `{i, j}`; and with this identification `DG_n = Γ(Π_n)`. -/
theorem remark_13_19 (n : ℕ) :
    IsAtomistic (Setoid (Fin n)) ∧
    ∃ e : {r : Setoid (Fin n) // IsAtom r} ≃ {e : Sym2 (Fin n) // ¬ e.IsDiag},
      (∀ (r : {r : Setoid (Fin n) // IsAtom r}) (i j : Fin n),
        r.1 i j ↔ i = j ∨ s(i, j) = (e r).1) ∧
      (crosscutComplex (Setoid (Fin n))).map (fun r => (e r).1) = DG n := by
  refine ⟨isAtomistic_setoid, edgeAtomEquiv.symm, fun r i j => ?_, map_crosscutComplex_setoid⟩
  obtain ⟨e, rfl⟩ := edgeAtomEquiv.surjective r
  rw [Equiv.symm_apply_apply]
  exact Iff.rfl

end CombinatorialAlgebraicTopology
