module

public import TopComb.Evasive.Crosscut
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Setoid.Basic

/-!
# Complexes of disconnected graphs and the partition lattice

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.2.2, pp. 234 and 236.

The edges of a graph on the vertex set `V` are elements of `Sym2 V` off the diagonal. The lattice of
the partitions of `V`, ordered by refinement, is the lattice `Setoid V` of equivalence relations;
the partition into one-element blocks is `⊥`, and the partition with one block is `⊤`.

* `TopComb.disconnectedGraphComplex V`: the nonempty finite sets of edges that form a disconnected
  graph on `V`.
* `TopComb.closureRetraction_disconnectedGraphs`: for finite `V`, the embedding that sends a
  partition different from `⊥` and `⊤` to the graph whose components are the complete graphs on the
  blocks, and the map that sends a graph to the partition into its components, form a closure
  retraction. So the barycentric subdivision of the complex of disconnected graphs collapses to a
  copy of the order complex of the proper part of the partition lattice.
* `TopComb.edgeAtomEquiv`: the edges correspond to the atoms of the partition lattice.
* `TopComb.isAtomistic_setoid`: the partition lattice is atomistic.
* `TopComb.map_crosscutComplex_setoid`: under the correspondence of edges and atoms, the complex of
  disconnected graphs is the atom crosscut complex of the partition lattice.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike

namespace TopComb

variable (V : Type*)

/-- **The complex of disconnected graphs** on the vertex set `V`: the vertices are the possible
edges, and the faces are the nonempty finite sets of edges that form a graph with at least two
connected components. -/
def disconnectedGraphComplex : PreAbstractSimplicialComplex (Sym2 V) where
  faces := {S | S.Nonempty ∧ (∀ e ∈ S, ¬ e.IsDiag) ∧
    ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Preconnected}
  isRelLowerSet_faces := fun _ hS => ⟨hS.1, fun _ hTS hT => ⟨hT, fun e he => hS.2.1 e (hTS he),
    fun h => hS.2.2 (h.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 hTS)))⟩⟩

variable {V}

/-- Membership in the complex of disconnected graphs. -/
theorem mem_disconnectedGraphComplex {S : Finset (Sym2 V)} :
    S ∈ disconnectedGraphComplex V ↔ S.Nonempty ∧ (∀ e ∈ S, ¬ e.IsDiag) ∧
      ¬ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Preconnected := Iff.rfl

/-! ### Graphs and partitions -/

/-- The partition into the components of `G` is finer than `r` if and only if adjacent vertices are
in the same block of `r`. -/
theorem reachableSetoid_le_iff {G : SimpleGraph V} {r : Setoid V} :
    G.reachableSetoid ≤ r ↔ ∀ a b, G.Adj a b → r a b := by
  refine ⟨fun h a b hab => h (SimpleGraph.Adj.reachable hab), fun h a b hab => ?_⟩
  obtain ⟨w⟩ := (hab : G.Reachable a b)
  induction w with
  | nil => exact r.refl _
  | cons hadj _ ih => exact r.trans (h _ _ hadj) ih

/-- The reachability relation is `⊤` if and only if any two vertices are connected. -/
theorem reachableSetoid_eq_top_iff {G : SimpleGraph V} :
    G.reachableSetoid = ⊤ ↔ G.Preconnected :=
  Setoid.eq_top_iff

/-- The graph whose edges join the different elements of each block of the partition `r`. Its
components are the complete graphs on the blocks. -/
def blockGraph (r : Setoid V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ r a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, r.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in `blockGraph r`. -/
theorem blockGraph_adj {r : Setoid V} {a b : V} : (blockGraph r).Adj a b ↔ a ≠ b ∧ r a b := Iff.rfl

/-- The components of the graph of a partition are its blocks. -/
@[simp] theorem reachableSetoid_blockGraph (r : Setoid V) : (blockGraph r).reachableSetoid = r := by
  refine le_antisymm (reachableSetoid_le_iff.2 fun _ _ h => h.2) fun a b h => ?_
  by_cases hab : a = b
  · exact hab ▸ (blockGraph r).reachableSetoid.refl a
  · exact SimpleGraph.Adj.reachable (G := blockGraph r) ⟨hab, h⟩

/-- The map `blockGraph` is an order embedding. -/
theorem blockGraph_le_iff {r r' : Setoid V} : blockGraph r ≤ blockGraph r' ↔ r ≤ r' := by
  refine ⟨fun h => ?_, fun h a b hab => ⟨hab.1, h hab.2⟩⟩
  rw [← reachableSetoid_blockGraph r]
  exact reachableSetoid_le_iff.2 fun a b hab => (h hab).2

variable [Finite V]

/-- The set of edges of the graph of a partition. -/
noncomputable def blockEdges (r : Setoid V) : Finset (Sym2 V) :=
  (Set.toFinite (blockGraph r).edgeSet).toFinset

/-- The set `blockEdges r` is the edge set of `blockGraph r`. -/
@[simp] theorem coe_blockEdges (r : Setoid V) :
    (blockEdges r : Set (Sym2 V)) = (blockGraph r).edgeSet := Set.Finite.coe_toFinset _

/-- Membership in `blockEdges r`. -/
theorem mk_mem_blockEdges {r : Setoid V} {a b : V} : s(a, b) ∈ blockEdges r ↔ a ≠ b ∧ r a b := by
  rw [← Finset.mem_coe, coe_blockEdges]
  exact Iff.rfl

/-- If `r` is neither `⊥` nor `⊤`, then `blockEdges r` is a disconnected graph with an edge. -/
theorem blockEdges_mem {r : Setoid V} (hbot : r ≠ ⊥) (htop : r ≠ ⊤) :
    blockEdges r ∈ disconnectedGraphComplex V := by
  refine ⟨?_, fun e he => ?_, ?_⟩
  · by_contra h
    refine hbot (le_bot_iff.1 fun a b hab => ?_)
    by_contra hne
    exact h ⟨_, mk_mem_blockEdges.2 ⟨hne, hab⟩⟩
  · rw [← Finset.mem_coe, coe_blockEdges] at he
    exact (blockGraph r).not_isDiag_of_mem_edgeSet he
  · rwa [coe_blockEdges, SimpleGraph.fromEdgeSet_edgeSet, ← reachableSetoid_eq_top_iff,
      reachableSetoid_blockGraph]

/-- The embedding of the poset of the partitions different from `⊥` and `⊤` into the poset of
disconnected graphs, which sends a partition to the graph whose components are the complete graphs
on the blocks. -/
noncomputable def blockEdgesEmbedding :
    {r : Setoid V | r ≠ ⊥ ∧ r ≠ ⊤} ↪o Face (disconnectedGraphComplex V) :=
  OrderEmbedding.ofMapLEIff (fun r => ⟨blockEdges r.1, blockEdges_mem r.2.1 r.2.2⟩) fun r r' => by
    change blockEdges r.1 ⊆ blockEdges r'.1 ↔ r.1 ≤ r'.1
    rw [← Finset.coe_subset, coe_blockEdges, coe_blockEdges, SimpleGraph.edgeSet_subset_edgeSet,
      blockGraph_le_iff]

/-- The values of `blockEdgesEmbedding`. -/
@[simp] theorem coe_blockEdgesEmbedding (r : {r : Setoid V | r ≠ ⊥ ∧ r ≠ ⊤}) :
    (blockEdgesEmbedding r).1 = blockEdges r.1 := rfl

omit [Finite V] in
/-- The map that sends a disconnected graph with at least one edge to the partition into its
components. -/
def componentHom : Face (disconnectedGraphComplex V) →o {r : Setoid V | r ≠ ⊥ ∧ r ≠ ⊤} where
  toFun S := ⟨(SimpleGraph.fromEdgeSet (S.1 : Set (Sym2 V))).reachableSetoid, fun h => by
    obtain ⟨⟨e, he⟩, hdiag, -⟩ := S.2
    induction e with | h a b => ?_
    have hadj : (SimpleGraph.fromEdgeSet (S.1 : Set (Sym2 V))).Adj a b :=
      (SimpleGraph.fromEdgeSet_adj _).2 ⟨he, fun e => hdiag _ he (Sym2.mk_isDiag_iff.2 e)⟩
    exact hadj.ne (h.le hadj.reachable), fun h => S.2.2.2 (reachableSetoid_eq_top_iff.1 h)⟩
  monotone' _ _ h := reachableSetoid_le_iff.2 fun _ _ hab =>
    (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 h) hab).reachable

omit [Finite V] in
/-- The values of `componentHom`. -/
@[simp] theorem coe_componentHom (S : Face (disconnectedGraphComplex V)) :
    (componentHom S : Setoid V) =
      (SimpleGraph.fromEdgeSet (S.1 : Set (Sym2 V))).reachableSetoid := rfl

/-- **Disconnected graphs and partitions.** The transitive closure is an ascending closure operator
on the poset of disconnected graphs with at least one edge. Its image is a copy of the poset of the
partitions different from `⊥` and `⊤`. -/
theorem closureRetraction_disconnectedGraphs :
    Nerve.ClosureRetraction (blockEdgesEmbedding (V := V)) componentHom := by
  refine .of_le (fun r => Subtype.ext ?_) fun S e he => ?_
  · rw [coe_componentHom, coe_blockEdgesEmbedding, coe_blockEdges, SimpleGraph.fromEdgeSet_edgeSet,
      reachableSetoid_blockGraph]
  · induction e with | h a b => ?_
    have hne : a ≠ b := fun h => S.2.2.1 _ he (Sym2.mk_isDiag_iff.2 h)
    exact mk_mem_blockEdges.2 ⟨hne, ((SimpleGraph.fromEdgeSet_adj _).2 ⟨he, hne⟩).reachable⟩

/-! ### The atoms of the partition lattice -/

omit [Finite V]

/-- The partition whose only block with more than one element consists of the ends of `e`. -/
def edgeSetoid (e : Sym2 V) : Setoid V where
  r a b := a = b ∨ s(a, b) = e
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm fun h => Sym2.eq_swap.trans h, ?_⟩
    rintro a b c (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · refine Or.inl ?_
      rw [Sym2.eq_swap] at h
      exact Sym2.congr_right.1 (h.trans h'.symm)

/-- The relation `edgeSetoid e` identifies the two ends of `e` only. -/
theorem edgeSetoid_apply {e : Sym2 V} {a b : V} : edgeSetoid e a b ↔ a = b ∨ s(a, b) = e := Iff.rfl

/-- The relation of the edge `ab` is contained in `r` if and only if `r` relates `a` and `b`. -/
theorem edgeSetoid_le_iff {a b : V} {r : Setoid V} : edgeSetoid s(a, b) ≤ r ↔ r a b := by
  refine ⟨fun h => h (Or.inr rfl), fun h x y hxy => ?_⟩
  rcases hxy with rfl | hxy
  · exact r.refl _
  · rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, r.symm h]

/-- The relation of an edge is an atom. -/
theorem isAtom_edgeSetoid {e : Sym2 V} (he : ¬ e.IsDiag) : IsAtom (edgeSetoid e) := by
  induction e with | h a b => ?_
  have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.2 h)
  refine ⟨fun h => hab (edgeSetoid_le_iff.1 h.le), fun r hr => le_bot_iff.1 fun x y hxy => ?_⟩
  by_contra hne
  refine hr.not_ge (edgeSetoid_le_iff.2 ?_)
  rcases Sym2.eq_iff.1 ((hr.le hxy).resolve_left hne) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hxy, r.symm hxy]

/-- Different edges have different relations. -/
theorem edgeSetoid_injOn {e e' : Sym2 V} (he : ¬ e.IsDiag) (h : edgeSetoid e = edgeSetoid e') :
    e = e' := by
  induction e with | h a b => ?_
  exact ((h.le (Or.inr rfl : edgeSetoid s(a, b) a b)).resolve_left
    fun h => he (Sym2.mk_isDiag_iff.2 h))

/-- Every atom is the relation of an edge. -/
theorem exists_edgeSetoid_eq {r : Setoid V} (hr : IsAtom r) :
    ∃ e : Sym2 V, ¬ e.IsDiag ∧ edgeSetoid e = r := by
  have h : ∃ a b, a ≠ b ∧ r a b := by
    by_contra! h
    exact hr.1 (le_bot_iff.1 fun a b hab => not_not.1 fun hne => h a b hne hab)
  obtain ⟨a, b, hab, h⟩ := h
  have hdiag : ¬ s(a, b).IsDiag := fun h => hab (Sym2.mk_isDiag_iff.1 h)
  exact ⟨s(a, b), hdiag, (hr.le_iff.1 (edgeSetoid_le_iff.2 h)).resolve_left
    (isAtom_edgeSetoid hdiag).1⟩

/-- **The atoms of the partition lattice** correspond to the edges: the edge with the ends `a` and
`b` corresponds to the partition whose only block with more than one element is `{a, b}`. -/
noncomputable def edgeAtomEquiv : {e : Sym2 V // ¬ e.IsDiag} ≃ {r : Setoid V // IsAtom r} :=
  Equiv.ofBijective (fun e => ⟨edgeSetoid e.1, isAtom_edgeSetoid e.2⟩)
    ⟨fun e _ h => Subtype.ext (edgeSetoid_injOn e.2 (congrArg Subtype.val h)), fun r =>
      let ⟨e, he, h⟩ := exists_edgeSetoid_eq r.2
      ⟨⟨e, he⟩, Subtype.ext h⟩⟩

/-- The values of `edgeAtomEquiv`. -/
@[simp] theorem coe_edgeAtomEquiv (e : {e : Sym2 V // ¬ e.IsDiag}) :
    (edgeAtomEquiv e : Setoid V) = edgeSetoid e.1 := rfl

/-- The partition into the components of the graph with the edges `S` is finer than `r` if and only
if the partitions of the edges are. -/
theorem reachableSetoid_fromEdgeSet_le_iff {S : Set (Sym2 V)} {r : Setoid V} :
    (SimpleGraph.fromEdgeSet S).reachableSetoid ≤ r ↔ ∀ e ∈ S, edgeSetoid e ≤ r := by
  rw [reachableSetoid_le_iff]
  constructor
  · intro h e he
    induction e with | h a b => ?_
    rw [edgeSetoid_le_iff]
    by_cases hab : a = b
    · exact hab ▸ r.refl a
    · exact h a b ((SimpleGraph.fromEdgeSet_adj _).2 ⟨he, hab⟩)
  · exact fun h a b hab => edgeSetoid_le_iff.1 (h _ ((SimpleGraph.fromEdgeSet_adj _).1 hab).1)

/-- **The partition lattice is atomistic.** -/
theorem isAtomistic_setoid : IsAtomistic (Setoid V) where
  isLUB_atoms r := by
    refine ⟨edgeSetoid '' (blockGraph r).edgeSet, ?_, ?_⟩
    · have h : ∀ r', r' ∈ upperBounds (edgeSetoid '' (blockGraph r).edgeSet) ↔ r ≤ r' :=
          fun r' => by
        rw [mem_upperBounds, Set.forall_mem_image, ← reachableSetoid_fromEdgeSet_le_iff,
          SimpleGraph.fromEdgeSet_edgeSet, reachableSetoid_blockGraph]
      exact ⟨(h r).2 le_rfl, fun r' hr' => (h r').1 hr'⟩
    · rintro _ ⟨e, he, rfl⟩
      exact isAtom_edgeSetoid ((blockGraph r).not_isDiag_of_mem_edgeSet he)

/-- The join of the atoms that correspond to the edges in `S` is the partition into the components
of the graph with these edges. -/
theorem sup_edgeAtomEquiv (S : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    S.sup (fun e => (edgeAtomEquiv e : Setoid V)) =
      (SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 V // ¬ e.IsDiag})
        )).reachableSetoid := by
  refine eq_of_forall_ge_iff fun r => ?_
  rw [Finset.sup_le_iff, reachableSetoid_fromEdgeSet_le_iff, Set.forall_mem_image]
  rfl

/-- **The complex of disconnected graphs is the atom crosscut complex of the partition lattice**,
if the atoms are identified with the edges. -/
theorem map_crosscutComplex_setoid [DecidableEq (Sym2 V)] :
    (crosscutComplex (Setoid V)).map (fun r => (edgeAtomEquiv.symm r).1) =
      disconnectedGraphComplex V := by
  classical
  refine SetLike.ext fun S => ?_
  rw [mem_map_iff, mem_disconnectedGraphComplex]
  -- a set of atoms is the image of a set of edges
  have key : ∀ T : Finset {e : Sym2 V // ¬ e.IsDiag},
      T.image edgeAtomEquiv ∈ crosscutComplex (Setoid V) ↔ T.Nonempty ∧
        ¬ (SimpleGraph.fromEdgeSet ((T.image Subtype.val : Finset (Sym2 V)) :
          Set (Sym2 V))).Preconnected := fun T => by
    rw [mem_crosscutComplex, Finset.image_nonempty, Finset.sup_image, Finset.coe_image,
      ← reachableSetoid_eq_top_iff]
    exact and_congr_right' (not_congr (iff_of_eq (congrArg (· = ⊤) (sup_edgeAtomEquiv T))))
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hT : (σ.image edgeAtomEquiv.symm).image edgeAtomEquiv = σ := by
      rw [Finset.image_image]
      simp
    have hσ' := (key (σ.image edgeAtomEquiv.symm)).1 (hT.symm ▸ hσ)
    rw [Finset.image_image] at hσ'
    refine ⟨hσ.1.image _, fun e he => ?_, hσ'.2⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 he
    exact (edgeAtomEquiv.symm r).2
  · rintro ⟨hne, hdiag, hS⟩
    have hT : (S.subtype (¬ ·.IsDiag)).image Subtype.val = S := by
      ext e
      simpa using hdiag e
    refine ⟨(S.subtype (¬ ·.IsDiag)).image edgeAtomEquiv, (key _).2 ⟨?_, by rwa [hT]⟩, ?_⟩
    · rw [← Finset.image_nonempty (f := Subtype.val), hT]
      exact hne
    · rw [Finset.image_image]
      simpa [Function.comp_def] using hT

end TopComb
