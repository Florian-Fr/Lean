module

public import TopComb.Morse.PartitionQuotientSimplices

/-!
# Chapter 11, Section 2, Example 3: the quotient of the partition lattice

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 11.2, pp. 197–199: Theorem 11.19 and its
proof.

The quotient `X_n = Δ(Π̄_n) / S_n` is the quotient trisp `TopComb.partitionQuotient (Fin n)` of the
nerve of `Π̄_n = TopComb.ProperPartition (Fin n)`. In general it is not an abstract simplicial
complex (see `CombinatorialAlgebraicTopology.section9_3_five`). A trisp is collapsible
(`TopComb.IsCollapsibleTrisp`) if elementary collapses lead from the set of all its cells to one
vertex; this is the collapsibility of its realization as a regular CW complex
(`CombinatorialAlgebraicTopology.collapsible_iff_realization`). The poset `P = F(X_n)` of the
nonempty simplices is `TopComb.PartitionChainOrbit (Fin n)`, the orbits of the nonempty chains, by
the isomorphism `TopComb.chainOrbitIsoN`.

A partition is *special* here if all its blocks have at most two elements (`TopComb.IsPairing`); it
has the type `(2ᵏ, 1ⁿ⁻²ᵏ) = TopComb.pairPartition n k _`. For a number partition `λ` the numbers
`s₂(λ)` and the number partitions `μ₂(λ)` of the book are `TopComb.pairNumber λ` and
`TopComb.pairRefinement λ`.
-/

@[expose] public section

open TopComb TauCeti.SetLike TauCeti.AbstractSimplicialComplex CategoryTheory SSet Relation
open scoped Simplicial

namespace CombinatorialAlgebraicTopology

/-! ### Theorem 11.19 -/

/-- **Theorem 11.19** (p. 198): for `n ≥ 3` the trisp `Δ(Π̄_n) / S_n` is collapsible. -/
theorem theorem_11_19 {n : ℕ} (hn : 3 ≤ n) : IsCollapsibleTrisp (partitionQuotient (Fin n)) :=
  isCollapsibleTrisp_partitionQuotient (by rwa [Nat.card_fin])

/-- The meaning of collapsibility in **Theorem 11.19** (p. 198): a regular trisp with finitely many
simplices is collapsible if and only if its realization is a collapsible CW complex. -/
theorem collapsible_iff_realization {X : SSet.{0}} [X.Nonsingular] [Finite X.N] :
    IsCollapsibleTrisp X ↔ CellPoset.IsCollapsible (Set.univ : Set |X|) :=
  isCollapsibleTrisp_iff_isCollapsible

/-- A consequence of **Theorem 11.19** (p. 198): for `n ≥ 3` the realization of the quotient trisp,
and the quotient of the realization of `Δ(Π̄_n)` by the action of `S_n`, are contractible. -/
theorem theorem_11_19_contractible {n : ℕ} (hn : 3 ≤ n) :
    ContractibleSpace |partitionQuotient (Fin n)| ∧
      ContractibleSpace (RealizationOrbits (posetNerveAction (permPartitionAction (Fin n)))) := by
  have := contractibleSpace_partitionQuotient (V := Fin n) (by rwa [Nat.card_fin])
  exact ⟨this, (orbitsRealizationHomeomorph _).contractibleSpace⟩

/-- **Theorem 11.19** (p. 198) in terms of matchings: for `n ≥ 3` there is an acyclic matching on
the poset of the simplices of `Δ(Π̄_n) / S_n` with one critical simplex, which is a vertex. -/
theorem theorem_11_19_matching {n : ℕ} (hn : 3 ≤ n) :
    ∃ (M : PosetMatching (partitionQuotient (Fin n)).N) (v : (partitionQuotient (Fin n)).N),
      M.IsAcyclic ∧ v.dim = 0 ∧ M.critical = {v} := by
  obtain ⟨M, hM, v, hv, hc⟩ := isCollapsibleTrisp_iff_exists_isAcyclic.1 (theorem_11_19 hn)
  exact ⟨M, v, hM, hv, hc⟩

/-- The case `n = 3` of **Theorem 11.19** (p. 198): the quotient has one simplex, a vertex, and its
realization is a point. -/
theorem theorem_11_19_three :
    (∃ v : (partitionQuotient (Fin 3)).N, v.dim = 0 ∧ ∀ x, x = v) ∧
      Nonempty (Unique |partitionQuotient (Fin 3)|) :=
  ⟨existsUnique_partitionQuotient_N (Nat.card_fin 3),
    nonempty_unique_partitionQuotient (Nat.card_fin 3)⟩

/-- The cases `n ≤ 2`, which **Theorem 11.19** (p. 198) does not include: the poset `Π̄_n` is empty,
the quotient has no simplices, and it is not collapsible. -/
theorem theorem_11_19_small {n : ℕ} (hn : n ≤ 2) : IsEmpty (ProperPartition (Fin n)) ∧
    IsEmpty (partitionQuotient (Fin n)).N ∧ ¬ IsCollapsibleTrisp (partitionQuotient (Fin n)) := by
  have h : Nat.card (Fin n) ≤ 2 := by rwa [Nat.card_fin]
  refine ⟨isEmpty_properPartition_iff.2 h, isEmpty_partitionQuotient_N h, fun hc => ?_⟩
  have := isCollapsibleTrisp_partitionQuotient_iff.1 hc
  omega

/-! ### The simplices of the quotient, p. 197 -/

/-- **The simplices of `Δ(Π̄_n) / S_n`** (p. 197). Two chains of partitions are in the same orbit of
`S_n` if and only if their forests of blocks, labeled with the cardinalities of the blocks, are
isomorphic: there are bijections of the blocks on all levels that preserve the cardinalities and the
inclusions. -/
theorem section11_2_forests {n k : ℕ} {s t : (nerve (ProperPartition (Fin n))) _⦋k⦌} :
    (orbitsπ (posetNerveAction (permPartitionAction (Fin n)))).app _ s =
        (orbitsπ (posetNerveAction (permPartitionAction (Fin n)))).app _ t ↔
      ∃ e : ∀ i : Fin (k + 1), Quotient (s.obj i).1 ≃ Quotient (t.obj i).1,
        (∀ i q, blockSize (t.obj i).1 (e i q) = blockSize (s.obj i).1 q) ∧
        ∀ (i j : Fin (k + 1)) (h : i ≤ j) (q : Quotient (s.obj i).1),
          e j (setoidBlockMap (leOfHom (s.map (homOfLE h))) q) =
            setoidBlockMap (leOfHom (t.map (homOfLE h))) (e i q) :=
  orbitsπ_partition_eq_iff

/-- **The faces** (p. 198): the faces of a simplex of the quotient are given by deleting a level of
the forest, that is, an element of the chain. -/
theorem section11_2_faces {n k : ℕ} (s : (nerve (ProperPartition (Fin n))) _⦋k + 1⦌)
    (i : Fin (k + 2)) :
    (partitionQuotient (Fin n)).δ i
        ((orbitsπ (posetNerveAction (permPartitionAction (Fin n)))).app _ s) =
      (orbitsπ (posetNerveAction (permPartitionAction (Fin n)))).app _
        ((nerve (ProperPartition (Fin n))).δ i s) ∧
    ∀ j, ((nerve (ProperPartition (Fin n))).δ i s).obj j = s.obj (i.succAbove j) :=
  δ_orbitsπ_partition s i

/-! ### The first matching, p. 198 -/

/-- **The matching in the proof of Theorem 11.19** (p. 198). On the simplices of `Δ(Π̄_n) / S_n`,
`n ≥ 3`, there is an acyclic matching whose critical simplices are the orbits of the chains of
special partitions. The other simplices are matched by adding or deleting the vertex of the type
`μ₂(λ)`, where `λ` is the type of the smallest partition `t` of the chain that is not special. -/
theorem theorem_11_19_firstMatching {n : ℕ} (hn : 3 ≤ n) :
    ∃ M : PosetMatching (PartitionChainOrbit (Fin n)), M.IsAcyclic ∧
      (∀ c, ChainOrbit.mk _ c ∈ M.critical ↔ ∀ r ∈ c.1, IsPairing r.1) ∧
      ∀ x y, (x, y) ∈ M.pairs ↔ ∃ (c d : PartitionChain (Fin n)) (σ t : ProperPartition (Fin n)),
        x = ChainOrbit.mk _ c ∧ y = ChainOrbit.mk _ d ∧
        (t ∈ c.1 ∧ ¬ IsPairing t.1 ∧ ∀ s ∈ c.1, ¬ IsPairing s.1 → t ≤ s) ∧
        partitionType σ.1 = pairRefinement (partitionType t.1) ∧
        σ ∉ c.1 ∧ ∀ r, r ∈ d.1 ↔ r = σ ∨ r ∈ c.1 := by
  have hV : 3 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  refine ⟨nonpairingMatching (Fin n), isAcyclic_nonpairingMatching hV, fun c => ?_,
    fun x y => mk_mem_pairs_nonpairingMatching⟩
  rw [critical_nonpairingMatching hV, mk_mem_pairingOrbits]

/-- The special partitions are the partitions of the types `(2ᵏ, 1ⁿ⁻²ᵏ)`, p. 198. -/
theorem special_iff_type {n : ℕ} {r : Setoid (Fin n)} :
    IsPairing r ↔ ∃ (k : ℕ) (h : 2 * k ≤ Nat.card (Fin n)),
      partitionType r = pairPartition (Nat.card (Fin n)) k h :=
  ⟨fun h => ⟨_, _, partitionType_eq_pairPartition h⟩,
    fun ⟨_, _, h⟩ => isPairing_of_partitionType_eq h⟩

/-- **The critical simplices form a simplex** `X_n^C` (p. 199): for `n ≥ 3` the quotient collapses
to the subcomplex of the chains of special partitions, and the poset of its simplices is isomorphic
to the poset of the nonempty subsets of `{1, …, ⌊n / 2⌋}`. The isomorphism takes the orbit of a
chain to the set of the numbers of blocks of cardinality two, which are the ranks, of its elements.
-/
theorem theorem_11_19_criticalSimplex {n : ℕ} (hn : 3 ≤ n) :
    ReflTransGen ElementaryCellCollapse Set.univ (pairingCells (Fin n)) ∧
      ∃ e : pairingOrbits (Fin n) ≃o
          {s : Finset ℕ // s.Nonempty ∧ s ⊆ Finset.Icc 1 (Nat.card (Fin n) / 2)},
        ∀ (c : PartitionChain (Fin n)) (hc : ChainOrbit.mk _ c ∈ pairingOrbits (Fin n)) (k : ℕ),
          k ∈ (e ⟨_, hc⟩).1 ↔ ∃ r ∈ c.1, partitionRank r.1 = k := by
  have hV : 3 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  exact ⟨reflTransGen_collapse_pairingCells hV, pairingOrbitsOrderIso hV,
    fun c hc k => mem_orbitRanks_mk⟩

/-! ### The matching from an order-preserving map, p. 199 -/

/-- **The map `φ`** (p. 199). For `n ≥ 3` let `φ` take a simplex to the largest `k` such that a
partition of the type `(2ᵏ, 1ⁿ⁻²ᵏ)` belongs to the chain or can be added to it. This map reverses
the order of `P = F(X_n)`, and it is given by the number `s₂(λ)` for the type `λ` of the smallest
element of the chain that is not special, or `λ = (n)` if there is none. -/
theorem theorem_11_19_map {n : ℕ} (hn : 3 ≤ n) :
    Antitone (pivotNumber : PartitionChainOrbit (Fin n) → ℕ) ∧
      ∀ c : PartitionChain (Fin n),
        pivotNumber (ChainOrbit.mk _ c) = pairNumber (partitionType (pairingBound c)) ∧
        IsGreatest {k | ∃ σ : ProperPartition (Fin n),
          (∃ h, partitionType σ.1 = pairPartition _ k h) ∧ ∀ r ∈ c.1, r ≤ σ ∨ σ ≤ r}
          (pivotNumber (ChainOrbit.mk _ c)) := by
  have hV : 3 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  exact ⟨antitone_pivotNumber hV, fun c => ⟨rfl, isGreatest_pivotNumber hV c⟩⟩

/-- **The matching of the map `φ`** (p. 199). For `n ≥ 3` there is an acyclic matching on `P` that
adds or deletes, in the fiber of `φ` over `k`, the vertex of the type `(2ᵏ, 1ⁿ⁻²ᵏ)`. Its only
critical simplex is the vertex of the type `(2ᵏ, 1ⁿ⁻²ᵏ)` with `k = ⌊n / 2⌋`. -/
theorem theorem_11_19_mapMatching {n : ℕ} (hn : 3 ≤ n) :
    ∃ M : PosetMatching (PartitionChainOrbit (Fin n)), M.IsAcyclic ∧
      (∀ x ∈ M.lower, pivotNumber (M.up x) = pivotNumber x) ∧
      (∀ x y, (x, y) ∈ M.pairs ↔ ∃ (c d : PartitionChain (Fin n)) (σ : ProperPartition (Fin n)),
        x = ChainOrbit.mk _ c ∧ y = ChainOrbit.mk _ d ∧
        (∃ h, partitionType σ.1 = pairPartition _ (pivotNumber x) h) ∧
        σ ∉ c.1 ∧ ∀ r, r ∈ d.1 ↔ r = σ ∨ r ∈ c.1) ∧
      (∃ v, M.critical = {v}) ∧
      ∀ c, ChainOrbit.mk _ c ∈ M.critical ↔ ∃ σ, c.1 = {σ} ∧ partitionType σ.1 =
        pairPartition _ (Nat.card (Fin n) / 2) (Nat.mul_div_le _ 2) := by
  have hV : 3 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  obtain ⟨v, -, hv⟩ := critical_partitionOrbitMatching hV
  exact ⟨partitionOrbitMatching (Fin n), isAcyclic_partitionOrbitMatching hV,
    fun x hx => pivotNumber_up hx, fun x y => mk_mem_pairs_iff_pivotNumber, ⟨v, hv⟩,
    fun c => mk_mem_critical_iff_partitionType hV⟩

end CombinatorialAlgebraicTopology
