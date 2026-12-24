module

public import TopComb.Morse.PartitionQuotientCells

/-!
# Simplices of the quotient of the partition lattice by the symmetric group

This file describes the simplices of the quotient trisp `TopComb.partitionQuotient V` for a finite
set `V`, and the cases of three and five points.

* `TopComb.orbitsπ_partition_eq_iff`: two chains of partitions give the same simplex if and only if
  there are bijections of the blocks on every level that preserve the sizes of the blocks and the
  inclusions of blocks, that is, an isomorphism of the forests of the blocks, labeled with sizes.
* `TopComb.partitionQuotientVertexEquiv`: the vertices are the number partitions of `n = |V|`
  different from `(n)` and `(1ⁿ)`.
* `TopComb.reflTransGen_collapse_pairingCells`: the quotient collapses to the subcomplex of the
  chains of pairings, which is a simplex (`TopComb.pairingOrbitsOrderIso`).
* `TopComb.existsUnique_partitionQuotient_N`, `TopComb.nonempty_unique_partitionQuotient`: for
  `n = 3` the quotient is a point.
* `TopComb.natCard_partitionQuotient_five_vertices`,
  `TopComb.exists_ne_edges_partitionQuotient_five`: for `n = 5` the quotient has five vertices, and
  there are two different edges between the vertices of the types `(2, 1, 1, 1)` and `(3, 2)`. So a
  simplex is not determined by its vertices.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: pp. 146–147 and 197–199.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory SSet TauCeti.SetLike TauCeti.AbstractSimplicialComplex Relation
open PreAbstractSimplicialComplex
open scoped Simplicial

namespace TopComb

universe u

variable {V : Type u} [Finite V]

/-! ### Simplices and labeled forests -/

/-- **The simplices of the quotient are the forests labeled with sizes.** Two chains of partitions
give the same simplex of the quotient if and only if there are bijections of their blocks, for all
levels, that preserve the sizes of the blocks and the inclusions between the blocks of different
levels. -/
theorem orbitsπ_partition_eq_iff {k : ℕ} {s t : (nerve (ProperPartition V)) _⦋k⦌} :
    (orbitsπ (posetNerveAction (permPartitionAction V))).app _ s =
        (orbitsπ (posetNerveAction (permPartitionAction V))).app _ t ↔
      ∃ e : ∀ i : Fin (k + 1), Quotient (s.obj i).1 ≃ Quotient (t.obj i).1,
        (∀ i q, blockSize (t.obj i).1 (e i q) = blockSize (s.obj i).1 q) ∧
        ∀ (i j : Fin (k + 1)) (h : i ≤ j) (q : Quotient (s.obj i).1),
          e j (setoidBlockMap (leOfHom (s.map (homOfLE h))) q) =
            setoidBlockMap (leOfHom (t.map (homOfLE h))) (e i q) := by
  have key := exists_perm_iff_exists_blockEquiv (c := fun i : Fin (k + 1) => (s.obj i).1)
    (d := fun i : Fin (k + 1) => (t.obj i).1) (fun i j h => leOfHom (s.map (homOfLE h)))
    (fun i j h => leOfHom (t.map (homOfLE h)))
  refine Iff.trans ?_ key
  rw [eq_comm, orbitsπ_eq_iff]
  refine exists_congr fun g => ⟨fun h i => ?_, fun h => nerveSimplex_ext fun i => Subtype.ext (h i)⟩
  exact congrArg (fun x : (nerve (ProperPartition V)) _⦋k⦌ => (x.obj i).1) h

omit [Finite V] in
/-- The faces of a simplex of the quotient are given by deleting a level of the chain. -/
theorem δ_orbitsπ_partition {k : ℕ} (s : (nerve (ProperPartition V)) _⦋k + 1⦌) (i : Fin (k + 2)) :
    (partitionQuotient V).δ i
        ((orbitsπ (posetNerveAction (permPartitionAction V))).app _ s) =
      (orbitsπ (posetNerveAction (permPartitionAction V))).app _
        ((nerve (ProperPartition V)).δ i s) ∧
    ∀ j, ((nerve (ProperPartition V)).δ i s).obj j = s.obj (i.succAbove j) :=
  ⟨rfl, fun _ => rfl⟩

/-! ### Vertices and number partitions -/

theorem partitionType_top_parts [Nonempty V] :
    (partitionType (⊤ : Setoid V)).parts = {Nat.card V} := by
  let := blockFintype (⊤ : Setoid V)
  have h₁ : (partitionType (⊤ : Setoid V)).parts.card = 1 := by
    rw [← numBlocks_eq_card_parts, numBlocks_top]
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h₁
  have := (partitionType (⊤ : Setoid V)).parts_sum
  rw [ha, Multiset.sum_singleton] at this
  rw [ha, this]

theorem partitionType_bot_parts :
    (partitionType (⊥ : Setoid V)).parts = Multiset.replicate (Nat.card V) 1 := by
  rw [partitionType_eq_pairPartition isPairing_bot]
  simp [pairPartition]

theorem partitionType_eq_top_iff {r : Setoid V} :
    partitionType r = partitionType (⊤ : Setoid V) ↔ r = ⊤ := by
  rw [partitionType_eq_iff]
  refine ⟨?_, fun h => ⟨1, h⟩⟩
  rintro ⟨g, hg⟩
  exact (map_eq_top_iff (setoidCongr g)).1 hg

theorem partitionType_eq_bot_iff {r : Setoid V} :
    partitionType r = partitionType (⊥ : Setoid V) ↔ r = ⊥ := by
  rw [partitionType_eq_iff]
  refine ⟨?_, fun h => ⟨1, h⟩⟩
  rintro ⟨g, hg⟩
  exact (map_eq_bot_iff (setoidCongr g)).1 hg

/-- The type of a vertex of the quotient. -/
def vertexPartitionType : (partitionQuotient V) _⦋0⦌ → Nat.Partition (Nat.card V) :=
  Quotient.lift (fun s : (nerve (ProperPartition V)) _⦋0⦌ => partitionType (s.obj 0).1) (by
    rintro s t ⟨g, hg⟩
    refine (partitionType_eq_iff.2 ⟨g, ?_⟩).symm
    exact congrArg (fun x : (nerve (ProperPartition V)) _⦋0⦌ => (x.obj 0).1) hg)

/-- The type of the vertex that is given by a partition. -/
theorem vertexPartitionType_orbitsπ (s : (nerve (ProperPartition V)) _⦋0⦌) :
    vertexPartitionType ((orbitsπ (posetNerveAction (permPartitionAction V))).app _ s) =
      partitionType (s.obj 0).1 := rfl

variable (V) in
/-- **The vertices of the quotient are the number partitions** of `n = |V|` different from the types
`(1ⁿ)` and `(n)` of the partitions `⊥` and `⊤`. -/
def partitionQuotientVertexEquiv : (partitionQuotient V) _⦋0⦌ ≃
    {p : Nat.Partition (Nat.card V) // p ≠ partitionType (⊥ : Setoid V) ∧
      p ≠ partitionType (⊤ : Setoid V)} :=
  Equiv.ofBijective (fun x => ⟨vertexPartitionType x, by
    obtain ⟨s, rfl⟩ := orbitsπ_surjective _ _ x
    exact ⟨fun h => (s.obj 0).2.1 (partitionType_eq_bot_iff.1 h),
      fun h => (s.obj 0).2.2 (partitionType_eq_top_iff.1 h)⟩⟩) (by
    constructor
    · intro x y h
      obtain ⟨s, rfl⟩ := orbitsπ_surjective _ _ x
      obtain ⟨t, rfl⟩ := orbitsπ_surjective _ _ y
      obtain ⟨g, hg⟩ := partitionType_eq_iff.1 (congrArg Subtype.val h)
      refine Eq.symm ((orbitsπ_eq_iff _).2 ⟨g, nerveSimplex_ext fun i => ?_⟩)
      obtain rfl := Fin.fin_one_eq_zero i
      exact Subtype.ext hg
    · rintro ⟨p, hp⟩
      obtain ⟨r, rfl⟩ := partitionType_surjective p
      let r' : ProperPartition V := ⟨r, fun h => hp.1 (h ▸ rfl), fun h => hp.2 (h ▸ rfl)⟩
      exact ⟨(orbitsπ (posetNerveAction (permPartitionAction V))).app _
        (nerveEquiv.symm r'), Subtype.ext rfl⟩)

theorem coe_partitionQuotientVertexEquiv (x : (partitionQuotient V) _⦋0⦌) :
    (partitionQuotientVertexEquiv V x).1 = vertexPartitionType x := rfl

/-! ### The collapse to a simplex -/

variable (V) in
/-- The cells of the quotient that are given by chains of pairings. -/
def pairingCells : Set (partitionQuotient V).N :=
  (chainOrbitIsoN (permPartitionAction V)).symm ⁻¹' pairingOrbits V

/-- **The quotient collapses to the simplex of the chains of pairings**, by elementary collapses. -/
theorem reflTransGen_collapse_pairingCells (hV : 3 ≤ Nat.card V) :
    ReflTransGen ElementaryCellCollapse univ (pairingCells V) := by
  refine (reflTransGen_elementaryCellCollapse_iff (isLowerSet_pairingOrbits.preimage
    (chainOrbitIsoN (permPartitionAction V)).symm.monotone)).2
      ⟨(nonpairingMatching V).comap (chainOrbitIsoN (permPartitionAction V)).symm.toOrderEmbedding,
        (isAcyclic_nonpairingMatching hV).comap _, Set.ext fun x => ?_⟩
  rw [PosetMatching.mem_critical_comap_orderIso, critical_nonpairingMatching hV]
  rfl

/-! ### Three points -/

/-- For three points every partition different from `⊤` is a pairing. -/
theorem isPairing_of_card_eq_three (hV : Nat.card V = 3) {r : Setoid V} (hr : r ≠ ⊤) :
    IsPairing r := by
  intro x y z hxy hxz
  by_contra! hne
  refine hr (top_le_iff.1 fun u v _ => ?_)
  have key : ∀ w, r x w := fun w => by
    have hcard : ({x, y, z} : Set V).ncard = 3 := ncard_eq_three.2 ⟨x, y, z, hne.1, hne.2.1,
      hne.2.2, rfl⟩
    have huniv : ({x, y, z} : Set V) = univ := by
      refine eq_of_subset_of_ncard_le (subset_univ _) ?_
      rw [ncard_univ, hV, hcard]
    rcases (huniv ▸ mem_univ w : w ∈ ({x, y, z} : Set V)) with rfl | rfl | rfl
    exacts [r.refl' _, hxy, hxz]
  exact r.trans' (r.symm' (key u)) (key v)

/-- For three points the quotient has exactly one cell. -/
theorem existsUnique_partitionQuotient_N (hV : Nat.card V = 3) :
    ∃ v : (partitionQuotient V).N, v.dim = 0 ∧ ∀ x, x = v := by
  have hall : ∀ x : PartitionChainOrbit V, x ∈ pairingOrbits V := fun x => by
    obtain ⟨c, rfl⟩ := ChainOrbit.mk_surjective x
    exact mk_mem_pairingOrbits.2 fun r _ => isPairing_of_card_eq_three hV r.2.2
  have hsub : ∀ x y : PartitionChainOrbit V, x = y := fun x y => by
    have h := (pairingOrbitsOrderIso hV.ge).injective (a₁ := ⟨x, hall x⟩) (a₂ := ⟨y, hall y⟩) ?_
    · exact congrArg Subtype.val h
    · have key : ∀ s : {s : Finset ℕ // s.Nonempty ∧ s ⊆ Finset.Icc 1 (Nat.card V / 2)},
          s.1 = {1} := by
        rintro ⟨s, hne, hs⟩
        rw [hV] at hs
        exact (Finset.subset_singleton_iff.1 hs).resolve_left hne.ne_empty
      exact Subtype.ext ((key _).trans (key _).symm)
  obtain ⟨v, hv, -⟩ := isCollapsibleTrisp_partitionQuotient hV.ge
  exact ⟨v, hv, fun x => (chainOrbitIsoN (permPartitionAction V)).symm.injective (hsub _ _)⟩

/-- **For three points the realization of the quotient is a point.** -/
theorem nonempty_unique_partitionQuotient (hV : Nat.card V = 3) :
    Nonempty (Unique |partitionQuotient V|) := by
  have := contractibleSpace_partitionQuotient hV.ge
  obtain ⟨v, hv, huniq⟩ := existsUnique_partitionQuotient_N hV
  have hsub : ∀ x y : CellPoset (univ : Set |partitionQuotient V|), x = y := fun x y =>
    (nOrderIsoCellPoset _).symm.injective ((huniq _).trans (huniq _).symm)
  have hdim : ∀ x : CellPoset (univ : Set |partitionQuotient V|), x.dim = 0 := fun x => by
    rw [hsub x (nOrderIsoCellPoset _ v), nOrderIsoCellPoset_apply]
    exact hv
  refine ⟨@Unique.mk' _ ⟨Classical.arbitrary _⟩ ⟨fun p q => ?_⟩⟩
  obtain ⟨x, hx⟩ := (CellPoset.mem_iff.1 (mem_univ p)).resolve_left (notMem_empty _)
  obtain ⟨y, hy⟩ := (CellPoset.mem_iff.1 (mem_univ q)).resolve_left (notMem_empty _)
  obtain rfl := hsub x y
  obtain ⟨n, e⟩ := x
  obtain rfl : n = 0 := hdim ⟨n, e⟩
  change p ∈ Topology.RelCWComplex.openCell 0 e at hx
  change q ∈ Topology.RelCWComplex.openCell 0 e at hy
  rw [Topology.RelCWComplex.openCell_zero_eq_singleton, mem_singleton_iff] at hx hy
  rw [hx, hy]

/-! ### Five points -/

/-- There are seven number partitions of `5`. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  have h : (Finset.univ : Finset (Nat.Partition 5)).image Nat.Partition.parts =
      {{5}, {4, 1}, {3, 2}, {3, 1, 1}, {2, 2, 1}, {2, 1, 1, 1}, {1, 1, 1, 1, 1}} := by
    refine Finset.Subset.antisymm (fun m hm => ?_) fun m hm => ?_
    · obtain ⟨⟨m, hpos, hsum⟩, -, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨l, rfl⟩ := Quot.exists_rep m
      change (l : Multiset ℕ) ∈ _
      replace hpos : ∀ i ∈ l, 0 < i := fun i hi => hpos hi
      replace hsum : l.sum = 5 := hsum
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.sum_cons, List.sum_nil, List.forall_mem_cons] at hsum hpos
      · omega
      · obtain rfl : a = 5 := by omega
        decide
      · have : a ≤ 4 := by omega
        obtain rfl : b = 5 - a := by omega
        obtain ⟨h, -⟩ := hpos
        interval_cases a <;> decide
      · have : a ≤ 3 := by omega
        have : b ≤ 3 := by omega
        obtain rfl : c = 5 - a - b := by omega
        obtain ⟨h, h', h'', -⟩ := hpos
        interval_cases a <;> interval_cases b <;> first | omega | decide
      · have : a ≤ 2 := by omega
        have : b ≤ 2 := by omega
        have : c ≤ 2 := by omega
        obtain rfl : d = 5 - a - b - c := by omega
        obtain ⟨h, h', h'', h₃, -⟩ := hpos
        interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
        decide
      · omega
    · have key : ∀ m ∈ ({{5}, {4, 1}, {3, 2}, {3, 1, 1}, {2, 2, 1}, {2, 1, 1, 1},
          {1, 1, 1, 1, 1}} : Finset (Multiset ℕ)), (∀ i ∈ m, 0 < i) ∧ m.sum = 5 := by decide
      exact Finset.mem_image.2
        ⟨⟨m, fun {i} => (key m hm).1 i, (key m hm).2⟩, Finset.mem_univ _, rfl⟩
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ fun p q h => Nat.Partition.ext h, h]
  decide

/-- For five points the quotient has five vertices. -/
theorem natCard_partitionQuotient_five_vertices :
    Nat.card ((partitionQuotient (Fin 5)) _⦋0⦌) = 5 := by
  classical
  have hne : partitionType (⊥ : Setoid (Fin 5)) ≠ partitionType (⊤ : Setoid (Fin 5)) := fun h =>
    absurd (partitionType_eq_top_iff.1 h ▸ trivial : (⊥ : Setoid (Fin 5)) 0 1)
      (by decide : (0 : Fin 5) ≠ 1)
  have hcard : Fintype.card (Nat.Partition (Nat.card (Fin 5))) = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact card_partition_five
  rw [Nat.card_congr (partitionQuotientVertexEquiv (Fin 5)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have : (Finset.univ.filter fun p : Nat.Partition (Nat.card (Fin 5)) =>
      p ≠ partitionType (⊥ : Setoid (Fin 5)) ∧ p ≠ partitionType (⊤ : Setoid (Fin 5))) =
      {partitionType (⊥ : Setoid (Fin 5)), partitionType (⊤ : Setoid (Fin 5))}ᶜ := by
    ext p
    simp
  rw [this, Finset.card_compl, hcard, Finset.card_pair hne]

/-- The parts of the type of the partition into the fibers of a map are the numbers of points in the
nonempty fibers. -/
theorem partitionType_ker_parts {V W : Type*} [Fintype V] [DecidableEq W] (f : V → W) :
    (partitionType (Setoid.ker f)).parts =
      (Finset.univ.image f).val.map fun w => (Finset.univ.filter fun x => f x = w).card := by
  classical
  let := blockFintype (Setoid.ker f)
  let F : Quotient (Setoid.ker f) → W := Quotient.lift f fun _ _ h => h
  have hF : Function.Injective F := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound h
  have himage : Finset.univ.image f = Finset.univ.map ⟨F, hF⟩ := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx⟩ => ⟨Quotient.mk _ x, hx⟩, fun ⟨q, hq⟩ => by
      obtain ⟨x, rfl⟩ := q.exists_rep
      exact ⟨x, hq⟩⟩
  rw [partitionType_parts, himage, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun q _ => ?_
  obtain ⟨x, rfl⟩ := q.exists_rep
  rw [blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
  exact Quotient.eq

/-- The partition `01|2|3|4`. -/
def fivePair : ProperPartition (Fin 5) :=
  ⟨Setoid.ker (![0, 0, 1, 2, 3] : Fin 5 → Fin 5), fun h => by
    have : (⊥ : Setoid (Fin 5)) 0 1 := h ▸ (rfl : _ = _)
    exact absurd this (by decide : (0 : Fin 5) ≠ 1), fun h => by
    have : Setoid.ker (![0, 0, 1, 2, 3] : Fin 5 → Fin 5) 0 2 := h ▸ trivial
    exact absurd this (by decide : (0 : Fin 5) ≠ 1)⟩

/-- The partition `012|34`. -/
def fiveTriple : ProperPartition (Fin 5) :=
  ⟨Setoid.ker (![0, 0, 0, 1, 1] : Fin 5 → Fin 5), fun h => by
    have : (⊥ : Setoid (Fin 5)) 0 1 := h ▸ (rfl : _ = _)
    exact absurd this (by decide : (0 : Fin 5) ≠ 1), fun h => by
    have : Setoid.ker (![0, 0, 0, 1, 1] : Fin 5 → Fin 5) 0 3 := h ▸ trivial
    exact absurd this (by decide : (0 : Fin 5) ≠ 1)⟩

/-- The partition `01|234`. -/
def fiveTriple' : ProperPartition (Fin 5) :=
  ⟨Setoid.ker (![0, 0, 1, 1, 1] : Fin 5 → Fin 5), fun h => by
    have : (⊥ : Setoid (Fin 5)) 0 1 := h ▸ (rfl : _ = _)
    exact absurd this (by decide : (0 : Fin 5) ≠ 1), fun h => by
    have : Setoid.ker (![0, 0, 1, 1, 1] : Fin 5 → Fin 5) 0 2 := h ▸ trivial
    exact absurd this (by decide : (0 : Fin 5) ≠ 1)⟩

theorem fivePair_le : fivePair ≤ fiveTriple := by
  change ∀ x y : Fin 5, (![0, 0, 1, 2, 3] : Fin 5 → Fin 5) x = ![0, 0, 1, 2, 3] y →
    (![0, 0, 0, 1, 1] : Fin 5 → Fin 5) x = ![0, 0, 0, 1, 1] y
  decide

theorem fivePair_le' : fivePair ≤ fiveTriple' := by
  change ∀ x y : Fin 5, (![0, 0, 1, 2, 3] : Fin 5 → Fin 5) x = ![0, 0, 1, 2, 3] y →
    (![0, 0, 1, 1, 1] : Fin 5 → Fin 5) x = ![0, 0, 1, 1, 1] y
  decide

/-- The types of the three partitions are `(2, 1, 1, 1)`, `(3, 2)` and `(3, 2)`. -/
theorem partitionType_five :
    (partitionType fivePair.1).parts = {2, 1, 1, 1} ∧
    (partitionType fiveTriple.1).parts = {3, 2} ∧
    (partitionType fiveTriple'.1).parts = {3, 2} := by
  refine ⟨(partitionType_ker_parts _).trans ?_, (partitionType_ker_parts _).trans ?_,
    (partitionType_ker_parts _).trans ?_⟩ <;> decide

/-- The edge of the quotient that is given by two comparable partitions. -/
def partitionQuotientEdge {r s : ProperPartition V} (h : r ≤ s) : (partitionQuotient V) _⦋1⦌ :=
  (orbitsπ (posetNerveAction (permPartitionAction V))).app _ (ComposableArrows.mk₁ (homOfLE h))

omit [Finite V] in
theorem partitionQuotientEdge_eq_iff {r s r' s' : ProperPartition V} (h : r ≤ s)
    (h' : r' ≤ s') :
    partitionQuotientEdge h = partitionQuotientEdge h' ↔
      ∃ g : Equiv.Perm V, setoidCongr g r.1 = r'.1 ∧ setoidCongr g s.1 = s'.1 := by
  refine eq_comm.trans ((orbitsπ_eq_iff _).trans ?_)
  refine exists_congr fun g => ⟨fun e => ⟨?_, ?_⟩, fun e => nerveSimplex_ext fun i => ?_⟩
  · exact congrArg (fun x : (nerve (ProperPartition V)) _⦋1⦌ => (x.obj 0).1) e
  · exact congrArg (fun x : (nerve (ProperPartition V)) _⦋1⦌ => (x.obj 1).1) e
  · match i with
    | 0 => exact Subtype.ext e.1
    | 1 => exact Subtype.ext e.2

omit [Finite V] in
theorem partitionQuotientEdge_mem_nonDegenerate {r s : ProperPartition V} (h : r < s) :
    partitionQuotientEdge h.le ∈ (partitionQuotient V).nonDegenerate 1 := by
  refine (orbitsπ_mem_nonDegenerate_iff _ _).2
    ((AcyclicCat.mem_nonDegenerate_iff_ne _).2 fun i hi => ?_)
  obtain rfl : i = 0 := by omega
  exact h.ne hi

/-- The vertices of an edge, in terms of their types. -/
theorem vertexPartitionType_δ_partitionQuotientEdge {r s : ProperPartition V} (h : r ≤ s) :
    vertexPartitionType ((partitionQuotient V).δ 1 (partitionQuotientEdge h)) =
        partitionType r.1 ∧
      vertexPartitionType ((partitionQuotient V).δ 0 (partitionQuotientEdge h)) =
        partitionType s.1 := ⟨rfl, rfl⟩

/-- **For five points a simplex of the quotient is not determined by its vertices**: there are two
different edges with the same vertices, which have the types `(2, 1, 1, 1)` and `(3, 2)`. -/
theorem exists_ne_edges_partitionQuotient_five :
    ∃ e e' : (partitionQuotient (Fin 5)) _⦋1⦌, e ≠ e' ∧
      e ∈ (partitionQuotient (Fin 5)).nonDegenerate 1 ∧
      e' ∈ (partitionQuotient (Fin 5)).nonDegenerate 1 ∧
      (∀ i, (partitionQuotient (Fin 5)).δ i e = (partitionQuotient (Fin 5)).δ i e') ∧
      (vertexPartitionType ((partitionQuotient (Fin 5)).δ 1 e)).parts = {2, 1, 1, 1} ∧
      (vertexPartitionType ((partitionQuotient (Fin 5)).δ 0 e)).parts = {3, 2} := by
  have h₁ : fivePair < fiveTriple := fivePair_le.lt_of_not_ge fun h => absurd
    (h (show (![0, 0, 0, 1, 1] : Fin 5 → Fin 5) 0 = ![0, 0, 0, 1, 1] 2 from rfl) :
      (![0, 0, 1, 2, 3] : Fin 5 → Fin 5) 0 = ![0, 0, 1, 2, 3] 2)
    (by decide : ¬ (0 : Fin 5) = 1)
  have h₂ : fivePair < fiveTriple' := fivePair_le'.lt_of_not_ge fun h => absurd
    (h (show (![0, 0, 1, 1, 1] : Fin 5 → Fin 5) 2 = ![0, 0, 1, 1, 1] 3 from rfl) :
      (![0, 0, 1, 2, 3] : Fin 5 → Fin 5) 2 = ![0, 0, 1, 2, 3] 3)
    (by decide : ¬ (1 : Fin 5) = 2)
  refine ⟨partitionQuotientEdge h₁.le, partitionQuotientEdge h₂.le, fun h => ?_,
    partitionQuotientEdge_mem_nonDegenerate h₁, partitionQuotientEdge_mem_nonDegenerate h₂,
    fun i => ?_, partitionType_five.1, partitionType_five.2.1⟩
  · obtain ⟨g, hg, hg'⟩ := (partitionQuotientEdge_eq_iff _ _).1 h
    have key : ∀ g : Equiv.Perm (Fin 5), ¬ ((∀ x y,
        (![0, 0, 1, 2, 3] : Fin 5 → Fin 5) (g x) = ![0, 0, 1, 2, 3] (g y) ↔
          (![0, 0, 1, 2, 3] : Fin 5 → Fin 5) x = ![0, 0, 1, 2, 3] y) ∧
        ∀ x y, (![0, 0, 1, 1, 1] : Fin 5 → Fin 5) (g x) = ![0, 0, 1, 1, 1] (g y) ↔
          (![0, 0, 0, 1, 1] : Fin 5 → Fin 5) x = ![0, 0, 0, 1, 1] y) := by
      decide +kernel
    refine key g ⟨fun x y => ?_, fun x y => ?_⟩
    · have := setoidCongr_apply_apply (e := g) (r := fivePair.1) (x := x) (y := y)
      rwa [hg] at this
    · have := setoidCongr_apply_apply (e := g) (r := fiveTriple.1) (x := x) (y := y)
      rwa [hg'] at this
  · refine (partitionQuotientVertexEquiv (Fin 5)).injective (Subtype.ext ?_)
    match i with
    | 0 => exact Nat.Partition.ext (partitionType_five.2.1.trans partitionType_five.2.2.symm)
    | 1 => rfl

end TopComb
