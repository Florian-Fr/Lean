module

public import RainbowTrees.LongCycles
public import RainbowTrees.Rainbow

/-!
# Cycles

Proposition 5.5 of arXiv:2609.38628. A cycle with `n` vertices is a graph `G` with an isomorphism
`G ≃g cycleGraph n`, where `n ≥ 3`.

* `exists_refinement_spanning`: for a spanning tree `T` of `G`, a partition into connected sets of
  `G` has a refinement into connected sets of `T` with at most `|E(G)| - |E(T)|` more parts.
* `proposition_5_5_i`, `proposition_5_5_ii`, `proposition_5_5_iii`: the three assertions.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} [Fintype V] {G T : SimpleGraph V} {n k : ℕ}

/-! ### Refinements that are connected in a spanning tree -/

/-- For a partition into connected sets, the number of the edges between different sets is at most
`|E(G)| - |V| + #P`. -/
theorem card_crossing_le (P : Finpartition (univ : Finset V)) (hP : IsConnectedPartition G P) :
    #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ P.part u ≠ P.part v} + Fintype.card V ≤
      #G.edgeFinset + #P.parts := by
  set X := {e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ P.part u ≠ P.part v} with hX
  let H := G.deleteEdges (X : Set (Sym2 V))
  obtain ⟨F, hFH, hF, hreach⟩ := H.exists_isAcyclic_reachable_eq_le
  have h1 := hF.ncard_edgeSet_add_card_connectedComponent
  -- the vertices of a part are connected by the edges of the forest
  have hpart : ∀ u v, P.part u = P.part v → F.Reachable u v := fun u v h => by
    rw [hreach]
    have hu : u ∈ ((P.part u : Finset V) : Set V) := mem_coe.2 (P.mem_part (mem_univ u))
    have hv : v ∈ ((P.part u : Finset V) : Set V) :=
      mem_coe.2 (h ▸ P.mem_part (mem_univ v))
    refine ConnectedComponent.exact (eq_of_connected_induce (hP _ (P.part_mem.2 (mem_univ u)))
      (g := H.connectedComponentMk) (fun a ha b hb hab => ?_) hu hv)
    refine ConnectedComponent.sound (Adj.reachable ((deleteEdges_adj ..).2 ⟨hab, fun h' => ?_⟩))
    obtain ⟨-, c, d, he, hne⟩ := mem_filter.1 (mem_coe.1 h')
    have ha' := P.part_eq_of_mem (P.part_mem.2 (mem_univ u)) (mem_coe.1 ha)
    have hb' := P.part_eq_of_mem (P.part_mem.2 (mem_univ u)) (mem_coe.1 hb)
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hne (ha'.trans hb'.symm), hne (hb'.trans ha'.symm)]
  have h2 : Nat.card F.ConnectedComponent ≤ #P.parts := by
    have hne : ∀ S : P.parts, S.1.Nonempty := fun S => P.nonempty_of_mem_parts S.2
    have hsurj : Function.Surjective fun S : P.parts =>
        F.connectedComponentMk (hne S).choose := fun c => by
      induction c using ConnectedComponent.ind with
      | _ v =>
      refine ⟨⟨P.part v, P.part_mem.2 (mem_univ v)⟩, ConnectedComponent.sound (hpart _ _ ?_)⟩
      exact P.part_eq_of_mem (P.part_mem.2 (mem_univ v)) (hne ⟨_, _⟩).choose_spec
    have := Nat.card_le_card_of_surjective _ hsurj
    rwa [Nat.card_eq_fintype_card (α := P.parts), Fintype.card_coe] at this
  have h3 : F.edgeSet.ncard + #X ≤ #G.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun e he => ?_) (filter_subset _ _))
      rw [mem_edgeFinset] at he ⊢
      exact edgeSet_subset_edgeSet.2 (hFH.trans (deleteEdges_le _)) he
    · rw [Finset.disjoint_left]
      intro e he heX
      have := edgeSet_subset_edgeSet.2 hFH (mem_edgeFinset.1 he)
      rw [edgeSet_deleteEdges] at this
      exact this.2 heX
  rw [Nat.card_eq_fintype_card (α := V)] at h1
  omega

/-- **Refinements in a spanning tree**: for a spanning tree `T` of `G`, a partition into connected
sets of `G` has a refinement into connected sets of `T` with at most `|E(G)| - |E(T)|` more parts.
-/
theorem exists_refinement_spanning (hT : T.IsTree) (hTG : T ≤ G)
    (P : Finpartition (univ : Finset V)) (hP : IsConnectedPartition G P) :
    ∃ P' : Finpartition (univ : Finset V), IsConnectedPartition T P' ∧
      #P'.parts + #T.edgeFinset ≤ #P.parts + #G.edgeFinset ∧
      ∀ S ∈ P'.parts, ∃ S' ∈ P.parts, S ⊆ S' := by
  let E : Finset (Sym2 V) := {e ∈ T.edgeFinset | ∃ u v, e = s(u, v) ∧ P.part u ≠ P.part v}
  obtain ⟨P', hP', hcard⟩ := exists_componentPartition hT (E := E) fun e he =>
    mem_edgeFinset.1 (mem_filter.1 (mem_coe.1 he)).1
  refine ⟨P', hP'.connected, ?_, fun S hS => ?_⟩
  · have h1 := card_crossing_le P hP
    have h2 : #E ≤ #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ P.part u ≠ P.part v} :=
      card_le_card (filter_subset_filter _ (edgeFinset_subset_edgeFinset.2 hTG))
    have h3 := hT.card_edgeFinset
    omega
  · refine exists_subset_of_forall_adj (hP'.connected S hS) P fun u hu v hv huv => ?_
    by_contra hne
    refine (hP'.mem_iff u v huv).1 (mem_filter.2 ⟨mem_edgeFinset.2 huv, u, v, rfl, hne⟩) ?_
    rw [P'.part_eq_of_mem hS hu, P'.part_eq_of_mem hS hv]

omit [Fintype V] in
theorem IsConnectedSet.mono (h : T ≤ G) {S : Finset V} (hS : IsConnectedSet T S) :
    IsConnectedSet G S :=
  Connected.mono (fun _ _ h' => h h') hS

/-! ### The assertions for cycles -/

theorem card_edgeFinset_of_iso (hn : 3 ≤ n) (e : G ≃g cycleGraph n) : #G.edgeFinset = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [e.card_edgeFinset_eq]
  have h := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have h1 : ∀ v, (cycleGraph (m + 3)).degree v = 2 := fun v => by
    convert cycleGraph_degree_three_le (v := v)
  rw [sum_congr rfl fun v _ => h1 v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

omit [Fintype V] in
theorem connected_of_iso (hn : 3 ≤ n) (e : G ≃g cycleGraph n) : G.Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact e.connected_iff.2 connected_cycleGraph_add_one

omit [Fintype V] in
/-- The sequence of the vertices of a cycle. -/
theorem exists_isCyclicSequence (hn : 3 ≤ n) (e : G ≃g cycleGraph n) :
    ∃ f : ℕ → V, IsCyclicSequence G n f ∧ ∀ x, ∃ i < n, f i = x := by
  refine ⟨_, (isCyclicSequence_cycleGraph (by omega)).map (fun u v => e.symm.map_adj_iff.2)
    e.symm.injective, fun x => ⟨e x, (e x).2, ?_⟩⟩
  have : (⟨(e x : ℕ) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = e x :=
    Fin.ext (Nat.mod_eq_of_lt (e x).2)
  simp only [Function.comp_apply, this]
  exact e.symm_apply_apply x

/-- **Proposition 5.5 (i)** of arXiv:2609.38628: for `k ≥ 2` connected partitions of a cycle with
at most `k - 1` parts there is a rainbow partition. -/
theorem proposition_5_5_i (hn : 3 ≤ n) (e : G ≃g cycleGraph n) (hk : 2 ≤ k)
    (P : Fin k → Finpartition (univ : Finset V)) (hP : ∀ i, IsConnectedPartition G (P i))
    (hcard : ∀ i, #(P i).parts ≤ k - 1) : ∃ B, IsRainbow G P B := by
  obtain ⟨T, hTG, hT⟩ := (connected_of_iso hn e).exists_isTree_le
  choose P' hP' hcard' hsub using fun i => exists_refinement_spanning hT hTG (P i) (hP i)
  have h1 := card_edgeFinset_of_iso hn e
  have h2 := hT.card_edgeFinset
  have h3 := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin] at h3
  obtain ⟨⟨B, hB⟩, -⟩ := theorem_1_1 hT (by omega) P' hP' fun i => by
    have := hcard' i
    have := hcard i
    omega
  refine ⟨B, hB.allocation, fun i hi => (hB.connected i hi).mono hTG, fun i hi => ?_⟩
  obtain ⟨S, hS, h⟩ := hB.subset i hi
  obtain ⟨S', hS', h'⟩ := hsub i S hS
  exact ⟨S', hS', h.trans h'⟩

/-- **Proposition 5.5 (ii)** of arXiv:2609.38628: a cycle with at least four vertices has partitions
`P₁`, `P₂` into two connected sets such that no part of `P₁` together with a part of `P₂` covers the
vertices. -/
theorem proposition_5_5_ii (hn : 4 ≤ n) (e : G ≃g cycleGraph n) :
    ∃ P₁ P₂ : Finpartition (univ : Finset V), IsConnectedPartition G P₁ ∧
      IsConnectedPartition G P₂ ∧ #P₁.parts = 2 ∧ #P₂.parts = 2 ∧
      ∀ S₁ ∈ P₁.parts, ∀ S₂ ∈ P₂.parts, S₁ ∪ S₂ ≠ univ := by
  obtain ⟨f, hf, -⟩ := exists_isCyclicSequence (by omega) e
  obtain ⟨P₁, P₂, h1, h2, h3, h4, h⟩ := exists_crossing_partitions (connected_of_iso (by omega) e)
    (hasLongCycle_iff.2 ⟨n, hn, f, hf⟩)
  refine ⟨P₁, P₂, h1, h2, h3, h4, fun S₁ hS₁ S₂ hS₂ hu => ?_⟩
  obtain ⟨x, hx1, hx2⟩ := (h S₁ hS₁ S₂ hS₂).2
  rcases mem_union.1 (hu.symm ▸ mem_univ x : x ∈ S₁ ∪ S₂) with hx | hx
  exacts [hx1 hx, hx2 hx]

/-- The partition of a cycle with `k²` vertices into `k` segments of `k` vertices, starting with the
vertex `f a`. -/
theorem exists_segment_partition {f : ℕ → V} (hk : 0 < k) (hf : IsCyclicSequence G (k * k) f)
    (hsurj : ∀ x, ∃ i < k * k, f i = x) (a : ℕ) :
    ∃ P : Finpartition (univ : Finset V), IsConnectedPartition G P ∧ #P.parts = k ∧
      ∀ S ∈ P.parts, ∃ t < k, S = (Ico (a + t * k) (a + t * k + k)).image f := by
  have hseg : ∀ t < k, t * k + k ≤ k * k := fun t ht => by
    have := Nat.mul_le_mul_right k (show t + 1 ≤ k from ht)
    rwa [Nat.add_mul, one_mul] at this
  let I : ℕ → Finset V := fun t => (Ico (a + t * k) (a + t * k + k)).image f
  -- a vertex determines its segment
  have huniq : ∀ t < k, ∀ s < k, ∀ x ∈ I t, x ∈ I s → t = s := by
    have key : ∀ t s, t < s → s < k → ∀ x ∈ I t, x ∉ I s := fun t s hts hs x hx hx' => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj, h⟩ := mem_image.1 hx'
      rw [mem_Ico] at hi hj
      have h1 := Nat.mul_le_mul_right k (show t + 1 ≤ s from hts)
      rw [Nat.add_mul, one_mul] at h1
      have h2 := hseg s hs
      exact hf.ne (by omega) (by omega) h.symm
    intro t ht s hs x hx hx'
    rcases lt_trichotomy t s with h | h | h
    exacts [absurd hx' (key t s h hs x hx), h, absurd hx (key s t h ht x hx')]
  have hcov : ∀ x, ∃ t < k, x ∈ I t := fun x => by
    obtain ⟨i, hi, rfl⟩ := hsurj x
    obtain ⟨j, hj, hij⟩ : ∃ j < k * k, f (a + j) = f i := by
      have hpos : 0 < k * k := Nat.mul_pos hk hk
      refine ⟨(i + (k * k - a % (k * k))) % (k * k), Nat.mod_lt _ hpos, ?_⟩
      rw [hf.eq_iff hpos]
      have h1 : a + (i + (k * k - a % (k * k))) % (k * k) ≡
          a % (k * k) + (i + (k * k - a % (k * k))) [MOD k * k] :=
        (Nat.mod_modEq a _).symm.add (Nat.mod_modEq _ _)
      refine h1.trans ?_
      have h2 := Nat.mod_lt a hpos
      rw [show a % (k * k) + (i + (k * k - a % (k * k))) = i + k * k by omega]
      exact Nat.add_mod_right _ _
    refine ⟨j / k, (Nat.div_lt_iff_lt_mul hk).2 hj, mem_image.2 ⟨a + j, mem_Ico.2 ?_, hij⟩⟩
    have h1 := Nat.div_add_mod j k
    have h2 := Nat.mod_lt j hk
    rw [Nat.mul_comm] at h1
    omega
  have hne : ∀ t, (I t).Nonempty := fun t =>
    (nonempty_Ico.2 (by omega)).image f
  refine ⟨Finpartition.ofExistsUnique ((range k).image I) (fun _ _ => subset_univ _) (fun x _ => ?_)
    fun h => ?_, fun S hS => ?_, ?_, fun S hS => ?_⟩
  · obtain ⟨t, ht, hx⟩ := hcov x
    refine ⟨I t, ⟨mem_image_of_mem I (mem_range.2 ht), hx⟩, ?_⟩
    rintro S ⟨hS, hxS⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hS
    rw [huniq s (mem_range.1 hs) t ht x hxS hx]
  · obtain ⟨t, -, h⟩ := mem_image.1 h
    exact (hne t).ne_empty h
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hS
    exact hf.connected_segment _ _ (by omega)
  · change #((range k).image I) = k
    rw [card_image_of_injOn, card_range]
    intro t ht s hs h
    obtain ⟨x, hx⟩ := hne t
    exact huniq t (mem_range.1 ht) s (mem_range.1 hs) x hx (h ▸ hx)
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hS
    exact ⟨t, mem_range.1 ht, rfl⟩

/-- **Proposition 5.5 (iii)** of arXiv:2609.38628: a cycle with exactly `k²` vertices, where `k ≥
2`, has connected partitions `P 1, …, P k` with `k` parts that admit no rainbow partition. -/
theorem proposition_5_5_iii (hk : 2 ≤ k) (e : G ≃g cycleGraph (k ^ 2)) :
    ∃ P : Fin k → Finpartition (univ : Finset V), (∀ i, IsConnectedPartition G (P i)) ∧
      (∀ i, #(P i).parts = k) ∧ ¬ ∃ B, IsRainbow G P B := by
  rw [pow_two] at e
  have hkk : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
  obtain ⟨f, hf, hsurj⟩ := exists_isCyclicSequence (by omega) e
  choose P hP hcard hseg using fun i : Fin k =>
    exists_segment_partition (by omega) hf hsurj (i : ℕ)
  refine ⟨P, hP, hcard, fun ⟨B, hB⟩ => ?_⟩
  -- every piece has `k` vertices and is a part
  have hle : ∀ i, #(B i) ≤ k := fun i => by
    rcases (B i).eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨S, hS, hBS⟩ := hB.subset i h
      obtain ⟨t, -, rfl⟩ := hseg i S hS
      refine (card_le_card hBS).trans (card_image_le.trans ?_)
      rw [Nat.card_Ico]
      omega
  have hsum : ∑ i, #(B i) = ∑ _i : Fin k, k := by
    rw [← card_biUnion fun i _ j _ hij => hB.allocation.disjoint hij, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    have : univ.biUnion B = univ := eq_univ_of_forall fun x => by
      obtain ⟨i, hi⟩ := hB.allocation.exists_mem x
      exact mem_biUnion.2 ⟨i, mem_univ i, hi⟩
    rw [this, card_univ, Fintype.card_congr e.toEquiv, Fintype.card_fin]
  have heq : ∀ i, #(B i) = k := fun i =>
    (sum_eq_sum_iff_of_le fun i _ => hle i).1 hsum i (mem_univ i)
  have hB' : ∀ i, ∃ t < k, B i = (Ico (i + t * k) (i + t * k + k)).image f := fun i => by
    obtain ⟨S, hS, hBS⟩ := hB.subset i (card_pos.1 (by rw [heq i]; omega))
    obtain ⟨t, ht, rfl⟩ := hseg i S hS
    refine ⟨t, ht, eq_of_subset_of_card_le hBS ?_⟩
    rw [heq i]
    refine card_image_le.trans ?_
    rw [Nat.card_Ico]
    omega
  -- the vertex after the first piece belongs to another piece
  obtain ⟨t, ht, h0⟩ := hB' ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := hB.allocation.exists_mem (f (t * k + k))
  obtain ⟨s, hs, hBj⟩ := hB' j
  have hlast : f (t * k + k - 1) ∈ B ⟨0, by omega⟩ := by
    rw [h0]
    exact mem_image_of_mem f (mem_Ico.2 (by simp only; omega))
  rw [hBj] at hj
  obtain ⟨m, hm, hfm⟩ := mem_image.1 hj
  rw [mem_Ico] at hm
  have hmod := (hf.eq_iff (by omega)).1 hfm
  rcases hm.1.eq_or_lt with h | h
  · -- both pieces start at indices in the same residue class
    have h1 : (j : ℕ) + s * k ≡ t * k + k [MOD k] := by
      rw [h]
      exact hmod.of_mul_right k
    have h2 : (j : ℕ) ≡ 0 [MOD k] := by
      simpa [Nat.ModEq] using h1
    have h3 : (j : ℕ) = 0 := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt j.2, Nat.zero_mod] at h2
      exact h2
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext h3
    rw [← hBj, hj0, h0] at hj
    obtain ⟨m', hm', h4⟩ := mem_image.1 hj
    rw [mem_Ico] at hm'
    simp only at hm'
    exact hf.ne (by omega) (by omega) h4
  · -- the last vertex of the first piece also belongs to the other piece
    have h1 : f (m - 1) = f (t * k + k - 1) := by
      rw [hf.eq_iff (by omega)]
      refine Nat.ModEq.add_right_cancel' 1 ?_
      rwa [show m - 1 + 1 = m by omega, show t * k + k - 1 + 1 = t * k + k by omega]
    have h2 : f (t * k + k - 1) ∈ B j := by
      rw [hBj, ← h1]
      exact mem_image_of_mem f (mem_Ico.2 (by omega))
    have h3 : j = ⟨0, by omega⟩ := hB.allocation.eq_of_mem h2 hlast
    rw [← hBj, h3, h0] at hj
    obtain ⟨m', hm', h4⟩ := mem_image.1 hj
    rw [mem_Ico] at hm'
    simp only at hm'
    exact hf.ne (by omega) (by omega) h4

end RainbowTrees
