module

public import RainbowTrees.StarGraph
public import RainbowTrees.Goods
public import RainbowTrees.Chores

/-!
# The graphs with rainbow partitions

Lemma 7.3 and Theorem 7.4 of arXiv:2609.38628: the connected graphs with the rainbow partition
property, and those with the packing property, are the triangular cacti, which are the connected
graphs without cycles of length at least four.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices of `G` in a set of vertices of the star graph. -/
def trace (R : Finset (StarVertex G)) : Finset V := R.preimage .inl StarVertex.inl_injective.injOn

theorem mem_trace {R : Finset (StarVertex G)} {x : V} : x ∈ trace R ↔ .inl x ∈ R := mem_preimage

/-- Connected sets of the star graph contain no vertex of `G` or a connected set of vertices of
`G`. -/
theorem isConnectedSet_trace {R : Finset (StarVertex G)} (hR : IsConnectedSet (starGraph G) R)
    (hne : (trace R).Nonempty) : IsConnectedSet G (trace R) := by
  obtain ⟨u, hu⟩ := hne
  rw [IsConnectedSet, connected_iff_exists_forall_reachable]
  refine ⟨⟨u, hu⟩, fun ⟨v, hv⟩ => ?_⟩
  -- the vertices that are connected to `u`, and the triangles whose vertices are connected to `u`
  let P : StarVertex G → Prop := fun a => ∀ x, (h : x ∈ trace R) →
    (a = .inl x ∨ ∃ t, a = .inr t ∧ x ∈ t.1) →
      (G.induce (trace R : Set V)).Reachable ⟨u, hu⟩ ⟨x, h⟩
  have hadj : ∀ {x y} (hx : x ∈ trace R) (hy : y ∈ trace R), G.Adj x y →
      (G.induce (trace R : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := fun hx hy h =>
    Adj.reachable (by simpa using h)
  have htri : ∀ {x y} (hx : x ∈ trace R) (hy : y ∈ trace R) (t : Triangles G), x ∈ t.1 → y ∈ t.1 →
      (G.induce (trace R : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := fun {x y} hx hy t hxt hyt => by
    by_cases hxy : x = y
    · subst hxy
      exact .rfl
    · exact hadj hx hy (t.2.isClique hxt hyt hxy)
  have key : ∀ b : ((R : Finset (StarVertex G)) : Set (StarVertex G)), P b.1 := by
    intro b
    have h := (reachable_iff_reflTransGen _ _).1
      (hR.preconnected ⟨.inl u, mem_trace.1 hu⟩ b)
    induction h with
    | refl =>
      rintro x hx (h | ⟨t, h, -⟩)
      · obtain rfl := StarVertex.inl_injective h
        exact .rfl
      · exact absurd h (by simp)
    | @tail a b _ hab ih =>
      have hab : (starGraph G).Adj a.1 b.1 := by simpa using hab
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      intro x hx hxb
      rcases a with y | t
      · have hy : y ∈ trace R := mem_trace.2 ha
        refine (ih y hy (.inl rfl)).trans ?_
        rcases hxb with rfl | ⟨t, rfl, hxt⟩
        · exact hadj hy hx (starGraph_inl_inl.1 hab).1
        · exact htri hy hx t (starGraph_inl_inr.1 hab) hxt
      · rcases hxb with rfl | ⟨t', rfl, -⟩
        · exact ih x hx (.inr ⟨t, rfl, starGraph_inr_inl.1 hab⟩)
        · exact hab.elim
  exact key ⟨.inl v, mem_trace.1 hv⟩ v hv (.inl rfl)

variable [Fintype V]

/-- **Extension of partitions** (proof of Lemma 7.3 of arXiv:2609.38628): a connected partition of a
graph extends to a connected partition of the star graph with the same number of parts. -/
theorem exists_extended_partition (P : Finpartition (univ : Finset V))
    (hP : IsConnectedPartition G P) :
    ∃ P' : Finpartition (univ : Finset (StarVertex G)), IsConnectedPartition (starGraph G) P' ∧
      #P'.parts = #P.parts ∧ ∀ S' ∈ P'.parts, trace S' ∈ P.parts := by
  -- a part for every triangle
  have hφ : ∀ t : Triangles G, ∃ S ∈ P.parts, (∃ x ∈ t.1, x ∈ S) ∧
      ∀ x ∈ t.1, ∀ y ∈ t.1, x ≠ y → P.part x = P.part y → S = P.part x := by
    intro t
    have hmem : ∀ x, P.part x ∈ P.parts ∧ x ∈ P.part x := fun x =>
      ⟨P.part_mem.2 (mem_univ x), P.mem_part (mem_univ x)⟩
    by_cases h : ∃ x ∈ t.1, ∃ y ∈ t.1, x ≠ y ∧ P.part x = P.part y
    · obtain ⟨x, hx, y, hy, hxy, h⟩ := h
      refine ⟨P.part x, (hmem x).1, ⟨x, hx, (hmem x).2⟩, fun a ha b hb hab h' => ?_⟩
      obtain ⟨z, -, -, -, -, -, ht⟩ := t.exists_third hx hy hxy
      rw [ht] at ha hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl
      · rfl
      · exact h
      · rcases hb with rfl | rfl | rfl
        exacts [h'.symm, h.trans h'.symm, absurd rfl hab]
    · obtain ⟨x, hx⟩ := card_pos.1 (by rw [t.2.card_eq]; omega : 0 < #t.1)
      exact ⟨P.part x, (hmem x).1, ⟨x, hx, (hmem x).2⟩, fun a ha b hb hab h' =>
        absurd ⟨a, ha, b, hb, hab, h'⟩ h⟩
  choose φ hφP hφne hφ using hφ
  let g : StarVertex G → Finset V := fun a => match a with
    | .inl x => P.part x
    | .inr t => φ t
  have hg : ∀ a, g a ∈ P.parts := by
    rintro (x | t)
    exacts [P.part_mem.2 (mem_univ x), hφP t]
  let E : Finset V → Finset (StarVertex G) := fun S => univ.filter fun a => g a = S
  have hE : ∀ {S a}, a ∈ E S ↔ g a = S := by simp [E]
  have htrace : ∀ S ∈ P.parts, trace (E S) = S := fun S hS => by
    ext x
    rw [mem_trace, hE]
    exact ⟨fun h => h ▸ P.mem_part (mem_univ x), fun h => P.part_eq_of_mem hS h⟩
  have hinj : Set.InjOn E P.parts := fun S hS S' hS' h => by
    rw [← htrace S hS, ← htrace S' hS', h]
  refine ⟨Finpartition.ofExistsUnique (P.parts.image E) (fun _ _ => subset_univ _)
    (fun a _ => ⟨E (g a), ⟨mem_image_of_mem E (hg a), hE.2 rfl⟩, ?_⟩) ?_, ?_,
    card_image_of_injOn hinj, ?_⟩
  · rintro S' ⟨hS', ha⟩
    obtain ⟨S, -, rfl⟩ := mem_image.1 hS'
    rw [hE.1 ha]
  · intro h
    obtain ⟨S, hS, h⟩ := mem_image.1 h
    obtain ⟨x, hx⟩ := (hP S hS).nonempty
    have hxE : StarVertex.inl x ∈ E S := hE.2 (P.part_eq_of_mem hS hx)
    rw [h] at hxE
    exact notMem_empty _ hxE
  · intro S' hS'
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hS'
    obtain ⟨u, hu⟩ := (hP S hS).nonempty
    have hl : ∀ {x}, x ∈ S → (.inl x : StarVertex G) ∈ E S := fun hx =>
      hE.2 (P.part_eq_of_mem hS hx)
    rw [IsConnectedSet, connected_iff_exists_forall_reachable]
    refine ⟨⟨.inl u, hl hu⟩, ?_⟩
    have key : ∀ z : (S : Set V), ((starGraph G).induce (E S : Set (StarVertex G))).Reachable
        ⟨.inl u, hl hu⟩ ⟨.inl z.1, hl z.2⟩ := by
      intro z
      have hz := (reachable_iff_reflTransGen _ _).1 ((hP S hS).preconnected ⟨u, hu⟩ z)
      induction hz with
      | refl => exact .rfl
      | @tail y z _ hyz ih =>
        have hyz : G.Adj y.1 z.1 := by simpa using hyz
        refine ih.trans ?_
        by_cases h : InTriangle G y.1 z.1
        · obtain ⟨t, hyt, hzt⟩ := h
          have hy := P.part_eq_of_mem hS y.2
          have hz := P.part_eq_of_mem hS z.2
          have ht : (.inr t : StarVertex G) ∈ E S :=
            hE.2 ((hφ t _ hyt _ hzt hyz.ne (hy.trans hz.symm)).trans hy)
          exact (Adj.reachable (v := ⟨.inr t, ht⟩) (by simpa using starGraph_inl_inr.2 hyt)).trans
            (Adj.reachable (by simpa using starGraph_inr_inl.2 hzt))
        · exact Adj.reachable (by simpa using starGraph_inl_inl.2 ⟨hyz, h⟩)
    rintro ⟨x | t, ha⟩
    · exact key ⟨x, htrace S hS ▸ mem_trace.2 ha⟩
    · obtain ⟨x, hxt, hx⟩ := hφne t
      have hxS : x ∈ S := (hE.1 ha : φ t = S) ▸ hx
      exact (key ⟨x, hxS⟩).trans (Adj.reachable (by simpa using starGraph_inl_inr.2 hxt))
  · intro S' hS'
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hS'
    rwa [htrace S hS]

/-- **Lemma 7.3** of arXiv:2609.38628: triangular cacti have the rainbow partition property. -/
theorem lemma_7_3_rainbow (hG : IsTriangularCactus G) : RainbowPartitionProperty G := by
  intro k hk P hP hcard
  choose P' hP' hcard' htr using fun i => exists_extended_partition (P i) (hP i)
  obtain ⟨⟨B, hB⟩, -⟩ := theorem_1_1 (isTree_starGraph hG.1 ((lemma_7_2 hG.1).2 hG)) hk P' hP'
    fun i => (hcard' i).trans_le (hcard i)
  refine ⟨fun i => trace (B i), ⟨fun i j hij => Finset.disjoint_left.2 fun x hx hx' => ?_,
    fun x => ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
  · exact hij (hB.allocation.eq_of_mem (mem_trace.1 hx) (mem_trace.1 hx'))
  · obtain ⟨i, hi⟩ := hB.allocation.exists_mem (.inl x)
    exact ⟨i, mem_trace.2 hi⟩
  · exact isConnectedSet_trace (hB.connected i ⟨_, mem_trace.1 hi.choose_spec⟩) hi
  · obtain ⟨S, hS, h⟩ := hB.subset i ⟨_, mem_trace.1 hi.choose_spec⟩
    exact ⟨_, htr i S hS, fun x hx => mem_trace.2 (h (mem_trace.1 hx))⟩

/-- **Lemma 7.3** of arXiv:2609.38628: triangular cacti have the packing property. -/
theorem lemma_7_3_packing (hG : IsTriangularCactus G) : PackingProperty G := by
  intro k hk _ P hP hcard
  choose P' hP' hcard' htr using fun i => exists_extended_partition (P i) (hP i)
  obtain ⟨A, hA, h⟩ := proposition_6_4 (isTree_starGraph hG.1 ((lemma_7_2 hG.1).2 hG)) hk
    (fun i => (P' i).parts) (fun i => ((hcard' i).trans (hcard i)).ge) hP'
    fun i => (P' i).disjoint
  refine ⟨fun i => trace (A i), ⟨fun i j hij => Finset.disjoint_left.2 fun x hx hx' => ?_,
    fun x => ?_⟩, fun i => ?_⟩
  · exact hij (hA.eq_of_mem (mem_trace.1 hx) (mem_trace.1 hx'))
  · obtain ⟨i, hi⟩ := hA.exists_mem (.inl x)
    exact ⟨i, mem_trace.2 hi⟩
  · obtain ⟨h1, S, hS, h2⟩ := h i
    have hsub : trace S ⊆ trace (A i) := fun x hx => mem_trace.2 (h2 (mem_trace.1 hx))
    have hne := (hP i _ (htr i S hS)).nonempty
    exact ⟨isConnectedSet_trace h1 (hne.mono hsub), _, htr i S hS, hsub⟩

/-- **Theorem 7.4** of arXiv:2609.38628: for a finite connected graph `G` the following statements
are equivalent: `G` is a triangular cactus; `G` contains no cycle of length at least four; `G` has
the rainbow partition property; `G` has the packing property. -/
theorem theorem_7_4 (hG : G.Connected) :
    List.TFAE [IsTriangularCactus G, ¬ HasLongCycle G, RainbowPartitionProperty G,
      PackingProperty G] := by
  tfae_have 2 ↔ 1 := lemma_7_2 hG
  tfae_have 1 → 3 := lemma_7_3_rainbow
  tfae_have 1 → 4 := lemma_7_3_packing
  tfae_have 3 → 2 := fun h h' => (lemma_7_1_properties hG h').1 h
  tfae_have 4 → 2 := fun h h' => (lemma_7_1_properties hG h').2 h
  tfae_finish

/-- **Theorem 7.4 and chores** (the remark after Theorem 7.4 of arXiv:2609.38628): a finite
connected graph admits connected MMS allocations of chores for all monotone costs and all numbers
of agents if and only if it is a triangular cactus. -/
theorem theorem_7_4_chores (hG : G.Connected) :
    IsTriangularCactus G ↔ ∀ n, 1 ≤ n → ∀ κ : Fin n → Finset V → ℝ, (∀ i, IsMonotoneCost (κ i)) →
      ∃ B, IsMMSAllocation G κ B := by
  have := hG.nonempty
  constructor
  · intro h n hn κ hκ
    choose P hP hmms using fun i => (isLeast_mms hG (κ i) hn).1
    obtain ⟨B, hB⟩ := lemma_7_3_rainbow h n hn P (fun i => (hP i).1) fun i => (hP i).2
    exact ⟨B, hB.isMMSAllocation hG hκ hmms⟩
  · intro h
    by_contra hcactus
    obtain ⟨P, hP, hcard, hno, -⟩ := lemma_7_1 hG (not_not.1 (mt (lemma_7_2 hG).1 hcactus))
    -- a set is free if it is contained in a member of the partition, and it costs one otherwise
    let κ : Fin 2 → Finset V → ℝ := fun i X => if ∃ S ∈ (P i).parts, X ⊆ S then 0 else 1
    have hκ : ∀ i, IsMonotoneCost (κ i) := fun i => by
      refine ⟨ite_eq_left ?_, fun X Y hXY => ?_⟩
      · obtain ⟨S, hS⟩ := parts_nonempty (P i)
        exact ⟨S, hS, empty_subset S⟩
      · dsimp only [κ]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact zero_le_one
        · obtain ⟨S, hS, hY⟩ := h2
          exact absurd ⟨S, hS, hXY.trans hY⟩ h1
        · exact le_rfl
    obtain ⟨B, hB, hcost⟩ := h 2 (by omega) κ hκ
    refine hno ⟨B, hB.allocation, hB.connected, fun i _ => ?_⟩
    by_contra hi
    have h1 : κ i (B i) = 1 := ite_eq_right hi
    have h2 : mms G (κ i) 2 ≤ 0 := (mms_le (κ i) (hP i) (hcard i).le).trans
      (maxCost_le fun S hS => (ite_eq_left ⟨S, hS, Subset.rfl⟩).le)
    linarith [hcost i]

end RainbowTrees
