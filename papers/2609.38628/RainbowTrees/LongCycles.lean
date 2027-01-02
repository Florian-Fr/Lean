module

public import RainbowTrees.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graphs with a long cycle

Lemma 7.1 of arXiv:2609.38628: a connected graph with a cycle of length at least four has two
partitions into two connected sets without a rainbow partition and without a packing.

A cycle of length `n` in a graph is given by its periodic sequence of vertices (`IsCyclicSequence`).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {f : ℕ → V}

/-! ### Cyclic sequences -/

/-- **The sequence of the vertices of a cycle** of length `n`: consecutive vertices are adjacent,
the sequence has the period `n`, and the first `n` vertices are different. -/
structure IsCyclicSequence (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop where
  /-- Consecutive vertices are adjacent. -/
  adj : ∀ i, G.Adj (f i) (f (i + 1))
  /-- The sequence is periodic. -/
  periodic : ∀ i, f (i + n) = f i
  /-- The vertices of one period are different. -/
  injOn : ∀ i < n, ∀ j < n, f i = f j → i = j

theorem IsCyclicSequence.mod (hf : IsCyclicSequence G n f) (i : ℕ) : f (i % n) = f i :=
  (Function.Periodic.map_mod_nat hf.periodic i)

theorem IsCyclicSequence.eq_iff (hf : IsCyclicSequence G n f) (hn : 0 < n) {i j : ℕ} :
    f i = f j ↔ i ≡ j [MOD n] := by
  rw [← hf.mod i, ← hf.mod j]
  exact ⟨hf.injOn _ (Nat.mod_lt _ hn) _ (Nat.mod_lt _ hn), fun h => by rw [h]⟩

/-- Vertices whose indices differ by less than the length are different. -/
theorem IsCyclicSequence.ne (hf : IsCyclicSequence G n f) {i j : ℕ} (hij : i < j)
    (hj : j < i + n) : f i ≠ f j := fun h => by
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hij.le).1 ((hf.eq_iff (by omega)).1 h)
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [Nat.mul_zero] at hd
    omega
  · have := Nat.le_mul_of_pos_right n hd0
    omega

theorem IsCyclicSequence.shift (hf : IsCyclicSequence G n f) (a : ℕ) :
    IsCyclicSequence G n fun i => f (a + i) where
  adj i := hf.adj (a + i)
  periodic i := by rw [← add_assoc]; exact hf.periodic (a + i)
  injOn i hi j hj h := by
    rcases lt_trichotomy i j with h' | h' | h'
    exacts [absurd h (hf.ne (by omega) (by omega)), h', absurd h.symm (hf.ne (by omega) (by omega))]

/-- The vertices of the cycle graph. -/
theorem isCyclicSequence_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    IsCyclicSequence (cycleGraph n) n fun i => ⟨i % n, Nat.mod_lt _ (by omega)⟩ where
  adj i := by
    rw [cycleGraph_adj', Fin.sub_def, Fin.sub_def]
    refine .inr ?_
    have hr := Nat.mod_lt i (show 0 < n by omega)
    have h : (i + 1) % n = (i % n + 1) % n := by simp
    simp only [h]
    generalize i % n = r at hr
    rcases (show r + 1 ≤ n from hr).eq_or_lt with h' | h'
    · rw [h', Nat.mod_self, Nat.add_zero, show n - r = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_of_lt h', show n - r + (r + 1) = n + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
  periodic i := by simp
  injOn i hi j hj h := by
    simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg Fin.val h

/-- Injective homomorphisms map cycles to cycles. -/
theorem IsCyclicSequence.map {W : Type*} {H : SimpleGraph W} (hf : IsCyclicSequence G n f)
    {g : V → W} (hg : ∀ u v, G.Adj u v → H.Adj (g u) (g v)) (hinj : Function.Injective g) :
    IsCyclicSequence H n (g ∘ f) where
  adj i := hg _ _ (hf.adj i)
  periodic i := congrArg g (hf.periodic i)
  injOn i hi j hj h := hf.injOn i hi j hj (hinj h)

/-- **The graph contains a cycle of length at least four** (Section 7 of arXiv:2609.38628). -/
def HasLongCycle (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 4 ≤ p.length

theorem hasLongCycle_iff : HasLongCycle G ↔ ∃ n, 4 ≤ n ∧ ∃ f, IsCyclicSequence G n f := by
  constructor
  · rintro ⟨v, p, hp, h⟩
    obtain ⟨g⟩ := (cycleGraph_isContained_iff (n := p.length) (by omega)).2 ⟨v, p, hp, rfl⟩
    exact ⟨_, h, _, (isCyclicSequence_cycleGraph (by omega)).map (fun u v => g.toHom.map_adj)
      g.injective⟩
  · rintro ⟨n, hn, f, hf⟩
    have key : ∀ u v : Fin n, (v - u).val = 1 → G.Adj (f u) (f v) := fun u v h => by
      have h1 : (v : ℕ) ≡ u + 1 [MOD n] := by
        rw [Fin.sub_def] at h
        have h2 : (n - u + v) ≡ 1 [MOD n] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < n by omega)]
          exact h
        have h3 := h2.add_right (u : ℕ)
        have hu := u.2
        rw [show n - u + v + u = v + n by omega, Nat.add_comm 1] at h3
        exact (Nat.add_mod_right _ _).symm.trans h3
      rw [(hf.eq_iff (by omega)).2 h1]
      exact hf.adj u
    obtain ⟨v, p, hp, hpn⟩ := (cycleGraph_isContained_iff (n := n) (by omega)).1
      ⟨⟨fun i => f i, fun {u v} h => (cycleGraph_adj'.1 h).elim (fun h => (key v u h).symm)
        (key u v)⟩, fun i j h => Fin.ext (hf.injOn _ i.2 _ j.2 h)⟩
    exact ⟨v, p, hp, hpn ▸ hn⟩

/-! ### Connected sets -/

theorem isConnectedSet_singleton (v : V) : IsConnectedSet G {v} := by
  rw [IsConnectedSet, coe_singleton]
  exact (induce_singleton_eq_top _ _).symm ▸ connected_top

/-- Adding a vertex that is adjacent to a vertex of a connected set. -/
theorem IsConnectedSet.insert {S : Finset V} (hS : IsConnectedSet G S) {u v : V} (hu : u ∈ S)
    (huv : G.Adj u v) : IsConnectedSet G (insert v S) := by
  have h := induce_union_connected hS.preconnected
    (induce_pair_connected_of_adj huv).preconnected ⟨u, hu, by simp⟩
  have hset : ((S : Set V) ∪ {u, v}) = ((Insert.insert v S : Finset V) : Set V) := by
    ext x
    simp only [Set.mem_union, mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, mem_insert]
    constructor
    · rintro (h | rfl | h)
      exacts [.inr h, .inr hu, .inl h]
    · rintro (h | h)
      exacts [.inr (.inr h), .inl h]
  rw [IsConnectedSet, ← hset]
  exact h

/-- Segments of a cyclic sequence are connected. -/
theorem IsCyclicSequence.connected_segment (hf : IsCyclicSequence G n f) (a b : ℕ) (hab : a < b) :
    IsConnectedSet G ((Ico a b).image f) := by
  induction b, hab using Nat.le_induction with
  | base => simpa using isConnectedSet_singleton (f a)
  | succ b hab ih =>
    have h : Ico a (b + 1) = insert b (Ico a b) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    have hab : a < b := hab
    rw [h, image_insert]
    have hb : b - 1 + 1 = b := by omega
    refine ih.insert (mem_image_of_mem f (mem_Ico.2 ⟨by omega, by omega⟩ : b - 1 ∈ Ico a b)) ?_
    simpa [hb] using hf.adj (b - 1)

variable [Fintype V]

/-- **Extending two disjoint connected sets to a partition** of a connected graph into two connected
sets. -/
theorem exists_extension (hG : G.Connected) : ∀ (m : ℕ) (X Y : Finset V),
    #(univ \ (X ∪ Y)) = m → Disjoint X Y → IsConnectedSet G X → IsConnectedSet G Y →
      ∃ X' Y' : Finset V, X ⊆ X' ∧ Y ⊆ Y' ∧ Disjoint X' Y' ∧ X' ∪ Y' = univ ∧
        IsConnectedSet G X' ∧ IsConnectedSet G Y' := by
  intro m
  induction m with
  | zero =>
    intro X Y hm hd hX hY
    refine ⟨X, Y, Subset.rfl, Subset.rfl, hd, ?_, hX, hY⟩
    exact univ_subset_iff.1 (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hm))
  | succ m ih =>
    intro X Y hm hd hX hY
    -- an edge that leaves the union
    obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ X ∪ Y, ∃ v ∉ X ∪ Y, G.Adj u v := by
      by_contra! h
      obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #(univ \ (X ∪ Y)))
      obtain ⟨x, hx⟩ := hX.nonempty
      have hind : ∀ y, y ∈ X ∪ Y := fun y => by
        have hxy := (reachable_iff_reflTransGen _ _).1 (hG.preconnected x y)
        induction hxy with
        | refl => exact mem_union_left Y hx
        | tail _ hab ih => exact by_contra fun hb => h _ ih _ hb hab
      exact (mem_sdiff.1 hz).2 (hind z)
    have hvX : v ∉ X := fun h => hv (mem_union_left Y h)
    have hvY : v ∉ Y := fun h => hv (mem_union_right X h)
    have hcard : ∀ Z : Finset V, Z = insert v (X ∪ Y) → #(univ \ Z) = m := fun Z hZ => by
      rw [hZ, sdiff_insert, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ v, hv⟩), hm,
        Nat.add_sub_cancel]
    rcases mem_union.1 hu with hu | hu
    · obtain ⟨X', Y', h1, h2, h3⟩ := ih (insert v X) Y (hcard _ (insert_union ..))
        (disjoint_insert_left.2 ⟨hvY, hd⟩) (hX.insert hu huv) hY
      exact ⟨X', Y', (subset_insert v X).trans h1, h2, h3⟩
    · obtain ⟨X', Y', h1, h2, h3⟩ := ih X (insert v Y) (hcard _ (union_insert ..))
        (disjoint_insert_right.2 ⟨hvX, hd⟩) hX (hY.insert hu huv)
      exact ⟨X', Y', h1, (subset_insert v Y).trans h2, h3⟩

/-- The partition into two sets. -/
theorem exists_partition_pair {X Y : Finset V} (hd : Disjoint X Y) (hu : X ∪ Y = univ)
    (hX : IsConnectedSet G X) (hY : IsConnectedSet G Y) :
    ∃ P : Finpartition (univ : Finset V), IsConnectedPartition G P ∧ #P.parts = 2 ∧
      ∀ S ∈ P.parts, S = X ∨ S = Y := by
  have hne : X ≠ Y := fun h => by
    obtain ⟨x, hx⟩ := hX.nonempty
    exact Finset.disjoint_left.1 hd hx (h ▸ hx)
  let P : Finpartition (univ : Finset V) := Finpartition.ofExistsUnique {X, Y}
    (fun _ _ => subset_univ _) (fun x _ => by
      rcases mem_union.1 (hu.symm ▸ mem_univ x : x ∈ X ∪ Y) with h | h
      · refine ⟨X, ⟨by simp, h⟩, ?_⟩
        rintro S ⟨hS, hxS⟩
        rcases mem_insert.1 hS with rfl | hS
        exacts [rfl, absurd (mem_singleton.1 hS ▸ hxS) (Finset.disjoint_left.1 hd h)]
      · refine ⟨Y, ⟨by simp, h⟩, ?_⟩
        rintro S ⟨hS, hxS⟩
        rcases mem_insert.1 hS with rfl | hS
        exacts [absurd h (Finset.disjoint_left.1 hd hxS), mem_singleton.1 hS])
    (by
      rw [mem_insert, mem_singleton]
      rintro (h | h)
      exacts [hX.nonempty.ne_empty h.symm, hY.nonempty.ne_empty h.symm])
  have hP : ∀ S ∈ P.parts, S = X ∨ S = Y := fun S hS => by
    rcases mem_insert.1 hS with h | h
    exacts [.inl h, .inr (mem_singleton.1 h)]
  refine ⟨P, fun S hS => ?_, card_pair hne, hP⟩
  rcases hP S hS with rfl | rfl
  exacts [hX, hY]

/-- **The two partitions of a graph with a long cycle** (proof of Lemma 7.1 of arXiv:2609.38628):
there are partitions `P₁`, `P₂` into two connected sets such that every part of `P₁` meets every
part of `P₂` and no part of `P₁` together with a part of `P₂` covers the vertices. -/
theorem exists_crossing_partitions (hG : G.Connected) (h : HasLongCycle G) :
    ∃ P₁ P₂ : Finpartition (univ : Finset V), IsConnectedPartition G P₁ ∧
      IsConnectedPartition G P₂ ∧ #P₁.parts = 2 ∧ #P₂.parts = 2 ∧
      ∀ S₁ ∈ P₁.parts, ∀ S₂ ∈ P₂.parts, (∃ x, x ∈ S₁ ∧ x ∈ S₂) ∧ ∃ x, x ∉ S₁ ∧ x ∉ S₂ := by
  obtain ⟨n, hn, f, hf⟩ := hasLongCycle_iff.1 h
  -- two consecutive vertices and the other vertices of the cycle
  have hdisj : ∀ a b : ℕ, a < b → b < a + n →
      Disjoint ((Ico a b).image f) ((Ico b (a + n)).image f) := fun a b hab hb => by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, h⟩ := mem_image.1 hx'
    rw [mem_Ico] at hi hj
    exact hf.ne (by omega) (by omega) h.symm
  have key : ∀ a : ℕ, ∃ X Y : Finset V, f a ∈ X ∧ f (a + 1) ∈ X ∧
      (∀ i, a + 2 ≤ i → i < a + n → f i ∈ Y) ∧ Disjoint X Y ∧ X ∪ Y = univ ∧
      IsConnectedSet G X ∧ IsConnectedSet G Y := fun a => by
    obtain ⟨X, Y, hX, hY, h⟩ := exists_extension hG _ _ _ rfl
      (hdisj a (a + 2) (by omega) (by omega)) (hf.connected_segment _ _ (by omega))
      (hf.connected_segment _ _ (by omega))
    exact ⟨X, Y, hX (mem_image_of_mem f (by simp)), hX (mem_image_of_mem f (by simp)),
      fun i h1 h2 => hY (mem_image_of_mem f (mem_Ico.2 ⟨h1, h2⟩)), h⟩
  obtain ⟨X, Y, hX0, hX1, hY', hd, hu, hX, hY⟩ := key 0
  obtain ⟨Z, W, hZ1, hZ2, hW', hd', hu', hZ, hW⟩ := key 1
  have hY2 : f 2 ∈ Y := hY' 2 (by omega) (by omega)
  have hY3 : f 3 ∈ Y := hY' 3 (by omega) (by omega)
  have hW3 : f 3 ∈ W := hW' 3 (by omega) (by omega)
  have hW0 : f 0 ∈ W := by
    rw [← hf.periodic 0]
    exact hW' (0 + n) (by omega) (by omega)
  obtain ⟨P₁, hP₁, hc₁, h₁⟩ := exists_partition_pair hd hu hX hY
  obtain ⟨P₂, hP₂, hc₂, h₂⟩ := exists_partition_pair hd' hu' hZ hW
  refine ⟨P₁, P₂, hP₁, hP₂, hc₁, hc₂, fun S₁ hS₁ S₂ hS₂ => ?_⟩
  have hl : ∀ {x}, x ∈ X → x ∉ Y := fun h => Finset.disjoint_left.1 hd h
  have hl' : ∀ {x}, x ∈ Z → x ∉ W := fun h => Finset.disjoint_left.1 hd' h
  rcases h₁ S₁ hS₁ with rfl | rfl <;> rcases h₂ S₂ hS₂ with rfl | rfl
  · exact ⟨⟨_, hX1, hZ1⟩, _, fun h => hl h hY3, fun h => hl' h hW3⟩
  · exact ⟨⟨_, hX0, hW0⟩, _, fun h => hl h hY2, hl' hZ2⟩
  · exact ⟨⟨_, hY2, hZ2⟩, _, hl hX0, fun h => hl' h hW0⟩
  · exact ⟨⟨_, hY3, hW3⟩, _, hl hX1, hl' hZ1⟩

/-- **Lemma 7.1** of arXiv:2609.38628: if a connected graph contains a cycle of length at least
four, then there are partitions `P 0`, `P 1` of the vertices into two connected sets for which
there is neither a rainbow partition nor a connected partition into sets `A 0`, `A 1` such that `A
i` contains a member of `P i`. -/
theorem lemma_7_1 (hG : G.Connected) (h : HasLongCycle G) :
    ∃ P : Fin 2 → Finpartition (univ : Finset V), (∀ i, IsConnectedPartition G (P i)) ∧
      (∀ i, #(P i).parts = 2) ∧ (¬ ∃ B, IsRainbow G P B) ∧
      ¬ ∃ A : Fin 2 → Finset V, IsAllocation A ∧
        ∀ i, IsConnectedSet G (A i) ∧ ∃ S ∈ (P i).parts, S ⊆ A i := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hc₁, hc₂, hcross⟩ := exists_crossing_partitions hG h
  have hne : ∀ P : Finpartition (univ : Finset V), #P.parts = 2 → ∃ S, S ∈ P.parts := fun P hP =>
    card_pos.1 (by omega)
  refine ⟨![P₁, P₂], Fin.forall_fin_two.2 ⟨hP₁, hP₂⟩, Fin.forall_fin_two.2 ⟨hc₁, hc₂⟩, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    have hsub : ∀ i, ∃ S ∈ (![P₁, P₂] i).parts, B i ⊆ S := fun i => by
      rcases (B i).eq_empty_or_nonempty with h | h
      · obtain ⟨S, hS⟩ := hne _ ((Fin.forall_fin_two.2 ⟨hc₁, hc₂⟩ :
          ∀ i, #(![P₁, P₂] i).parts = 2) i)
        exact ⟨S, hS, h ▸ empty_subset S⟩
      · exact hB.subset i h
    obtain ⟨S₁, hS₁, h1⟩ := hsub 0
    obtain ⟨S₂, hS₂, h2⟩ := hsub 1
    obtain ⟨x, hx1, hx2⟩ := (hcross S₁ hS₁ S₂ hS₂).2
    obtain ⟨i, hi⟩ := hB.allocation.exists_mem x
    fin_cases i
    exacts [hx1 (h1 hi), hx2 (h2 hi)]
  · rintro ⟨A, hA, h⟩
    obtain ⟨-, S₁, hS₁, h1⟩ := h 0
    obtain ⟨-, S₂, hS₂, h2⟩ := h 1
    obtain ⟨x, hx1, hx2⟩ := (hcross S₁ hS₁ S₂ hS₂).1
    exact absurd (hA.eq_of_mem (h1 hx1) (h2 hx2)) (by decide)

/-- **Lemma 7.1** of arXiv:2609.38628, conclusion: a connected graph with a cycle of length at
least four has neither the rainbow partition property nor the packing property. -/
theorem lemma_7_1_properties (hG : G.Connected) (h : HasLongCycle G) :
    ¬ RainbowPartitionProperty G ∧ ¬ PackingProperty G := by
  obtain ⟨P, hP, hcard, h1, h2⟩ := lemma_7_1 hG h
  refine ⟨fun hR => h1 (hR 2 (by omega) P hP fun i => (hcard i).le), fun hR =>
    h2 (hR 2 (by omega) ?_ P hP hcard)⟩
  have := (P 0).card_parts_le_card
  rwa [hcard 0, card_univ] at this

end RainbowTrees
