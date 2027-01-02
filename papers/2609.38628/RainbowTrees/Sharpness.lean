module

public import RainbowTrees.Paths
public import Mathlib.Data.Int.CardIntervalMod

/-!
# Sharpness on paths

Proposition 5.1 of arXiv:2609.38628: on a path with `k (k - 1) + 1` edges with the colors
`0, 1, …, k - 1, 0, 1, …, k - 1, …, 0` no choice of components of `T - E c` covers all vertices.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {k : ℕ}

/-- The coloring `(0, 1, …, k - 1)^(k - 1) 0` of the edges of a path with `k (k - 1) + 1` edges. -/
def cyclicColoring (hk : 1 ≤ k) (p : Fin (k * (k - 1) + 1)) : Fin k :=
  ⟨p % k, Nat.mod_lt _ hk⟩

theorem card_cyclicColoring (hk : 1 ≤ k) (c : Fin k) :
    #(colorClass (cyclicColoring hk) c) = if (c : ℕ) = 0 then k else k - 1 := by
  have h1 : #(colorClass (cyclicColoring hk) c) =
      #((range (k * (k - 1) + 1)).filter fun p => p ≡ c [MOD k]) := by
    rw [colorClass, card_image_of_injective _ pathEdge_injective, ← card_map Fin.valEmbedding]
    congr 1
    ext p
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_range, Fin.valEmbedding_apply,
      cyclicColoring, Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt c.2]
    exact ⟨fun ⟨q, hq, h⟩ => h ▸ ⟨q.2, hq⟩, fun ⟨h, h'⟩ => ⟨⟨p, h⟩, h', rfl⟩⟩
  rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hk, Nat.mod_eq_of_lt c.2,
    Nat.mul_add_div hk, Nat.mul_add_mod]
  rcases hk.eq_or_lt with rfl | hk
  · have := c.2
    have : (c : ℕ) = 0 := by omega
    rw [this]
    simp
  · rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    split_ifs <;> omega

/-- The colored path has no covering by components. -/
theorem cyclicColoring_not_cover (hk : 1 ≤ k)
    (K : ∀ c : Fin k, ((pathGraph (k * (k - 1) + 1 + 1)).deleteEdges
      (colorClass (cyclicColoring hk) c : Set _)).ConnectedComponent) :
    ∃ v, ∀ c, v ∉ (K c).supp := by
  by_contra! hcov
  -- the edges inside a component
  let A : Fin k → Finset (Fin (k * (k - 1) + 1)) := fun c =>
    univ.filter fun p => p.castSucc ∈ (K c).supp ∧ p.succ ∈ (K c).supp
  have hA : ∀ c, #(A c) ≤ k - 1 := fun c => by
    rcases (A c).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨a, ha, hmin⟩ := (A c).exists_minimal h
    have hmin : ∀ b ∈ A c, a ≤ b := fun b hb => (le_total a b).elim id fun h => hmin hb h
    have hsub : (A c).map Fin.valEmbedding ⊆ Ico (a : ℕ) (a + (k - 1)) := fun q' hq' => by
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hq'
      rw [Fin.valEmbedding_apply, mem_Ico]
      refine ⟨Fin.le_def.1 (hmin q hq), ?_⟩
      by_contra! hlt
      have hc : (c : ℕ) ∈ (Ico (a : ℕ) (a + k)).image (· % k) := by
        rw [Nat.image_Ico_mod]
        exact mem_range.2 c.2
      obtain ⟨p, hp, hpc⟩ := mem_image.1 hc
      rw [mem_Ico] at hp
      have hq2 := q.2
      refine notMem_of_mem_supp (mem_filter.1 ha).2.1 (mem_filter.1 hq).2.2
        (p := ⟨p, by omega⟩) hp.1 ?_ (Fin.ext hpc)
      simp only [Fin.val_succ]
      omega
    have := card_le_card hsub
    rwa [card_map, Nat.card_Ico, Nat.add_sub_cancel_left] at this
  -- every edge is inside one of the components
  have hedge : ∀ p, ∃ c, p ∈ A c := fun p => by
    have key : ∀ c, c ≠ cyclicColoring hk p →
        (p.castSucc ∈ (K c).supp ↔ p.succ ∈ (K c).supp) := fun c hc => by
      have : ((pathGraph (k * (k - 1) + 1 + 1)).deleteEdges
          (colorClass (cyclicColoring hk) c : Set _)).connectedComponentMk p.castSucc =
          connectedComponentMk _ p.succ :=
        ConnectedComponent.sound (Adj.reachable ((deleteEdges_adj ..).2
          ⟨adj_pathEdge p, fun h => hc (pathEdge_mem_colorClass.1 h).symm⟩))
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff, this]
    obtain ⟨c, hc⟩ := hcov p.castSucc
    obtain ⟨c', hc'⟩ := hcov p.succ
    by_cases h : c = cyclicColoring hk p
    · by_cases h' : c' = cyclicColoring hk p
      · subst h'
        subst h
        exact absurd rfl (notMem_of_mem_supp hc hc' (p := p) (by simp) (by simp))
      · exact ⟨c', mem_filter.2 ⟨mem_univ p, (key c' h').2 hc', hc'⟩⟩
    · exact ⟨c, mem_filter.2 ⟨mem_univ p, hc, (key c h).1 hc⟩⟩
  have h1 : (univ : Finset (Fin (k * (k - 1) + 1))) ⊆ univ.biUnion A := fun p _ => by
    obtain ⟨c, hc⟩ := hedge p
    exact mem_biUnion.2 ⟨c, mem_univ c, hc⟩
  have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul univ A (k - 1) fun c _ => hA c)
  rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h2
  omega

/-- **Proposition 5.1** of arXiv:2609.38628, edge form: for every `k ≥ 1` there is a path whose
edges are colored with `0, …, k - 1`, each edge with exactly one color, such that `|E 0| = k`, `|E
c| = k - 1` for the other colors, and no choice of one component of `T - E c` for every color `c`
covers the vertices. -/
theorem proposition_5_1 (hk : 1 ≤ k) :
    ∃ (n : ℕ) (E : Fin k → Finset (Sym2 (Fin (n + 1)))),
      (∀ c, (E c : Set (Sym2 (Fin (n + 1)))) ⊆ (pathGraph (n + 1)).edgeSet) ∧
      (∀ f ∈ (pathGraph (n + 1)).edgeSet, ∃! c, f ∈ E c) ∧
      #(E ⟨0, hk⟩) = k ∧ (∀ c : Fin k, (c : ℕ) ≠ 0 → #(E c) = k - 1) ∧
      ∀ K : ∀ c, ((pathGraph (n + 1)).deleteEdges (E c : Set _)).ConnectedComponent,
        ∃ v, ∀ c, v ∉ (K c).supp := by
  refine ⟨_, colorClass (cyclicColoring hk), colorClass_subset _, fun f hf => ?_, ?_,
    fun c hc => ?_, cyclicColoring_not_cover hk⟩
  · induction f using Sym2.ind with
    | _ u v =>
    obtain ⟨p, hp⟩ := exists_pathEdge hf
    have hp : s(u, v) = pathEdge p := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Sym2.eq_swap]
    rw [hp]
    exact ⟨_, pathEdge_mem_colorClass.2 rfl, fun c hc => (pathEdge_mem_colorClass.1 hc).symm⟩
  · rw [card_cyclicColoring, ite_eq_left rfl]
  · rw [card_cyclicColoring, ite_eq_right hc]

/-- If no choice of components of `T - E c` covers the vertices, then no choice of parts of the
partitions into these components covers the vertices. -/
theorem exists_forall_notMem_of_components {V κ : Type*} [Fintype V] {T : SimpleGraph V}
    {E : κ → Finset (Sym2 V)} {P : κ → Finpartition (univ : Finset V)}
    (hP : ∀ c, IsComponentPartition T (E c) (P c))
    (hK : ∀ K : ∀ c, (T.deleteEdges (E c : Set (Sym2 V))).ConnectedComponent,
      ∃ v, ∀ c, v ∉ (K c).supp) (S : κ → Finset V) (hS : ∀ c, S c ∈ (P c).parts) :
    ∃ v, ∀ c, v ∉ S c := by
  choose u hu using fun c => (P c).nonempty_of_mem_parts (hS c)
  obtain ⟨v, hv⟩ := hK fun c => connectedComponentMk _ (u c)
  refine ⟨v, fun c hc => hv c (ConnectedComponent.sound (((hP c).part_eq_iff v (u c)).1 ?_))⟩
  rw [(P c).part_eq_of_mem (hS c) hc, (P c).part_eq_of_mem (hS c) (hu c)]

/-- **Proposition 5.1** of arXiv:2609.38628, partition form: for every `k ≥ 1` there are connected
partitions `P 0, …, P (k - 1)` of the vertices of a path, the first one with `k + 1` parts and the
other ones with `k` parts, such that no choice of one part from each partition covers the
vertices. -/
theorem proposition_5_1_partitions (hk : 1 ≤ k) :
    ∃ (n : ℕ) (V : Type) (_ : Fintype V) (T : SimpleGraph V) (_ : T ≃g pathGraph (n + 1))
      (P : Fin k → Finpartition (univ : Finset V)), (∀ c, IsConnectedPartition T (P c)) ∧
      #(P ⟨0, hk⟩).parts = k + 1 ∧ (∀ c : Fin k, (c : ℕ) ≠ 0 → #(P c).parts = k) ∧
      ∀ S : Fin k → Finset V, (∀ c, S c ∈ (P c).parts) → ∃ v, ∀ c, v ∉ S c := by
  obtain ⟨n, E, hE, -, h0, h1, hK⟩ := proposition_5_1 hk
  choose P hP hcard using fun c => exists_componentPartition (isTree_pathGraph_add_one n) (hE c)
  refine ⟨n, _, inferInstance, pathGraph (n + 1), .refl, P, fun c => (hP c).connected,
    by rw [hcard, h0], fun c hc => ?_, fun S hS => ?_⟩
  · rw [hcard, h1 c hc]
    omega
  · exact exists_forall_notMem_of_components hP hK S hS

end RainbowTrees
