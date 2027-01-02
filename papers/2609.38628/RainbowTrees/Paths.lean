module

public import RainbowTrees.Rainbow
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Paths with colored edges

The path with the vertices `0, …, n`, whose edge `p` joins `p` and `p + 1`, with a coloring `σ` of
its edges (Section 5 of arXiv:2609.38628).

* `notMem_of_mem_supp`: between two vertices of a component of `T - E c` there is no edge of the
  color `c`.
* `connected_of_convex`: nonempty convex sets of vertices are connected.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {C : Type*} {n : ℕ}

/-- The edge of the path on `0, …, n` between `p` and `p + 1`. -/
def pathEdge (p : Fin n) : Sym2 (Fin (n + 1)) := s(p.castSucc, p.succ)

/-- The edges of the path with the color `c`. -/
def colorClass (σ : Fin n → C) (c : C) : Finset (Sym2 (Fin (n + 1))) :=
  (univ.filter fun p => σ p = c).image pathEdge

theorem pathEdge_injective : Function.Injective (pathEdge (n := n)) := fun p q h => by
  rcases Sym2.eq_iff.1 h with h | ⟨h1, h2⟩
  · exact Fin.castSucc_injective _ h.1
  · have h1 := congrArg Fin.val h1
    have h2 := congrArg Fin.val h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega

theorem pathEdge_mem_colorClass {σ : Fin n → C} {c : C} {p : Fin n} :
    pathEdge p ∈ colorClass σ c ↔ σ p = c := by
  rw [colorClass, pathEdge_injective.mem_finset_image, mem_filter]
  simp

theorem adj_pathEdge (p : Fin n) : (pathGraph (n + 1)).Adj p.castSucc p.succ :=
  pathGraph_adj.2 (.inl rfl)

theorem colorClass_subset (σ : Fin n → C) (c : C) :
    (colorClass σ c : Set (Sym2 (Fin (n + 1)))) ⊆ (pathGraph (n + 1)).edgeSet := fun f hf => by
  obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_coe.1 hf)
  exact adj_pathEdge p

/-- Every edge of the path is one of the edges between `p` and `p + 1`. -/
theorem exists_pathEdge {u v : Fin (n + 1)} (h : (pathGraph (n + 1)).Adj u v) :
    ∃ p : Fin n, (u = p.castSucc ∧ v = p.succ) ∨ (v = p.castSucc ∧ u = p.succ) := by
  have hu := u.2
  have hv := v.2
  rcases pathGraph_adj.1 h with h | h
  · exact ⟨⟨u, by omega⟩, .inl ⟨Fin.ext rfl, Fin.ext h.symm⟩⟩
  · exact ⟨⟨v, by omega⟩, .inr ⟨Fin.ext rfl, Fin.ext h.symm⟩⟩

/-- **The edges between two vertices of a component of `T - E c`** do not have the color `c`. -/
theorem notMem_of_mem_supp {σ : Fin n → C} {c : C}
    {K : ((pathGraph (n + 1)).deleteEdges
      (colorClass σ c : Set (Sym2 (Fin (n + 1))))).ConnectedComponent}
    {a b : Fin (n + 1)} (ha : a ∈ K.supp) (hb : b ∈ K.supp) {p : Fin n} (hap : (a : ℕ) ≤ p)
    (hpb : (p : ℕ) < b) : σ p ≠ c := by
  intro hp
  have h : ((pathGraph (n + 1)).deleteEdges
      (colorClass σ c : Set (Sym2 (Fin (n + 1))))).Reachable a b :=
    ConnectedComponent.exact (ha.trans hb.symm)
  have hinv : (b : ℕ) ≤ p := by
    clear hpb hb
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hap
    | @tail x y _ hxy ih =>
      obtain ⟨h1, h2⟩ := (deleteEdges_adj ..).1 hxy
      obtain ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_pathEdge h1
      · have hqp : q ≠ p := fun h => h2 (pathEdge_mem_colorClass.2 (h ▸ hp))
        have := Fin.val_ne_of_ne hqp
        simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
        omega
      · simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
        omega
  omega

/-- **Convex sets of vertices of a path are connected.** -/
theorem connected_of_convex {S : Finset (Fin (n + 1))} (hS : S.Nonempty)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ m, a ≤ m → m ≤ b → m ∈ S) :
    IsConnectedSet (pathGraph (n + 1)) S := by
  obtain ⟨a, ha, hmin⟩ := S.exists_minimal hS
  have hmin : ∀ b ∈ S, a ≤ b := fun b hb => (le_total a b).elim id fun h => hmin hb h
  rw [IsConnectedSet, connected_iff_exists_forall_reachable]
  refine ⟨⟨a, ha⟩, fun ⟨b, hb⟩ => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (b : ℕ) = a + d := ⟨b - a, by have := Fin.le_def.1 (hmin b hb); omega⟩
  induction d generalizing b with
  | zero =>
    obtain rfl : b = a := Fin.ext hd
    exact .rfl
  | succ d ih =>
    have hm : ((⟨a + d, by have := b.2; omega⟩ : Fin (n + 1)) : Fin (n + 1)) ∈ S :=
      h a ha b hb _ (Fin.le_def.2 (Nat.le_add_right _ _)) (Fin.le_def.2 (by simp only; omega))
    refine (ih _ hm rfl).trans (Adj.reachable ?_)
    rw [comap_adj]
    exact pathGraph_adj.2 (.inl (by simp only [Function.Embedding.subtype_apply]; omega))

end RainbowTrees
