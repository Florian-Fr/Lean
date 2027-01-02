module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# The intersection dimension and the covering number of a graph

Let `𝒜` be a set of graphs on `V`. The *intersection dimension* of a graph `G` with respect to `𝒜`
is the least number of graphs in `𝒜` with intersection `G`, and the *covering number* is the least
number of graphs in `𝒜` with union `G` (J. Kratochvíl, Z. Tuza). The empty intersection is the
complete graph and the empty union is the graph without edges, so these graphs have the value `0`.

Both numbers are defined as infima in `ℕ`. If `𝒜` contains the complete graph without one edge, for
every edge, then every graph on a finite vertex set is an intersection of graphs in `𝒜`
(`exists_eq_iInf`), and the infimum is a minimum (`exists_eq_iInf_intersectionDim`).

* `coveringNumber_eq_intersectionDim_compl`: the covering number of `G` is the intersection
  dimension of the complement of `G` for the complements of the graphs in `𝒜`.
* `intersectionDim_anti`: a larger set of graphs has a smaller intersection dimension.
* `intersectionDim_comap_le`: induced subgraphs do not have a larger intersection dimension.
-/

@[expose] public section

open SimpleGraph

namespace TopComb.Boxicity

universe u v

variable {V : Type u} {W : Type v}

/-- The intersection dimension of `G`: the least number of graphs in `𝒜` with intersection `G`. -/
noncomputable def intersectionDim (𝒜 : Set (SimpleGraph V)) (G : SimpleGraph V) : ℕ :=
  sInf {ℓ | ∃ H : Fin ℓ → SimpleGraph V, (∀ i, H i ∈ 𝒜) ∧ G = ⨅ i, H i}

/-- The covering number of `G`: the least number of graphs in `𝒜` with union `G`. -/
noncomputable def coveringNumber (𝒜 : Set (SimpleGraph V)) (G : SimpleGraph V) : ℕ :=
  sInf {ℓ | ∃ H : Fin ℓ → SimpleGraph V, (∀ i, H i ∈ 𝒜) ∧ G = ⨆ i, H i}

variable {𝒜 : Set (SimpleGraph V)} {G : SimpleGraph V}

/-- The covering number of `G` is the intersection dimension of the complement of `G` for the
complements of the graphs in `𝒜`. -/
theorem coveringNumber_eq_intersectionDim_compl (𝒜 : Set (SimpleGraph V)) (G : SimpleGraph V) :
    coveringNumber 𝒜 G = intersectionDim {H | Hᶜ ∈ 𝒜} Gᶜ := by
  unfold coveringNumber intersectionDim
  congr 1
  ext ℓ
  constructor
  · rintro ⟨H, hH, rfl⟩
    exact ⟨fun i => (H i)ᶜ, fun i => by simpa using hH i, compl_iSup⟩
  · rintro ⟨H, hH, h⟩
    exact ⟨fun i => (H i)ᶜ, hH, by rw [← compl_iInf, ← h, compl_compl]⟩

/-- If all complete graphs without one edge are in `𝒜`, then every graph on a finite vertex set is
an intersection of finitely many graphs in `𝒜`. -/
theorem exists_eq_iInf [Finite V] (h𝒜 : ∀ u v : V, ⊤ \ edge u v ∈ 𝒜) (G : SimpleGraph V) :
    ∃ (ℓ : ℕ) (H : Fin ℓ → SimpleGraph V), (∀ i, H i ∈ 𝒜) ∧ G = ⨅ i, H i := by
  let T : Type u := {p : V × V // ¬ G.Adj p.1 p.2}
  obtain ⟨ℓ, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  refine ⟨ℓ, fun i => ⊤ \ edge (e.symm i).1.1 (e.symm i).1.2, fun i => h𝒜 _ _, ?_⟩
  ext a b
  rw [iInf_adj]
  constructor
  · refine fun h => ⟨fun i => ⟨h.ne, fun hi => ?_⟩, h.ne⟩
    rcases ((edge_adj ..).1 hi).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (e.symm i).2 h
    · exact (e.symm i).2 h.symm
  · rintro ⟨h, hab⟩
    by_contra hG
    refine (h (e ⟨(a, b), hG⟩)).2 ((edge_adj ..).2 ⟨Or.inl ?_, hab⟩)
    simp

/-- The intersection dimension is attained. -/
theorem exists_eq_iInf_intersectionDim
    (h : ∃ (ℓ : ℕ) (H : Fin ℓ → SimpleGraph V), (∀ i, H i ∈ 𝒜) ∧ G = ⨅ i, H i) :
    ∃ H : Fin (intersectionDim 𝒜 G) → SimpleGraph V, (∀ i, H i ∈ 𝒜) ∧ G = ⨅ i, H i :=
  Nat.sInf_mem (s := {ℓ | ∃ H : Fin ℓ → SimpleGraph V, (∀ i, H i ∈ 𝒜) ∧ G = ⨅ i, H i}) h

theorem intersectionDim_le {ℓ : ℕ} (H : Fin ℓ → SimpleGraph V) (hH : ∀ i, H i ∈ 𝒜)
    (hG : G = ⨅ i, H i) : intersectionDim 𝒜 G ≤ ℓ :=
  Nat.sInf_le ⟨H, hH, hG⟩

theorem coveringNumber_le {ℓ : ℕ} (H : Fin ℓ → SimpleGraph V) (hH : ∀ i, H i ∈ 𝒜)
    (hG : G = ⨆ i, H i) : coveringNumber 𝒜 G ≤ ℓ :=
  Nat.sInf_le ⟨H, hH, hG⟩

/-- Complete graphs have intersection dimension `0`. -/
theorem intersectionDim_top (𝒜 : Set (SimpleGraph V)) : intersectionDim 𝒜 ⊤ = 0 :=
  Nat.le_zero.1 (intersectionDim_le (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (by simp))

/-- If `𝒜 ⊆ ℬ` and all complete graphs without one edge are in `𝒜`, then the intersection dimension
for `ℬ` is at most the intersection dimension for `𝒜`. -/
theorem intersectionDim_anti [Finite V] {ℬ : Set (SimpleGraph V)} (h : 𝒜 ⊆ ℬ)
    (h𝒜 : ∀ u v : V, ⊤ \ edge u v ∈ 𝒜) (G : SimpleGraph V) :
    intersectionDim ℬ G ≤ intersectionDim 𝒜 G := by
  obtain ⟨H, hH, hG⟩ := exists_eq_iInf_intersectionDim (exists_eq_iInf h𝒜 G)
  exact intersectionDim_le H (fun i => h (hH i)) hG

/-- **Induced subgraphs.** If all complete graphs without one edge are in `𝒜` and the graphs that
the graphs in `𝒜` induce on `W` are in `ℬ`, then the graph that `G` induces on `W` has at most the
intersection dimension of `G`. -/
theorem intersectionDim_comap_le [Finite V] {ℬ : Set (SimpleGraph W)}
    (h𝒜 : ∀ u v : V, ⊤ \ edge u v ∈ 𝒜) (f : W ↪ V) (hf : ∀ H ∈ 𝒜, H.comap f ∈ ℬ)
    (G : SimpleGraph V) : intersectionDim ℬ (G.comap f) ≤ intersectionDim 𝒜 G := by
  obtain ⟨H, hH, hG⟩ := exists_eq_iInf_intersectionDim (exists_eq_iInf h𝒜 G)
  refine intersectionDim_le (fun i => (H i).comap f) (fun i => hf _ (hH i)) ?_
  ext a b
  have h : G.Adj (f a) (f b) ↔ (⨅ i, H i).Adj (f a) (f b) := by rw [← hG]
  rw [comap_adj, h, iInf_adj, iInf_adj, f.injective.ne_iff]
  rfl

end TopComb.Boxicity
