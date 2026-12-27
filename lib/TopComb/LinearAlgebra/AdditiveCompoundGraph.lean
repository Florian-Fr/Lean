module

public import TopComb.LinearAlgebra.AdditiveCompoundEigenvalues
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Sums of the largest eigenvalues of graphs

Let `G` be a finite graph and `k ≤ |V|`.

* `sum_largest_eigenvalues_lapMatrix_le`: the sum of the `k` largest eigenvalues of the Laplacian
  matrix of `G` is at most twice the largest number of edges that meet a set of `k` vertices.
* `sum_largest_eigenvalues_adjMatrix_le`: the sum of the `k` largest eigenvalues of the adjacency
  matrix of `G` is at most the largest number of edges with exactly one vertex in a set of `k`
  vertices.

Both follow from Merris' inequality `sum_eigenvalues₀_le`. This is Proposition 5.2 of A. Lew,
*Laplacian eigenvalues of independence complexes via additive compound matrices*
(arXiv:2307.14496).
-/

public section

open Finset

namespace TopComb.AdditiveCompound

variable {V : Type*} [LinearOrder V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of adjacent pairs `(u, v)` with `u ∈ σ` and `v ∉ σ` is at most the number of edges
with exactly one vertex in `σ`. -/
theorem sum_card_adj_compl_le (σ : Finset V) :
    ∑ u ∈ σ, #{v ∈ σᶜ | G.Adj u v} ≤ #{e ∈ G.edgeFinset | #{v ∈ σ | v ∈ e} = 1} := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) (fun p hp => ?_) ?_
  · simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_compl] at hp
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨hp.2.2, Finset.card_eq_one.2 ⟨p.1, Finset.ext fun x => ?_⟩⟩
    rw [Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd hx hp.2.1
    · rintro rfl
      exact ⟨hp.1, Or.inl rfl⟩
  · rintro ⟨u, v⟩ hp ⟨u', v'⟩ hp' h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_compl] at hp hp'
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · dsimp only at h1 h2
      rw [h1, h2]
    · dsimp only at h1
      exact absurd (h1 ▸ hp.1) hp'.2.1

/-- The sum of the degrees of the vertices of `σ` counts every edge as often as it has vertices in
`σ`. -/
theorem sum_degree_eq_sum_edgeFinset (σ : Finset V) :
    ∑ v ∈ σ, G.degree v = ∑ e ∈ G.edgeFinset, #{v ∈ σ | v ∈ e} := by
  simp_rw [Finset.card_filter, ← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter,
    Finset.card_filter]
  exact Finset.sum_comm

theorem sum_degree_add_le (σ : Finset V) :
    ∑ v ∈ σ, G.degree v + #{e ∈ G.edgeFinset | #{v ∈ σ | v ∈ e} = 1} ≤
      2 * #{e ∈ G.edgeFinset | ∃ v ∈ σ, v ∈ e} := by
  rw [sum_degree_eq_sum_edgeFinset, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 : #{v ∈ σ | v ∈ e} ≤ 2 := by
    induction e with
    | h x y =>
      refine (Finset.card_le_card (t := {x, y}) fun v hv => ?_).trans Finset.card_le_two
      simpa using (Finset.mem_filter.1 hv).2
  by_cases h : ∃ v ∈ σ, v ∈ e
  · rw [ite_eq_left h]
    split_ifs <;> omega
  · have h2 : #{v ∈ σ | v ∈ e} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v hv hve => h ⟨v, hv, hve⟩
    simp [h2]

/-- **The sum of the `k` largest eigenvalues of the Laplacian matrix** of a graph is at most twice
the largest number of edges that meet a set of `k` vertices. Proposition 5.2 of
arXiv:2307.14496. -/
theorem sum_largest_eigenvalues_lapMatrix_le {k : ℕ} (hk : k ≤ Fintype.card V) :
    nthLargest (eigenvalueSums k (G.lapMatrix ℝ)) 0 ≤
      2 * ((univ.powersetCard k).sup fun σ : Finset V =>
        #{e ∈ G.edgeFinset | ∃ v ∈ σ, v ∈ e} : ℕ) := by
  have hL : (G.lapMatrix ℝ).IsHermitian := G.isSymm_lapMatrix (R := ℝ)
  refine nthLargest_eigenvalueSums_le_of_forall hL hk fun σ hσ => ?_
  have h1 : ∑ i ∈ σ, G.lapMatrix ℝ i i = (∑ v ∈ σ, G.degree v : ℕ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  have h2 : ∑ i ∈ σ, ∑ j ∈ σᶜ, |G.lapMatrix ℝ i j| = (∑ u ∈ σ, #{v ∈ σᶜ | G.Adj u v} : ℕ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have huv : u ≠ v := fun h => Finset.mem_compl.1 hv (h ▸ hu)
    rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _
      huv, zero_sub, abs_neg, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [h1, h2]
  have h3 := (Nat.add_le_add_left (sum_card_adj_compl_le G σ) _).trans (sum_degree_add_le G σ)
  have h4 := Finset.le_sup (f := fun σ : Finset V => #{e ∈ G.edgeFinset | ∃ v ∈ σ, v ∈ e})
    (Finset.mem_powersetCard.2 ⟨Finset.subset_univ σ, hσ⟩)
  exact_mod_cast h3.trans (Nat.mul_le_mul_left 2 h4)

/-- **The sum of the `k` largest eigenvalues of the adjacency matrix** of a graph is at most the
largest number of edges with exactly one vertex in a set of `k` vertices. Proposition 5.2 of
arXiv:2307.14496. -/
theorem sum_largest_eigenvalues_adjMatrix_le {k : ℕ} (hk : k ≤ Fintype.card V) :
    nthLargest (eigenvalueSums k (G.adjMatrix ℝ)) 0 ≤
      ((univ.powersetCard k).sup fun σ : Finset V =>
        #{e ∈ G.edgeFinset | #{v ∈ σ | v ∈ e} = 1} : ℕ) := by
  have hA : (G.adjMatrix ℝ).IsHermitian := G.isSymm_adjMatrix (α := ℝ)
  refine nthLargest_eigenvalueSums_le_of_forall hA hk fun σ hσ => ?_
  have h1 : ∑ i ∈ σ, G.adjMatrix ℝ i i = 0 := Finset.sum_eq_zero fun v _ => by simp
  have h2 : ∑ i ∈ σ, ∑ j ∈ σᶜ, |G.adjMatrix ℝ i j| = (∑ u ∈ σ, #{v ∈ σᶜ | G.Adj u v} : ℕ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [h1, h2, zero_add]
  have h4 := Finset.le_sup (f := fun σ : Finset V => #{e ∈ G.edgeFinset | #{v ∈ σ | v ∈ e} = 1})
    (Finset.mem_powersetCard.2 ⟨Finset.subset_univ σ, hσ⟩)
  exact_mod_cast (sum_card_adj_compl_le G σ).trans h4

end TopComb.AdditiveCompound
