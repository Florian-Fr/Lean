module

public import TopComb.Combinatorics.WeakHypergraphRegularity

/-!
# Chapter 9: The weak regularity lemma for hypergraphs

J. Matoušek, *Lectures on Discrete Geometry*, Section 9.4, pp. 223–227.

A `k`-partite hypergraph with classes `V 1, …, V k`, whose edges contain exactly one vertex of each
class, is given by the finite set `H` of its edges, which are tuples `h` with `h i ∈ V i`. The
density `TopComb.PartiteHypergraph.density H Y` of `H` on subsets `Y i ⊆ V i` is `0` if one of the
sets `Y i` is empty.
-/

public section

open Finset TopComb PartiteHypergraph

namespace LecturesOnDiscreteGeometry

variable {k : ℕ} {V : Fin k → Type*}

/-- **The density** (p. 223). The density of the hypergraph `H` on the sets `Y i` is the number of
edges with all vertices in these sets, divided by the product of the numbers `|Y i|`. -/
theorem page_223_density (H : Finset (∀ i, V i)) (Y : ∀ i, Finset (V i)) :
    density H Y = {h | h ∈ H ∧ ∀ i, h i ∈ Y i}.ncard / ∏ i, (#(Y i) : ℝ) := by
  rw [density, ← Set.ncard_coe_finset]
  congr 3
  ext h
  simp

/-- **Theorem 9.4.1** (p. 223), the weak regularity lemma for hypergraphs. Let `H` be a `k`-partite
hypergraph with `n` vertices in each class and with density at least `β > 0`, and let
`0 < ε ≤ 1/2`. Then there are subsets `Y i` of the classes, all of the same size
`s ≥ β^(1/ε^k) n`, such that the density of `H` on the sets `Y i` is at least `β`, and for all
`Z i ⊆ Y i` with `|Z i| ≥ ε s` there is an edge with all vertices in the sets `Z i`. This holds for
every `n`. -/
theorem theorem_9_4_1 [∀ i, Fintype (V i)] {n : ℕ} (hV : ∀ i, Fintype.card (V i) = n)
    (H : Finset (∀ i, V i)) {β ε : ℝ} (hβ : 0 < β) (hH : β ≤ density H fun _ => univ) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) :
    ∃ (Y : ∀ i, Finset (V i)) (s : ℕ), (∀ i, #(Y i) = s) ∧ β ^ (1 / ε ^ k) * n ≤ s ∧
      β ≤ density H Y ∧
        ∀ Z : ∀ i, Finset (V i), (∀ i, Z i ⊆ Y i) → (∀ i, ε * s ≤ #(Z i)) →
          ∃ h ∈ H, ∀ i, h i ∈ Z i := by
  obtain ⟨Y, s, -, h1, h2, h3, h4⟩ := exists_regular_subsets H hV hβ hH hε hε2
  refine ⟨Y, s, h1, h2, h3, fun Z hZ hZs => ?_⟩
  obtain ⟨h, hh⟩ := h4 Z hZ hZs
  exact ⟨h, mem_edgesOn.1 hh⟩

/-- **Random subsets of all classes** (p. 225). Let `1 ≤ r i ≤ |Y i|`. The mean of the densities on
the sets `R i`, over all choices of subsets `R i ⊆ Y i` with `r i` elements, is the density on the
sets `Y i`. -/
theorem page_225_averaging (H : Finset (∀ i, V i)) (Y : ∀ i, Finset (V i)) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (hrY : ∀ i, r i ≤ #(Y i)) :
    (∑ R ∈ Fintype.piFinset fun i => powersetCard (r i) (Y i), density H R) /
      ∏ i, ((#(Y i)).choose (r i) : ℝ) = density H Y := by
  rw [← sum_density_div_card hr hrY, Fintype.card_piFinset]
  simp

/-- **Exercise 9.4.1** (p. 227). Let `1 ≤ r ≤ |Y i|`. The mean of the densities after the
replacement of the set `Y i` by a subset of `r` elements, over all these subsets, is the density on
the sets `Y 1, …, Y k`. -/
theorem exercise_9_4_1 (H : Finset (∀ i, V i)) (Y : ∀ i, Finset (V i)) (i : Fin k) {r : ℕ}
    (hr : 1 ≤ r) (hrY : r ≤ #(Y i)) :
    (∑ R ∈ powersetCard r (Y i), density H (Function.update Y i R)) / (#(Y i)).choose r =
      density H Y :=
  sum_density_update_div_choose i hr hrY

end LecturesOnDiscreteGeometry
