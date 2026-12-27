module

public import TopComb.Combinatorics.ProjectivePlaneIncidences
public import TopComb.Incidences.MaximumIncidences

/-!
# Chapter 4: Forbidden subgraphs and the Kővári–Sós–Turán theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 4.5, pp. 65–66.

`completeBipartiteGraph (Fin r) (Fin s)` is the graph `K_{r,s}`, and `H.Free G` says that the graph
`G` contains no subgraph isomorphic to `H`, induced or not. `extremalNumber n H` is the largest
number of edges of a graph with `n` vertices that does not contain `H`.
-/

public section

open Finset Module Configuration SimpleGraph TopComb TopComb.Incidences

namespace LecturesOnDiscreteGeometry

/-- **Forbidden subgraphs that are not bipartite** (p. 65). If `H` is not bipartite, then `K_{n,n}`
does not contain `H`; it has `2 n` vertices and `n²` edges. -/
theorem page_65_not_bipartite {U : Type*} {H : SimpleGraph U} (hH : ¬ H.IsBipartite) (n : ℕ) :
    H.Free (completeBipartiteGraph (Fin n) (Fin n)) ∧ Fintype.card (Fin n ⊕ Fin n) = 2 * n ∧
      (completeBipartiteGraph (Fin n) (Fin n)).edgeSet.ncard = n ^ 2 := by
  classical
  refine ⟨completeBipartiteGraph_free_of_not_isBipartite hH _ _, by simp [two_mul], ?_⟩
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_eq_card_filter le_rfl]
  simp [sq]

/-- **Theorem 4.5.2** (p. 65), the Kővári–Sós–Turán theorem. A graph with `n` vertices that contains
no `K_{r,s}` as a subgraph has at most `(r + s) n^(2 - 1/r)` edges. The condition `r ≤ s` is not
needed. -/
theorem theorem_4_5_2 {V : Type*} [Fintype V] (G : SimpleGraph V) {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) (h : (completeBipartiteGraph (Fin r) (Fin s)).Free G) :
    (G.edgeSet.ncard : ℝ) ≤ (r + s) * (Fintype.card V : ℝ) ^ (2 - 1 / r : ℝ) := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  exact le_trans (by exact_mod_cast card_edgeFinset_le_extremalNumber h)
    (extremalNumber_le_mul_rpow (Fintype.card V) hr hs)

/-- **Theorem 4.5.2 for bipartite graphs** (p. 65). Let `G` be a bipartite graph with colour classes
`A` and `B` of `m` and `n` vertices that contains no `K_{r,s}` with the `r` vertices in `A` and the
`s` vertices in `B`. Then `G` has at most
`(r + s) min(m n^(1 - 1/r) + n, m^(1 - 1/s) n + m)` edges. -/
theorem theorem_4_5_2_bipartite {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Finset V}
    (hG : G.IsBipartiteWith A B) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (h : ¬ ∃ S ⊆ A, ∃ T ⊆ B, #S = r ∧ #T = s ∧ ∀ a ∈ S, ∀ b ∈ T, G.Adj a b) :
    (G.edgeSet.ncard : ℝ) ≤ (r + s) *
      min (#A * (#B : ℝ) ^ (1 - 1 / r : ℝ) + #B) ((#A : ℝ) ^ (1 - 1 / s : ℝ) * #B + #A) := by
  classical
  have := Fintype.ofFinite V
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_eq_card_filter_of_isBipartiteWith hG]
  exact RectangleFree.card_le_min (fun S hS T hT h1 h2 h3 => h ⟨S, hS, T, hT, h1, h2, h3⟩) hr hs

/-- **The graph of incidences** (p. 65). There are no two points and two lines in the plane such
that both points lie on both lines: the graph of the incidences of points and lines contains no
`K_{2,2}`. -/
theorem page_65_incidence_graph {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hT : ∀ ℓ ∈ T, finrank ℝ ℓ.direction = 1) (hS2 : #S = 2) (hT2 : #T = 2) :
    ¬ ∀ p ∈ S, ∀ ℓ ∈ T, p ∈ ℓ :=
  rectangleFree_mem_line S hT S subset_rfl T subset_rfl hS2 hT2

open scoped Classical in
/-- **Finite projective planes** (p. 66). A projective plane of order `q` has `n = q² + q + 1`
points and as many lines, no two points lie on two common lines, and it has `(q + 1) n` incidences;
this number is between `n^(3/2)` and `n^(3/2) + n`. -/
theorem page_66_projective_planes (𝓟 𝓛 : Type*) [Membership 𝓟 𝓛] [ProjectivePlane 𝓟 𝓛] [Fintype 𝓟]
    [Fintype 𝓛] {q n : ℕ} (hq : ProjectivePlane.order 𝓟 𝓛 = q) (hn : Fintype.card 𝓟 = n) :
    n = q ^ 2 + q + 1 ∧ Fintype.card 𝓛 = n ∧
      (∀ p p' : 𝓟, ∀ l l' : 𝓛, p ∈ l → p' ∈ l → p ∈ l' → p' ∈ l' → p = p' ∨ l = l') ∧
      #{x : 𝓟 × 𝓛 | x.1 ∈ x.2} = (q + 1) * n ∧
      (n : ℝ) ^ (3 / 2 : ℝ) ≤ #{x : 𝓟 × 𝓛 | x.1 ∈ x.2} ∧
      (#{x : 𝓟 × 𝓛 | x.1 ∈ x.2} : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) + n := by
  subst hq hn
  exact ⟨ProjectivePlane.card_points 𝓟 𝓛, (ProjectivePlane.card_points_eq_card_lines 𝓟 𝓛).symm,
    fun _ _ _ _ => Nondegenerate.eq_or_eq, card_incidences_projectivePlane 𝓟 𝓛,
    rpow_le_card_incidences_projectivePlane 𝓟 𝓛⟩

/-- **Finite projective planes exist** (p. 66) for every order that is a prime power. -/
theorem page_66_prime_powers {q : ℕ} (hq : IsPrimePow q) :
    ∃ (𝓟 𝓛 : Type) (_ : Membership 𝓟 𝓛) (_ : ProjectivePlane 𝓟 𝓛) (_ : Finite 𝓟) (_ : Finite 𝓛),
      ProjectivePlane.order 𝓟 𝓛 = q := by
  obtain ⟨𝓟, 𝓛, i, j, _, _, h, -⟩ := exists_projectivePlane_order_eq hq
  exact ⟨𝓟, 𝓛, i, j, inferInstance, inferInstance, h⟩

/-- **Theorem 4.5.2 is of the right order for `K_{2,2}`** (p. 66): for `n ≥ 2` there is a graph with
`n` vertices and at least `n^(3/2) / 750` edges that does not contain `K_{2,2}`. -/
theorem page_66_tightness {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), (completeBipartiteGraph (Fin 2) (Fin 2)).Free G ∧
      1 / 750 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ G.edgeSet.ncard := by
  classical
  have hne : completeBipartiteGraph (Fin 2) (Fin 2) ≠ ⊥ := fun h => by
    have : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 0) (.inr 0) := by simp
    rw [h] at this
    exact this
  obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin n) hne
  refine ⟨G, hG.prop, ?_⟩
  have h := rpow_le_mul_extremalNumber_two_two hn
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_of_isExtremal_free hG,
    Fintype.card_fin]
  linarith

end LecturesOnDiscreteGeometry
