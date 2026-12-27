module

public import TopComb.MetricEmbeddings.SparsestCut

/-!
# Chapter 15: Sparsest cuts

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.7, pp. 391–392. A cut of a graph with the
vertex set `V` is given by a set `A` of vertices with `A ≠ ∅` and `A ≠ V`.
-/

@[expose] public section

open Finset TopComb.MetricEmbeddings TopComb.Expansion

namespace LecturesOnDiscreteGeometry

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The density of the cut** `(A, V ∖ A)` (p. 391): the number of edges between `A` and `V ∖ A`
divided by `|A| |V ∖ A|`. -/
noncomputable def cutDensity (A : Finset V) : ℝ := #(G.interedges A Aᶜ) / (#A * #Aᶜ : ℝ)

/-- **The ratio `R_1(ρ) = ρ(E) / ρ(F)`** (p. 392) for a pseudometric `ρ` on the vertices of a graph:
the sum of the distances over the edges divided by the sum over all pairs. Both sums are taken over
ordered pairs. -/
noncomputable def edgeDistanceRatio (ρ : V → V → ℝ) : ℝ :=
  (∑ u, ∑ v, if G.Adj u v then ρ u v else 0) / ∑ u, ∑ v, ρ u v

omit [DecidableEq V] in
private theorem edgeDistanceRatio_eq (ρ : V → V → ℝ) :
    edgeDistanceRatio G ρ = pairSum (adjWeight G) ρ / pairSum (fun _ _ => 1) ρ := by
  simp only [edgeDistanceRatio, pairSum, adjWeight, one_mul, ite_mul, zero_mul]

private theorem edgeDistanceRatio_cutDist (A : Finset V) :
    edgeDistanceRatio G (cutDist A) = cutDensity G A := by
  rw [edgeDistanceRatio_eq, cutDensity, pairSum_adj_div_pairSum_one_cutDist]

omit [Fintype V] [DecidableEq V] in
/-- **Cut pseudometrics and line pseudometrics** (p. 392). The cut pseudometric `τ_A` has the value
`1` for the pairs that are separated by `A` and the value `0` for the other pairs. For every
function `φ` on a finite set `V` the line pseudometric `|φ(u) - φ(v)|` is a sum
`∑ a_i τ_(A_i)(u, v)` with coefficients `a_i > 0` and at most `|V| - 1` summands, where all `A_i`
are different from `∅` and `V`. -/
theorem page_392_cut_pseudometrics [Finite V] [Nonempty V] :
    (∀ (A : Finset V) (u v : V), (cutDist A u v = 1 ↔ ¬(u ∈ A ↔ v ∈ A)) ∧
      (cutDist A u v = 0 ↔ (u ∈ A ↔ v ∈ A))) ∧
      ∀ φ : V → ℝ, ∃ (m : ℕ) (a : Fin m → ℝ) (A : Fin m → Finset V), m + 1 ≤ Nat.card V ∧
        (∀ i, 0 < a i) ∧ (∀ i, (A i).Nonempty ∧ ∃ v, v ∉ A i) ∧
          ∀ u v, |φ u - φ v| = ∑ i, a i * cutDist (A i) u v := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun A u v => ?_, fun φ => ?_⟩
  · unfold cutDist
    split_ifs with h <;> simp [h]
  · obtain ⟨m, a, A, hm, ha, hA, h⟩ := exists_abs_sub_eq_sum_cutDist φ
    refine ⟨m, a, A, ?_, ha, fun i => ⟨(hA i).1, ?_⟩, h⟩
    · rw [hm, Nat.card_eq_fintype_card]
      exact card_image_le
    · by_contra! hcon
      exact (hA i).2 (eq_univ_iff_forall.2 hcon)

/-- **A sparse cut from an embedding into `ℓ_1`** (p. 392). Let `ρ` be a pseudometric on the
vertices of a graph that is not `0`, and let `f` be a `D`-embedding of `(V, ρ)` into `ℓ_1^d`. Then
some cut has a density of at most `D R_1(ρ)`. -/
theorem page_392_cut_from_embedding {ρ : V → V → ℝ} (hρ : 0 < ∑ u, ∑ v, ρ u v) {d : ℕ} {D : ℝ}
    {f : V → PiLp 1 fun _ : Fin d => ℝ} (hf : IsDEmbeddingOf D ρ f) :
    ∃ A : Finset V, A.Nonempty ∧ A ≠ univ ∧ cutDensity G A ≤ D * edgeDistanceRatio G ρ := by
  obtain ⟨A, hA, -, h⟩ := exists_cutDist_ratio_le_of_isDEmbeddingOf (d := fun _ _ => 1)
    (adjWeight_nonneg G) (fun _ _ => zero_le_one) (by simpa [pairSum] using hρ) hf
  rw [← edgeDistanceRatio_eq, ← edgeDistanceRatio_eq, edgeDistanceRatio_cutDist] at h
  exact ⟨A, hA.1, hA.2, h⟩

/-- **The sparsest cut** (pp. 391–392). Let `G` be a graph with `n ≥ 2` vertices. For a cut
pseudometric `R_1` is the density of the cut. There is a pseudometric `ρ_0` for which `R_1` is
minimal among all pseudometrics on the vertices that are not `0`, and there is a sparsest cut `A`.
The density of `A` is between `R_1(ρ_0)` and `48 (⌊log₂ n⌋ + 1) R_1(ρ_0)`. -/
theorem page_392_sparsest_cut [Nontrivial V] :
    (∀ A : Finset V, edgeDistanceRatio G (cutDist A) = cutDensity G A) ∧
      ∃ ρ₀ : V → V → ℝ, IsPseudometric ρ₀ ∧ ∑ u, ∑ v, ρ₀ u v = 1 ∧
        (∀ ρ : V → V → ℝ, IsPseudometric ρ → 0 < ∑ u, ∑ v, ρ u v →
          edgeDistanceRatio G ρ₀ ≤ edgeDistanceRatio G ρ) ∧
        ∃ A : Finset V, A.Nonempty ∧ A ≠ univ ∧
          (∀ B : Finset V, B.Nonempty → B ≠ univ → cutDensity G A ≤ cutDensity G B) ∧
          edgeDistanceRatio G ρ₀ ≤ cutDensity G A ∧
          cutDensity G A ≤ 48 * (Nat.log 2 (Fintype.card V) + 1) * edgeDistanceRatio G ρ₀ := by
  have hone : ∀ ρ : V → V → ℝ, pairSum (fun _ _ => 1) ρ = ∑ u, ∑ v, ρ u v := fun ρ => by
    simp [pairSum]
  obtain ⟨ρ₀, h1, h2, h3⟩ := exists_isPseudometric_ratio_le (adjWeight G)
  have hmin : ∀ ρ : V → V → ℝ, IsPseudometric ρ → 0 < ∑ u, ∑ v, ρ u v →
      edgeDistanceRatio G ρ₀ ≤ edgeDistanceRatio G ρ := fun ρ hρ hpos => by
    rw [edgeDistanceRatio_eq, edgeDistanceRatio_eq, h2, div_one]
    exact h3 ρ hρ (by rwa [hone])
  obtain ⟨B, hB, hB0, hBle⟩ := h1.exists_cutDist_ratio_le (adjWeight_nonneg G)
    (d := fun _ _ => 1) (fun _ _ => zero_le_one) (by rw [h2]; exact one_pos)
  rw [← edgeDistanceRatio_eq, ← edgeDistanceRatio_eq, edgeDistanceRatio_cutDist] at hBle
  obtain ⟨A, hA, hAmin⟩ := (univ.filter fun A : Finset V => A.Nonempty ∧ A ≠ univ).exists_min_image
    (cutDensity G) ⟨B, mem_filter.2 ⟨mem_univ _, hB⟩⟩
  obtain ⟨hA1, hA2⟩ := (mem_filter.1 hA).2
  refine ⟨edgeDistanceRatio_cutDist G, ρ₀, h1, (hone ρ₀).symm.trans h2, hmin, A, hA1, hA2,
    fun C h h' => hAmin C (mem_filter.2 ⟨mem_univ _, h, h'⟩), ?_,
    (hAmin B (mem_filter.2 ⟨mem_univ _, hB⟩)).trans hBle⟩
  rw [← edgeDistanceRatio_cutDist]
  refine hmin _ (isPseudometric_cutDist A) ?_
  obtain ⟨u, hu⟩ := hA1
  obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
    by_contra! hcon
    exact hA2 (eq_univ_iff_forall.2 hcon)
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => cutDist_nonneg _ _ _) ⟨u, mem_univ u, ?_⟩
  refine sum_pos' (fun _ _ => cutDist_nonneg _ _ _) ⟨v, mem_univ v, ?_⟩
  rw [cutDist_of_mem_of_notMem hu hv]
  exact one_pos

/-- **The edge expansion** (p. 391). Let `(A, V ∖ A)` be a cut whose density is at most `C` times
the density of every other cut. Then `e(A, V ∖ A) / min(|A|, |V ∖ A|)` is at most `2 C` times the
edge expansion of the graph, the least value of this quotient. -/
theorem page_391_edge_expansion {A : Finset V} (hA : A.Nonempty) (hA' : A ≠ univ) {C : ℝ}
    (hC : 0 < C)
    (h : ∀ B : Finset V, B.Nonempty → B ≠ univ → cutDensity G A ≤ C * cutDensity G B) :
    #(G.interedges A Aᶜ) / min (#A : ℝ) #Aᶜ ≤ 2 * C * edgeExpansion G :=
  div_min_le_mul_edgeExpansion G ⟨hA, hA'⟩ hC fun B hB => h B hB.1 hB.2

end LecturesOnDiscreteGeometry
