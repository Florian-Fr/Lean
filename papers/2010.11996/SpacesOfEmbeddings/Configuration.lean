import TopComb.Embedding.Configuration
import TopComb.Embedding.Lower

/-!
# Configuration spaces and upper bounds

Lemma 5.2 and Corollary 5.3 of arXiv:2010.11996, and the sentence between them: a topological
manifold `M` of dimension `p+1` has a `ℤ/2`-map `S^p → F₂(M)`, so `p ≤ coind F₂(M) ≤ ht F₂(M)`.
The two-point configuration space `F₂(M)` is `TopComb.Embedding.Config2 M` with the swap action;
its Stiefel–Whitney height at least `p` is `TopComb.Z2.HeightGE (Config2 M) p`.
-/

noncomputable section

open Topology TopComb TopComb.Examples TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Lemma 5.2 of arXiv:2010.11996, first statement: an equivariant family of embeddings
`S^{d-p} → Emb_d(M, ℝ^d)` gives a `(ℤ/2)²`-equivariant map `F₂(M) × S^{d-p} → ℝ^d` that avoids
zero, `(x, y, z) ↦ f_z(x) - f_z(y)`. -/
theorem lemma_5_2_map {M : Type} [TopologicalSpace M] [LocallyCompactSpace M] {p d : ℕ}
    (_hht : Z2.HeightGE (Config2 M) p) (hco : CoindexGE (embFlip M d d) (d - p)) :
    ∃ Φ : C(Config2 M × Sphere (d - p), E d),
      (∀ z y, Φ ((-1 : ℤˣ) • z, y) = -Φ (z, y)) ∧ (∀ z y, Φ (z, -y) = -Φ (z, y)) ∧
      ∀ w, Φ w ≠ 0 := by
  obtain ⟨F, ho, he⟩ := coindexGE_emb_iff.mp hco
  refine ⟨⟨fun w => F (w.2, Config2.fst w.1) - F (w.2, Config2.snd w.1), ?_⟩,
    fun z y => ?_, fun z y => ?_, fun w hw => ?_⟩
  · exact (F.continuous.comp (continuous_snd.prodMk
      (Config2.continuous_fst.comp continuous_fst))).sub
      (F.continuous.comp (continuous_snd.prodMk (Config2.continuous_snd.comp continuous_fst)))
  · simp only [ContinuousMap.coe_mk, Config2.neg_one_smul, Config2.fst_swap, Config2.snd_swap]
    abel
  · simp only [ContinuousMap.coe_mk, ho, flipFirst_all]
    abel
  · exact Config2.fst_ne_snd w.1 ((he w.2).injective (sub_eq_zero.mp hw))

/-- Lemma 5.2 of arXiv:2010.11996, second statement: if `ht F₂(M) ≥ p` and
`coind Emb_d(M, ℝ^d) ≥ d - p`, then `p` and `d - p` share a one in their binary expansions. -/
theorem lemma_5_2 {M : Type} [TopologicalSpace M] [LocallyCompactSpace M] {p d : ℕ}
    (hpd : p ≤ d) (hht : Z2.HeightGE (Config2 M) p) (hco : CoindexGE (embFlip M d d) (d - p)) :
    ¬ DisjointBits p (d - p) := by
  intro hbits
  have hu := not_coindexGE_emb_of_heightGE hht hbits
  rw [show p + (d - p) = d by omega] at hu
  exact hu hco

/-- Corollary 5.3 of arXiv:2010.11996: if `p` and `d - p` share no one in their binary
expansions, `ht F₂(M) ≥ p` and `M` embeds into `ℝ^{p+1}`, then
`coind Emb_d(M, ℝ^d) = d - p - 1`. -/
theorem corollary_5_3 {M : Type} [TopologicalSpace M] [LocallyCompactSpace M] {p d : ℕ}
    (hpd : p ≤ d) (hbits : DisjointBits p (d - p)) (hht : Z2.HeightGE (Config2 M) p)
    (ι : C(M, E (p+1))) (hι : IsEmbedding ι) (q : ℕ) :
    CoindexGE (embFlip M d d) q ↔ q + p + 1 ≤ d := by
  constructor
  · intro h
    by_contra hn
    exact lemma_5_2 hpd hht (h.of_le (by omega)) hbits
  · intro hq
    exact coindexGE_emb_of_dimension ι hι (by omega)

/-- Section 5 of arXiv:2010.11996, the sentence before Corollary 5.3: for a nonempty topological
manifold `M` of dimension `p+1` there is a `ℤ/2`-map `S^p → F₂(M)`, so `coind F₂(M) ≥ p` and
`ht F₂(M) ≥ p`. -/
theorem manifold_config2_coindex {M : Type} [TopologicalSpace M] [T2Space M] [Nonempty M]
    {p : ℕ} [ChartedSpace (E (p+1)) M] :
    Z2.CoindexGE (Config2 M) p ∧ Z2.HeightGE (Config2 M) p :=
  ⟨coindexGE_config2_of_chartedSpace, heightGE_config2_of_chartedSpace⟩

/-- Corollary 5.3 of arXiv:2010.11996 for a nonempty topological manifold of dimension `p+1`
embedded in `ℝ^{p+1}`. By invariance of domain such a manifold is an open subset of `ℝ^{p+1}`,
so this form covers open subsets, not closed manifolds; spheres are `corollary_5_3_sphere`. -/
theorem corollary_5_3_manifold {M : Type} [TopologicalSpace M] [T2Space M] [Nonempty M]
    {p d : ℕ} [ChartedSpace (E (p+1)) M] (hpd : p ≤ d) (hbits : DisjointBits p (d - p))
    (ι : C(M, E (p+1))) (hι : IsEmbedding ι) (q : ℕ) :
    CoindexGE (embFlip M d d) q ↔ q + p + 1 ≤ d :=
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E (p+1)) M
  corollary_5_3 hpd hbits heightGE_config2_of_chartedSpace ι hι q

end SpacesOfEmbeddings
