import SpacesOfEmbeddings.Basic
import SpacesOfEmbeddings.Main
import TopComb.Embedding.Complexes
import TopComb.Embedding.HemiIcosahedron
import TopComb.Embedding.KuehnelBanchoff.Map
import TopComb.Embedding.ProjectiveComplexes
import TopComb.Embedding.MomentCurve
import TopComb.Index.Joined
import TopComb.Index.Connectivity

/-!
# Chiral embeddings and almost-embeddings

The exact coindices of Corollaries 1.2 and 1.3 of arXiv:2010.11996, with their path
formulations. The almost-embeddings of the six- and nine-vertex complexes send the vertices to
the stretched moment curve.

The Section 1.1 chirality claims for embeddings of `ℝP²` in `ℝ⁴` and of `ℂP²` in `ℝ⁷` follow by
restricting embeddings along the continuous injection from the six-vertex complex into `ℝP²` and
along the continuous map `kuehnelBanchoffMap` from the nine-vertex complex into `ℂP²`, which
separates points with disjoint supports; their isotopy forms follow by currying.

The chirality claim for complete graphs in Section 2 is Theorem 1.5 with `ℓ = 1`, `m = 1`, and
an `(n - 4)`-coloring of the Kneser graph of the nonfaces of `K_n`.
-/

noncomputable section

open TopComb TopComb.Embedding Finset

namespace SpacesOfEmbeddings

/-- The stretched moment curve gives an almost-embedding of the six-vertex complex in `ℝ⁴`. -/
theorem rp2Six_momentCurve_mem : momentCurveMap rp2Six 4 ∈ AEmb rp2Six 4 :=
  momentCurveMap_mem_aemb rp2Six fun _ hσ _ hτ h => rp2Six_disjoint_card hσ hτ h

/-- The stretched moment curve gives an almost-embedding of the nine-vertex complex in `ℝ⁷`. -/
theorem cp2Nine_momentCurve_mem : momentCurveMap cp2Nine 7 ∈ AEmb cp2Nine 7 :=
  momentCurveMap_mem_aemb cp2Nine fun _ hσ _ hτ h => cp2Nine_disjoint_card hσ hτ h

/-- The real-projective-complex upper bound of Corollary 1.2 of arXiv:2010.11996. -/
theorem corollary_1_2_rp2_not_one : ¬ CoindexGE (aembFlip rp2Six 4 1) 1 :=
  theorem_1_5_coloring rp2Six rp2Six_nonfaces_colorable_one (by omega) (by norm_num)
    (by omega) (by simp [DisjointBits])

/-- The complex-projective-complex upper bound of Corollary 1.2 of arXiv:2010.11996. -/
theorem corollary_1_2_cp2_not_one : ¬ CoindexGE (aembFlip cp2Nine 7 1) 1 :=
  theorem_1_5_coloring cp2Nine cp2Nine_nonfaces_colorable_one (by omega) (by norm_num)
    (by omega) (by simp [DisjointBits])

/-- The exact real-projective-complex coindex in Corollary 1.2 of arXiv:2010.11996. -/
theorem corollary_1_2_rp2 (q : ℕ) : CoindexGE (aembFlip rp2Six 4 1) q ↔ q ≤ 0 := by
  constructor
  · intro h
    by_contra hn
    exact corollary_1_2_rp2_not_one (h.of_le (by omega))
  · intro hq
    obtain rfl : q = 0 := by omega
    exact ConnectedCover.coindex_zero
      (τ := ⟨aembFlip _ _ _, continuous_aembFlip _ _ _⟩)
      (aembFlip_involutive _ _ _) ⟨momentCurveMap rp2Six 4, rp2Six_momentCurve_mem⟩

/-- The exact complex-projective-complex coindex in Corollary 1.2 of arXiv:2010.11996. -/
theorem corollary_1_2_cp2 (q : ℕ) : CoindexGE (aembFlip cp2Nine 7 1) q ↔ q ≤ 0 := by
  constructor
  · intro h
    by_contra hn
    exact corollary_1_2_cp2_not_one (h.of_le (by omega))
  · intro hq
    obtain rfl : q = 0 := by omega
    exact ConnectedCover.coindex_zero
      (τ := ⟨aembFlip _ _ _, continuous_aembFlip _ _ _⟩)
      (aembFlip_involutive _ _ _) ⟨momentCurveMap cp2Nine 7, cp2Nine_momentCurve_mem⟩

/-- The path formulation of the real-projective-complex assertion in Corollary 1.2
of arXiv:2010.11996. -/
theorem corollary_1_2_rp2_path (f : AEmb rp2Six 4) :
    ¬ Joined f (aembFlip rp2Six 4 1 f) := by
  intro h
  apply corollary_1_2_rp2_not_one
  exact (coindexGE_one_iff (continuous_aembFlip rp2Six 4 1)
    (aembFlip_involutive rp2Six 4 1)).mpr ⟨f, h⟩

/-- Section 1.1 of arXiv:2010.11996: an embedding of `ℝP²` into `ℝ⁴` is not joined to
its mirror image in the compact-open embedding space. -/
theorem rp2_embeddings_chiral (f : Emb (TauCeti.RealProjectiveSpace 2) 4) :
    ¬ Joined f (embFlip _ 4 1 f) := by
  intro h
  apply corollary_1_2_rp2_not_one
  exact coindexGE_aemb_of_injective rp2Six hemiIcosahedronMap hemiIcosahedronMap_injective
    ((lemma_2_1 (TauCeti.RealProjectiveSpace 2) 4 1).mpr ⟨f, h⟩)

/-- Section 1.1 of arXiv:2010.11996 in isotopy form: no jointly continuous map
`I × ℝP² → ℝ⁴` whose slices are embeddings joins an embedding of `ℝP²` into `ℝ⁴` to its
mirror image. Currying such an isotopy gives a path in the compact-open embedding space. -/
theorem rp2_embeddings_not_isotopic_mirror (f : Emb (TauCeti.RealProjectiveSpace 2) 4) :
    ¬ ∃ F : C(unitInterval × TauCeti.RealProjectiveSpace 2, EuclideanSpace ℝ (Fin 4)),
      (∀ t, Topology.IsEmbedding (fun x => F (t, x))) ∧ (∀ x, F (0, x) = f.val x) ∧
      ∀ x, F (1, x) = flipFirst 4 1 (f.val x) := by
  rintro ⟨F, he, h0, h1⟩
  let g : C(unitInterval, Emb (TauCeti.RealProjectiveSpace 2) 4) :=
    ⟨fun t => ⟨F.curry t, he t⟩, F.curry.continuous.subtype_mk _⟩
  exact rp2_embeddings_chiral f
    ⟨⟨g, Subtype.ext (ContinuousMap.ext h0), Subtype.ext (ContinuousMap.ext h1)⟩⟩

/-- Section 1.1 of arXiv:2010.11996: an embedding of `ℂP²` into `ℝ⁷` is not joined to
its mirror image in the compact-open embedding space. -/
theorem cp2_embeddings_chiral (f : Emb (TauCeti.ComplexProjectiveSpace 2) 7) :
    ¬ Joined f (embFlip _ 7 1 f) := by
  intro h
  apply corollary_1_2_cp2_not_one
  exact coindexGE_aemb_of_disjoint cp2Nine KuehnelBanchoff.kuehnelBanchoffMap
    KuehnelBanchoff.kuehnelBanchoffMap_ne
    ((lemma_2_1 (TauCeti.ComplexProjectiveSpace 2) 7 1).mpr ⟨f, h⟩)

/-- Section 1.1 of arXiv:2010.11996 in isotopy form: no jointly continuous map
`I × ℂP² → ℝ⁷` whose slices are embeddings joins an embedding of `ℂP²` into `ℝ⁷` to its
mirror image. -/
theorem cp2_embeddings_not_isotopic_mirror (f : Emb (TauCeti.ComplexProjectiveSpace 2) 7) :
    ¬ ∃ F : C(unitInterval × TauCeti.ComplexProjectiveSpace 2, EuclideanSpace ℝ (Fin 7)),
      (∀ t, Topology.IsEmbedding (fun x => F (t, x))) ∧ (∀ x, F (0, x) = f.val x) ∧
      ∀ x, F (1, x) = flipFirst 7 1 (f.val x) := by
  rintro ⟨F, he, h0, h1⟩
  let g : C(unitInterval, Emb (TauCeti.ComplexProjectiveSpace 2) 7) :=
    ⟨fun t => ⟨F.curry t, he t⟩, F.curry.continuous.subtype_mk _⟩
  exact cp2_embeddings_chiral f
    ⟨⟨g, Subtype.ext (ContinuousMap.ext h0), Subtype.ext (ContinuousMap.ext h1)⟩⟩

/-- The path formulation of the complex-projective-complex assertion in Corollary 1.2
of arXiv:2010.11996. -/
theorem corollary_1_2_cp2_path (f : AEmb cp2Nine 7) :
    ¬ Joined f (aembFlip cp2Nine 7 1 f) := by
  intro h
  apply corollary_1_2_cp2_not_one
  exact (coindexGE_one_iff (continuous_aembFlip cp2Nine 7 1)
    (aembFlip_involutive cp2Nine 7 1)).mpr ⟨f, h⟩

/-- The skeleton upper bound of Corollary 1.3 of arXiv:2010.11996. -/
theorem corollary_1_3_skeleton_not_one (k : ℕ) :
    ¬ CoindexGE (aembFlip ((Cx.full (2*k+2)).skel k) (2*k+1) 1) 1 :=
  theorem_1_5_coloring _ (skeleton_kneser_colorable k) (by omega) (by omega)
    (by omega) (by simp [DisjointBits])

/-- The triple-join upper bound of Corollary 1.3 of arXiv:2010.11996. -/
theorem corollary_1_3_join_not_one (k : ℕ) :
    ¬ CoindexGE (aembFlip (threeJoin k) (2*k+1) 1) 1 :=
  theorem_1_5_coloring _ (threeJoin_kneser_colorable k) (by omega) (by omega)
    (by omega) (by simp [DisjointBits])

/-- The exact skeleton coindex in Corollary 1.3 of arXiv:2010.11996. -/
theorem corollary_1_3_skeleton (k q : ℕ) :
    CoindexGE (aembFlip ((Cx.full (2*k+2)).skel k) (2*k+1) 1) q ↔ q ≤ 0 := by
  constructor
  · intro h
    by_contra hn
    exact corollary_1_3_skeleton_not_one k (h.of_le (by omega))
  · intro hq
    have : q = 0 := by omega
    subst q
    exact ConnectedCover.coindex_zero
      (τ := ⟨aembFlip _ _ _, continuous_aembFlip _ _ _⟩)
      (aembFlip_involutive _ _ _)
      (embToAemb _ _ ⟨skeletonEmbedding k, skeletonEmbedding_isEmbedding k⟩)

/-- The exact triple-join coindex in Corollary 1.3 of arXiv:2010.11996. -/
theorem corollary_1_3_join (k q : ℕ) :
    CoindexGE (aembFlip (threeJoin k) (2*k+1) 1) q ↔ q ≤ 0 := by
  constructor
  · intro h
    by_contra hn
    exact corollary_1_3_join_not_one k (h.of_le (by omega))
  · intro hq
    have : q = 0 := by omega
    subst q
    exact ConnectedCover.coindex_zero
      (τ := ⟨aembFlip _ _ _, continuous_aembFlip _ _ _⟩)
      (aembFlip_involutive _ _ _)
      (embToAemb _ _ ⟨threeJoinEmbedding k, threeJoinEmbedding_isEmbedding k⟩)

/-- The skeleton path obstruction of Corollary 1.3 of arXiv:2010.11996. -/
theorem corollary_1_3_skeleton_path (k : ℕ)
    (f : AEmb ((Cx.full (2*k+2)).skel k) (2*k+1)) :
    ¬ Joined f (aembFlip ((Cx.full (2*k+2)).skel k) (2*k+1) 1 f) := by
  intro h
  apply corollary_1_3_skeleton_not_one k
  exact (coindexGE_one_iff (continuous_aembFlip _ _ _)
    (aembFlip_involutive _ _ _)).mpr ⟨f, h⟩

/-- The triple-join path obstruction of Corollary 1.3 of arXiv:2010.11996. -/
theorem corollary_1_3_join_path (k : ℕ) (f : AEmb (threeJoin k) (2*k+1)) :
    ¬ Joined f (aembFlip (threeJoin k) (2*k+1) 1 f) := by
  intro h
  apply corollary_1_3_join_not_one k
  exact (coindexGE_one_iff (continuous_aembFlip _ _ _)
    (aembFlip_involutive _ _ _)).mpr ⟨f, h⟩

/-- The Kneser graph of the nonfaces of the complete graph on `N + 1 ≥ 5` vertices, the sets of
at least three vertices, is `(N - 3)`-colorable. For each vertex `i < N - 4` the nonfaces
through `i` form one color class; the remaining nonfaces lie in the last five vertices and
pairwise intersect. -/
theorem completeGraph_nonfaces_colorable {N : ℕ} (hN : 4 ≤ N) :
    (kneserGraph ((Cx.full N).skel 1).nonfaces).Colorable (N - 3) := by
  classical
  have hcard : ∀ σ ∈ ((Cx.full N).skel 1).nonfaces, 3 ≤ σ.card := by
    intro σ hσ
    by_contra h
    exact hσ.2 ⟨hσ.1, by omega⟩
  have hne : ∅ ∉ ((Cx.full N).skel 1).nonfaces := fun h => Finset.not_nonempty_empty h.1
  rw [colorable_iff_intersecting_cover hne]
  let C : Fin (N - 3) → Set (Finset (Fin (N+1))) := fun i =>
    {σ | σ ∈ ((Cx.full N).skel 1).nonfaces ∧
      ((∃ h : i.val < N - 4, (⟨i.val, by omega⟩ : Fin (N+1)) ∈ σ) ∨
        (i.val = N - 4 ∧ ∀ v ∈ σ, N - 4 ≤ v.val))}
  refine ⟨C, fun i => ?_, ?_⟩
  · rintro σ ⟨hσ, h1 | h1⟩ τ ⟨hτ, h2 | h2⟩
    · obtain ⟨hi, hσi⟩ := h1
      obtain ⟨_, hτi⟩ := h2
      exact Finset.not_disjoint_iff.mpr ⟨_, hσi, hτi⟩
    · exact absurd h2.1 (by obtain ⟨hi, _⟩ := h1; omega)
    · exact absurd h1.1 (by obtain ⟨hi, _⟩ := h2; omega)
    · intro hd
      have hsub : σ ∪ τ ⊆ (univ : Finset (Fin 5)).image
          (fun j : Fin 5 => (⟨N - 4 + j.val, by omega⟩ : Fin (N+1))) := by
        intro v hv
        have hv4 : N - 4 ≤ v.val := by
          rcases Finset.mem_union.mp hv with hv | hv
          · exact h1.2 v hv
          · exact h2.2 v hv
        refine Finset.mem_image.mpr ⟨⟨v.val - (N - 4), by omega⟩, mem_univ _, ?_⟩
        ext
        simp only
        omega
      have := (card_le_card hsub).trans card_image_le
      rw [card_union_of_disjoint hd] at this
      have := hcard σ hσ
      have := hcard τ hτ
      simp at *
      omega
  · ext σ
    simp only [Set.mem_iUnion]
    constructor
    · intro hσ
      by_cases h : ∃ v ∈ σ, v.val < N - 4
      · obtain ⟨v, hv, hlt⟩ := h
        exact ⟨⟨v.val, by omega⟩, hσ, Or.inl ⟨hlt, by simpa using hv⟩⟩
      · push Not at h
        exact ⟨⟨N - 4, by omega⟩, hσ, Or.inr ⟨rfl, h⟩⟩
    · rintro ⟨i, hσ, -⟩
      exact hσ

/-- Section 2 of arXiv:2010.11996: for `n = N + 1 ≥ 5`, no almost-embedding of the complete
graph `K_n` in `ℝ³`, in particular no embedding, is joined to its mirror image by a path of
almost-embeddings. -/
theorem completeGraph_not_joined_mirror {N : ℕ} (hN : 4 ≤ N) (f : AEmb ((Cx.full N).skel 1) 3) :
    ¬ Joined f (aembFlip ((Cx.full N).skel 1) 3 1 f) := by
  intro h
  refine theorem_1_5_coloring (d := 3) (ℓ := 1) (m := 1) _ (completeGraph_nonfaces_colorable hN)
    (by omega) (by omega) (by omega) (by simp [DisjointBits]) ?_
  exact (coindexGE_one_iff (continuous_aembFlip _ 3 1) (aembFlip_involutive _ 3 1)).mpr ⟨f, h⟩

end SpacesOfEmbeddings
