module

public import RandomInvolution.ZtildeHomology
public import RandomInvolution.Quotient

/-!
# Theorem 1 (4): `H_{2d+1}(Z) ≠ 0` with high probability

§7 of arXiv:2210.11316: "as `f_i(Z̃) = 2 f_i(Z)` the exact same inequalities hold for `Z`".

* `split_unique`: a set has at most one partition into two cliques without edges between them,
  up to exchanging the two parts;
* `insert_notMem_zFaces`: a face `P ⊔ M` of `Z(G)` that can be enlarged on neither side is
  maximal in `Z(G)`;
* `faceCount_eq_two_mul`: `f_i(Z̃(G)) = 2 f_i(Z(G))` (faces with `k ≥ 1` vertices);
* `theorem_28_lower_Z`, `theorem_28_upper_Z`: Theorem 28 for the face numbers `zFaceCount` of
  `Z(G)`;
* `theorem_1_4`: for `1/(d + 1) < α < 1/d`, with high probability `H̃_{2d+1}(Z(G)) ≠ 0` with
  coefficients in `ℚ` and in `ℤ`, for `G ∼ G(n, n^{-α})`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory SimpleGraph unitInterval Finset Filter TopComb TopComb.RandomGraph

variable {V : Type}

/-- In a face `τ₁ ⊔ τ₂` two distinct vertices are adjacent iff they lie on the same side. -/
theorem IsSplitFace.adj_iff {G : SimpleGraph V} {τ₁ τ₂ : Finset V} (h : IsSplitFace G τ₁ τ₂)
    {v w : V} (hv : v ∈ τ₁ ∪ τ₂) (hw : w ∈ τ₁ ∪ τ₂) (hvw : v ≠ w) :
    G.Adj v w ↔ (v ∈ τ₁ ↔ w ∈ τ₁) := by
  obtain ⟨h1, h2, hd, hn⟩ := h
  have hv2 : v ∈ τ₂ ↔ v ∉ τ₁ := ⟨fun h h' => Finset.disjoint_left.1 hd h' h,
    fun h => (mem_union.1 hv).resolve_left h⟩
  have hw2 : w ∈ τ₂ ↔ w ∉ τ₁ := ⟨fun h h' => Finset.disjoint_left.1 hd h' h,
    fun h => (mem_union.1 hw).resolve_left h⟩
  by_cases hv1 : v ∈ τ₁ <;> by_cases hw1 : w ∈ τ₁
  · simp only [hv1, hw1, iff_true]; exact h1 hv1 hw1 hvw
  · simp only [hv1, hw1, iff_false, not_true_eq_false]; exact hn v hv1 w (hw2.2 hw1)
  · simp only [hv1, hw1, false_iff, not_true_eq_false, iff_false]
    exact fun h => hn w hw1 v (hv2.2 hv1) (G.adj_symm h)
  · simp only [hv1, hw1, iff_true]; exact h2 (hv2.2 hv1) (hw2.2 hw1) hvw

/-- **Uniqueness of the split.** Two partitions of the same set into two cliques without edges
between them agree up to exchanging the parts. -/
theorem split_unique {G : SimpleGraph V} {τ₁ τ₂ σ₁ σ₂ : Finset V} (h : IsSplitFace G τ₁ τ₂)
    (h' : IsSplitFace G σ₁ σ₂) (hu : σ₁ ∪ σ₂ = τ₁ ∪ τ₂) :
    (σ₁ = τ₁ ∧ σ₂ = τ₂) ∨ (σ₁ = τ₂ ∧ σ₂ = τ₁) := by
  -- the parts are determined by the first part and the union
  have hpart : ∀ {A B C D : Finset V}, Disjoint A B → Disjoint C D → A ∪ B = C ∪ D → A = C →
      B = D := by
    intro A B C D hAB hCD hu hAC
    subst hAC
    ext v
    constructor
    · intro hv
      have : v ∈ A ∪ D := hu ▸ mem_union_right _ hv
      exact (mem_union.1 this).resolve_left fun h => Finset.disjoint_left.1 hAB h hv
    · intro hv
      have : v ∈ A ∪ B := hu.symm ▸ mem_union_right _ hv
      exact (mem_union.1 this).resolve_left fun h => Finset.disjoint_left.1 hCD h hv
  rcases (τ₁ ∪ τ₂).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [union_eq_empty] at he
    rw [he.1, he.2, union_empty, union_eq_empty] at hu
    rw [he.1, he.2]
    exact Or.inl ⟨hu.1, hu.2⟩
  have hx' : x ∈ σ₁ ∪ σ₂ := hu ▸ hx
  -- membership in `σ₁` and in `τ₁` compare to `x` in the same way
  have key : ∀ v ∈ τ₁ ∪ τ₂, ((v ∈ σ₁ ↔ x ∈ σ₁) ↔ (v ∈ τ₁ ↔ x ∈ τ₁)) := by
    intro v hv
    by_cases hvx : v = x
    · subst hvx; simp
    · rw [← h.adj_iff hv hx hvx, ← h'.adj_iff (hu ▸ hv) hx' hvx]
  have hsub1 : σ₁ ⊆ τ₁ ∪ τ₂ := hu ▸ subset_union_left
  by_cases hc : x ∈ σ₁ ↔ x ∈ τ₁
  · left
    have h1 : σ₁ = τ₁ := by
      ext v
      constructor
      · intro hv; have := key v (hsub1 hv); tauto
      · intro hv; have := key v (mem_union_left _ hv); tauto
    exact ⟨h1, hpart h'.2.2.1 h.2.2.1 hu h1⟩
  · right
    have h1 : σ₁ = τ₂ := by
      have hd := h.2.2.1
      ext v
      constructor
      · intro hv
        have hv' := hsub1 hv
        have := key v hv'
        rcases mem_union.1 hv' with h2 | h2
        · tauto
        · exact h2
      · intro hv
        have hv1 : v ∉ τ₁ := fun h1 => Finset.disjoint_left.1 hd h1 hv
        have := key v (mem_union_right _ hv)
        tauto
    have hu' : σ₁ ∪ σ₂ = τ₂ ∪ τ₁ := by rw [hu, union_comm]
    exact ⟨h1, hpart h'.2.2.1 (disjoint_comm.1 h.2.2.1) hu' h1⟩

variable [Fintype V]

/-- The faces of `Z(G)` together with `∅`. -/
def zFaces (G : SimpleGraph V) : Set (Finset V) := {τ | τ = ∅ ∨ τ ∈ Zfaces G}

omit [Fintype V] in
theorem mem_Zfaces_iff (G : SimpleGraph V) (τ : Finset V) :
    τ ∈ Zfaces G ↔ τ.Nonempty ∧ ∃ τ₁ τ₂, IsSplitFace G τ₁ τ₂ ∧ τ₁ ∪ τ₂ = τ := by
  rw [← theorem_11, lemma_10]
  constructor
  · rintro ⟨τ₁, τ₂, hd, hu, hne, h1, h2, hn⟩
    exact ⟨hne, τ₁, τ₂, ⟨h1, h2, hd, hn⟩, hu⟩
  · rintro ⟨hne, τ₁, τ₂, ⟨h1, h2, hd, hn⟩, hu⟩
    exact ⟨τ₁, τ₂, hd, hu, hne, h1, h2, hn⟩

omit [Fintype V] in
theorem zFaces_down (G : SimpleGraph V) : ∀ s ∈ zFaces G, ∀ t ⊆ s, t ∈ zFaces G := by
  rintro s (rfl | hs) t hts
  · exact Or.inl (subset_empty.1 hts)
  rcases t.eq_empty_or_nonempty with rfl | htne
  · exact Or.inl rfl
  right
  obtain ⟨-, τ₁, τ₂, hf, hu⟩ := (mem_Zfaces_iff G s).1 hs
  refine (mem_Zfaces_iff G t).2 ⟨htne, τ₁ ∩ t, τ₂ ∩ t,
    hf.mono inter_subset_left inter_subset_left, ?_⟩
  rw [← union_inter_distrib_right, hu, inter_eq_right.2 hts]

section Faces

omit [Fintype V]

/-- The two parts of a face of `Z̃(G)` can be exchanged. -/
theorem IsSplitFace.symm {G : SimpleGraph V} {P M : Finset V} (h : IsSplitFace G P M) :
    IsSplitFace G M P :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun a ha b hb hab => h.2.2.2 b hb a ha (G.adj_symm hab)⟩

/-- Faces are carried to faces by an embedding onto an induced subgraph. -/
theorem IsSplitFace.map {W : Type} {H : SimpleGraph W} {G : SimpleGraph V} {e : W ↪ V}
    (he : ∀ i j, G.Adj (e i) (e j) ↔ H.Adj i j) {P M : Finset W} (h : IsSplitFace H P M) :
    IsSplitFace G (P.map e) (M.map e) := by
  obtain ⟨hP, hM, hd, hn⟩ := h
  refine ⟨?_, ?_, (disjoint_map e).2 hd, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 hx)
    obtain ⟨j, hj, rfl⟩ := mem_map.1 (mem_coe.1 hy)
    exact (he i j).2 (hP hi hj fun h => hxy (h ▸ rfl))
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 hx)
    obtain ⟨j, hj, rfl⟩ := mem_map.1 (mem_coe.1 hy)
    exact (he i j).2 (hM hi hj fun h => hxy (h ▸ rfl))
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hy
    exact hn i hi j hj ((he i j).1 hxy)

theorem mem_zFaces_of_isSplitFace {G : SimpleGraph V} {τ₁ τ₂ : Finset V}
    (h : IsSplitFace G τ₁ τ₂) : τ₁ ∪ τ₂ ∈ zFaces G := by
  rcases (τ₁ ∪ τ₂).eq_empty_or_nonempty with he | hne
  · exact Or.inl he
  · exact Or.inr ((mem_Zfaces_iff G _).2 ⟨hne, τ₁, τ₂, h, rfl⟩)

/-- A face `P ⊔ M` of `Z(G)` that can be enlarged neither on the side of `P` nor on the side of
`M` is maximal in `Z(G)`: the split of a face containing it restricts to the split of `P ∪ M`,
which is unique. -/
theorem insert_notMem_zFaces {G : SimpleGraph V} {P M : Finset V} (hPM : IsSplitFace G P M)
    {v : V} (hA : ¬ IsSplitFace G (insert v P) M)
    (hB : ¬ IsSplitFace G P (insert v M)) : insert v (P ∪ M) ∉ zFaces G := by
  intro hZ
  rcases hZ with hZ | hZ
  · exact absurd hZ (insert_ne_empty _ _)
  obtain ⟨-, τ₁, τ₂, hτ, hu⟩ := (mem_Zfaces_iff G _).1 hZ
  have hres : IsSplitFace G (τ₁ ∩ (P ∪ M)) (τ₂ ∩ (P ∪ M)) :=
    hτ.mono inter_subset_left inter_subset_left
  have hres_u : τ₁ ∩ (P ∪ M) ∪ τ₂ ∩ (P ∪ M) = P ∪ M := by
    rw [← union_inter_distrib_right, hu]
    exact inter_eq_right.2 (subset_insert _ _)
  have hv12 : v ∈ τ₁ ∪ τ₂ := by rw [hu]; exact mem_insert_self _ _
  rcases split_unique hPM hres hres_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases mem_union.1 hv12 with hv1 | hv2
    · refine hA (hτ.mono (insert_subset hv1 ?_) ?_)
      · rw [← h1]; exact inter_subset_left
      · rw [← h2]; exact inter_subset_left
    · refine hB (hτ.mono ?_ (insert_subset hv2 ?_))
      · rw [← h1]; exact inter_subset_left
      · rw [← h2]; exact inter_subset_left
  · rcases mem_union.1 hv12 with hv1 | hv2
    · refine hB (hτ.mono (insert_subset hv1 ?_) ?_).symm
      · rw [← h1]; exact inter_subset_left
      · rw [← h2]; exact inter_subset_left
    · refine hA (hτ.mono ?_ (insert_subset hv2 ?_)).symm
      · rw [← h1]; exact inter_subset_left
      · rw [← h2]; exact inter_subset_left

end Faces

/-- **`f_i(Z̃) = 2 f_i(Z)`**: the faces of `Z̃(G)` with `k ≥ 1` vertices are twice as many as the
faces of `Z(G)` with `k` vertices. -/
theorem faceCount_eq_two_mul (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    faceCount k G = 2 * #((univ : Finset (Finset V)).filter fun τ => τ ∈ Zfaces G ∧ #τ = k) := by
  rw [faceCount_eq_card]
  norm_cast
  set T := (univ : Finset (Finset V)).filter fun τ => τ ∈ Zfaces G ∧ #τ = k
  rw [card_eq_sum_card_fiberwise (f := fun ω : Finset (Signed.Label V) => ω.toLeft ∪ ω.toRight)
    (t := T) ?_]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun τ hτ => ?_
    obtain ⟨hZ, hτk⟩ := (mem_filter.1 hτ).2
    obtain ⟨hne, τ₁, τ₂, hf, hu⟩ := (mem_Zfaces_iff G τ).1 hZ
    have hne' : τ₁.disjSum τ₂ ≠ τ₂.disjSum τ₁ := by
      intro h
      have h1 := congrArg Finset.toLeft h
      simp only [toLeft_disjSum] at h1
      subst h1
      have : τ₁ = ∅ := disjoint_self.1 hf.2.2.1
      subst this
      simp at hu
      exact hne.ne_empty hu.symm
    rw [← card_pair hne']
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hω, -⟩, hωu⟩
      rcases split_unique hf hω (hωu.trans hu.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [← h1, ← h2, toLeft_disjSum_toRight]
      · right; rw [← h1, ← h2, toLeft_disjSum_toRight]
    · rintro (rfl | rfl)
      · simp only [toLeft_disjSum, toRight_disjSum, card_disjSum]
        refine ⟨⟨hf, ?_⟩, hu⟩
        rw [← hτk, ← hu, card_union_of_disjoint hf.2.2.1]
      · simp only [toLeft_disjSum, toRight_disjSum, card_disjSum]
        refine ⟨⟨⟨hf.2.1, hf.1, disjoint_comm.1 hf.2.2.1,
          fun a ha b hb h => hf.2.2.2 b hb a ha (G.adj_symm h)⟩, ?_⟩, by rw [union_comm, hu]⟩
        rw [← hτk, ← hu, card_union_of_disjoint hf.2.2.1, add_comm]
  · intro ω hω
    obtain ⟨hf, hωk⟩ := (mem_filter.1 hω).2
    have hc : #(ω.toLeft ∪ ω.toRight) = k := by
      rw [card_union_of_disjoint hf.2.2.1, card_toLeft_add_card_toRight, hωk]
    refine mem_filter.2 ⟨mem_univ _, (mem_Zfaces_iff G _).2 ⟨?_, _, _, hf, rfl⟩, hc⟩
    rw [← card_pos, hc]; exact hk

theorem natCard_faces_zFaces (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    2 * (Nat.card (SetChain.faces (zFaces G) k) : ℝ) = faceCount k G := by
  rw [faceCount_eq_two_mul G hk]
  congr 1
  norm_cast
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
  simp only [SetChain.faces, zFaces, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨rfl | h, hc⟩
    · simp at hc; omega
    · exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨Or.inr h, hc⟩

variable {α : ℝ}

/-- **Theorem 1 (4)** (with high probability). For `1/(d + 1) < α < 1/d`, with high probability
the reduced simplicial homology `H̃_{2d+1}(Z(G))` of `G ∼ G(n, n^{-α})` is nonzero, with
coefficients in `ℚ` and in `ℤ`. -/
theorem theorem_1_4 {d : ℕ} (hα0 : 0 < α) (hα : α * d < 1) (hα1 : 1 < α * (d + 1)) :
    WHP (pw α) fun _ G => ¬ SetChain.HZero ℚ (zFaces G) (2 * d + 1) ∧
      ¬ SetChain.HZero ℤ (zFaces G) (2 * d + 1) := by
  refine (faceCount_middle_dominates hα0 hα hα1).mono fun n G h => ?_
  have hlt : Nat.card (SetChain.faces (zFaces G) (2 * d + 1)) +
      Nat.card (SetChain.faces (zFaces G) (2 * d + 1 + 2)) <
      Nat.card (SetChain.faces (zFaces G) (2 * d + 1 + 1)) := by
    have h1 := natCard_faces_zFaces G (k := 2 * d + 1) (by omega)
    have h2 := natCard_faces_zFaces G (k := 2 * d + 3) (by omega)
    have h3 := natCard_faces_zFaces G (k := 2 * d + 2) (by omega)
    rw [show 2 * d + 1 + 2 = 2 * d + 3 by ring, show 2 * d + 1 + 1 = 2 * d + 2 by ring]
    have : (Nat.card (SetChain.faces (zFaces G) (2 * d + 1)) : ℝ) +
        Nat.card (SetChain.faces (zFaces G) (2 * d + 3)) <
        Nat.card (SetChain.faces (zFaces G) (2 * d + 2)) := by linarith
    exact_mod_cast this
  have hQ := SetChain.not_hZero_of_card_lt (K := ℚ) (zFaces G) (2 * d + 1) (zFaces_down G) hlt
  exact ⟨hQ, fun hZ => hQ (SetChain.hZero_rat_of_hZero_int hZ)⟩

/-- The number of faces of `Z(G)` with `m` vertices (the `(m − 1)`-dimensional faces). -/
def zFaceCount (m : ℕ) (G : SimpleGraph V) : ℝ :=
  #((univ : Finset (Finset V)).filter fun τ => τ ∈ Zfaces G ∧ #τ = m)

/-- **Theorem 28, first part, for `Z`** (with high probability). If `α d < 1` and
`1 ≤ i ≤ 2d + 1`, then for every `γ < 1 − α ⌊i/2⌋`, with high probability
`n^γ f_{i−1}(Z) ≤ f_i(Z)` for `Z = Z(G)`, `G ∼ G(n, n^{-α})`. -/
theorem theorem_28_lower_Z {d : ℕ} (hα0 : 0 < α) (hα : α * d < 1) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ 2 * d + 1) {γ : ℝ} (hγ : γ < 1 - α * (i / 2 : ℕ)) :
    WHP (pw α) fun n G => (n : ℝ) ^ γ * zFaceCount i G ≤ zFaceCount (i + 1) G :=
  (theorem_28_lower hα0 hα hi hγ).mono fun n G h => by
    rw [faceCount_eq_two_mul G hi1, faceCount_eq_two_mul G (by omega)] at h
    unfold zFaceCount
    linarith

/-- **Theorem 28, second part, for `Z`** (with high probability). If `i ≥ 1` and
`α (⌈i/2⌉ − 1) < 2`, then for every `γ < α ⌊i/2⌋ − 1`, with high probability
`n^γ f_i(Z) ≤ f_{i−1}(Z)`. -/
theorem theorem_28_upper_Z {i : ℕ} (hα0 : 0 < α) (hi : 1 ≤ i)
    (hK : α * ((((i + 1) / 2 : ℕ) : ℝ) - 1) < 2) {γ : ℝ} (hγ : γ < α * (i / 2 : ℕ) - 1) :
    WHP (pw α) fun n G => (n : ℝ) ^ γ * zFaceCount (i + 1) G ≤ zFaceCount i G :=
  (theorem_28_upper hα0 hi hK hγ).mono fun n G h => by
    rw [faceCount_eq_two_mul G hi, faceCount_eq_two_mul G (by omega)] at h
    unfold zFaceCount
    linarith

end RandomInvolution
