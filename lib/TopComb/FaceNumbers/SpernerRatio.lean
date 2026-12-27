module

public import TopComb.FaceNumbers.UpperBound

/-!
# Sperner's inequality for face numbers, and complexes with many vertices

Let `K` be a finite simplicial complex with `n` vertices, and let `f̃_k` be the number of its faces
with `k` vertices (`PreAbstractSimplicialComplex.augFaceCount`, with `f̃_0 = 1`).

* `TopComb.FaceNumbers.succ_mul_augFaceCount_succ_le`: **Sperner's inequality**
  `(k + 1) f̃_{k+1} ≤ (n - k) f̃_k`.
* `TopComb.FaceNumbers.succ_mul_augFaceCount_succ_eq_iff`: for `f̃_k ≠ 0` equality holds if and only
  if all sets of `k + 1` vertices are faces.
* `TopComb.FaceNumbers.hNumber_le_of_many_vertices`: if `d k ≤ n + (k - 1) ^ 2` and `k ≤ d`, then
  `h_k ≤ binom (n - d + k - 1) k`.
* `TopComb.FaceNumbers.hNumber_eq_iff_of_many_vertices`: if `K` has a face with `k - 1` vertices,
  equality holds if and only if all sets of `k` vertices are faces.
* `TopComb.FaceNumbers.augFaceCount_le_of_many_vertices`: **the upper bound theorem for complexes
  with many vertices** that satisfy the Dehn–Sommerville equations.

No topological hypothesis is needed.

## References

* E. Sperner, *Ein Satz über Untermengen einer endlichen Menge*, Math. Z. 27 (1928), 544–548.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Lemmas 8.29, 8.30 and Corollary 8.31.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.FaceNumbers

/-! ### Families of finite sets -/

section Families

variable {α : Type*} [DecidableEq α] {V : Finset α} {𝒜 ℬ : Finset (Finset α)} {k : ℕ}

/-- The pairs of a member of `𝒜` and one of its elements, mapped to the set without the element. -/
private theorem image_pairs_subset (h𝒜 : ∀ σ ∈ 𝒜, σ ⊆ V) (h : ∀ σ ∈ 𝒜, ∀ x ∈ σ, σ.erase x ∈ ℬ) :
    (𝒜.sigma fun σ => σ).image (fun p => (⟨p.1.erase p.2, p.2⟩ : Σ _ : Finset α, α)) ⊆
      ℬ.sigma fun τ => V \ τ := by
  intro p hp
  obtain ⟨⟨σ, x⟩, hq, rfl⟩ := mem_image.1 hp
  obtain ⟨h1, h2⟩ := mem_sigma.1 hq
  exact mem_sigma.2 ⟨h σ h1 x h2, mem_sdiff.2 ⟨h𝒜 σ h1 h2, notMem_erase x σ⟩⟩

private theorem card_image_pairs (hcard : ∀ σ ∈ 𝒜, σ.card = k + 1) :
    ((𝒜.sigma fun σ => σ).image
      (fun p => (⟨p.1.erase p.2, p.2⟩ : Σ _ : Finset α, α))).card = (k + 1) * 𝒜.card := by
  rw [card_image_of_injOn, card_sigma, sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm]
  rintro ⟨σ, x⟩ hp ⟨τ, y⟩ hq h
  have h1 := (mem_sigma.1 hp).2
  have h2 := (mem_sigma.1 hq).2
  simp only [Sigma.mk.injEq, heq_eq_eq] at h h1 h2
  obtain ⟨h3, rfl⟩ := h
  have : σ = τ := by rw [← insert_erase h1, h3, insert_erase h2]
  rw [this]

private theorem card_target (hℬ : ∀ τ ∈ ℬ, τ ⊆ V ∧ τ.card = k) :
    (ℬ.sigma fun τ => V \ τ).card = (V.card - k) * ℬ.card := by
  rw [card_sigma, sum_congr rfl fun τ hτ => by
    rw [card_sdiff_of_subset (hℬ τ hτ).1, (hℬ τ hτ).2], sum_const, smul_eq_mul, mul_comm]

/-- **Sperner's inequality** for a family `𝒜` of sets with `k + 1` elements and a family `ℬ` of sets
with `k` elements that contains the shadow of `𝒜`. -/
theorem succ_mul_card_le_of_erase_mem (h𝒜 : ∀ σ ∈ 𝒜, σ ⊆ V ∧ σ.card = k + 1)
    (hℬ : ∀ τ ∈ ℬ, τ ⊆ V ∧ τ.card = k) (h : ∀ σ ∈ 𝒜, ∀ x ∈ σ, σ.erase x ∈ ℬ) :
    (k + 1) * 𝒜.card ≤ (V.card - k) * ℬ.card := by
  rw [← card_image_pairs fun σ hσ => (h𝒜 σ hσ).2, ← card_target hℬ]
  exact card_le_card (image_pairs_subset (fun σ hσ => (h𝒜 σ hσ).1) h)

/-- A nonempty family of `k + 1`-subsets of `V` that is closed under the exchange of an element is
the family of all `k + 1`-subsets of `V`. -/
theorem eq_powersetCard_of_exchange (h𝒜 : ∀ σ ∈ 𝒜, σ ⊆ V ∧ σ.card = k + 1) (hne : 𝒜.Nonempty)
    (h : ∀ σ ∈ 𝒜, ∀ x ∈ σ, ∀ y ∈ V, y ∉ σ → insert y (σ.erase x) ∈ 𝒜) :
    𝒜 = powersetCard (k + 1) V := by
  refine Subset.antisymm (fun σ hσ => mem_powersetCard.2 (h𝒜 σ hσ)) fun τ hτ => ?_
  obtain ⟨hτV, hτc⟩ := mem_powersetCard.1 hτ
  obtain ⟨σ, hσ, hmin⟩ := exists_min_image 𝒜 (fun σ => (τ \ σ).card) hne
  rcases (τ \ σ).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
  · rwa [eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 h0) (by rw [(h𝒜 σ hσ).2, hτc])]
  · obtain ⟨hyτ, hyσ⟩ := mem_sdiff.1 hy
    obtain ⟨x, hx⟩ : (σ \ τ).Nonempty := by
      rw [← card_pos]
      have h1 := card_sdiff_add_card_inter σ τ
      have h2 := card_sdiff_add_card_inter τ σ
      rw [inter_comm] at h2
      have h3 := card_pos.2 ⟨y, hy⟩
      have h4 := (h𝒜 σ hσ).2
      omega
    obtain ⟨hxσ, hxτ⟩ := mem_sdiff.1 hx
    refine absurd (hmin _ (h σ hσ x hxσ y (hτV hyτ) hyσ)) (not_le.2 (card_lt_card ?_))
    refine (ssubset_iff_of_subset fun z hz => ?_).2 ⟨y, hy, fun h' =>
      (mem_sdiff.1 h').2 (mem_insert_self _ _)⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
    refine mem_sdiff.2 ⟨h1, fun h3 => h2 (mem_insert_of_mem (mem_erase.2 ⟨?_, h3⟩))⟩
    rintro rfl
    exact hxτ h1

/-- **Equality in Sperner's inequality**: if `ℬ` is not empty and `k < |V|`, then `𝒜` consists of
all subsets of `V` with `k + 1` elements. -/
theorem eq_powersetCard_of_succ_mul_card_eq (h𝒜 : ∀ σ ∈ 𝒜, σ ⊆ V ∧ σ.card = k + 1)
    (hℬ : ∀ τ ∈ ℬ, τ ⊆ V ∧ τ.card = k) (h : ∀ σ ∈ 𝒜, ∀ x ∈ σ, σ.erase x ∈ ℬ)
    (hne : ℬ.Nonempty) (hk : k < V.card)
    (heq : (k + 1) * 𝒜.card = (V.card - k) * ℬ.card) : 𝒜 = powersetCard (k + 1) V := by
  have hset := eq_of_subset_of_card_le (image_pairs_subset (fun σ hσ => (h𝒜 σ hσ).1) h)
    (by rw [card_image_pairs fun σ hσ => (h𝒜 σ hσ).2, card_target hℬ, heq])
  have key : ∀ τ ∈ ℬ, ∀ y ∈ V, y ∉ τ → insert y τ ∈ 𝒜 := by
    intro τ hτ y hy hyτ
    have h1 : (⟨τ, y⟩ : Σ _ : Finset α, α) ∈ ℬ.sigma fun τ => V \ τ :=
      mem_sigma.2 ⟨hτ, mem_sdiff.2 ⟨hy, hyτ⟩⟩
    rw [← hset, mem_image] at h1
    obtain ⟨⟨σ, x⟩, h2, h3⟩ := h1
    obtain ⟨h4, h5⟩ := mem_sigma.1 h2
    simp only [Sigma.mk.injEq, heq_eq_eq] at h3 h4 h5
    obtain ⟨rfl, rfl⟩ := h3
    rwa [insert_erase h5]
  refine eq_powersetCard_of_exchange h𝒜 ?_ fun σ hσ x hx y hy hyσ =>
    key _ (h σ hσ x hx) y hy fun h' => hyσ (mem_of_mem_erase h')
  rw [← card_pos]
  have h1 := Nat.mul_pos (Nat.sub_pos_of_lt hk) (card_pos.2 hne)
  exact pos_of_mul_pos_right (heq ▸ h1) (Nat.zero_le _)

end Families

/-! ### Face numbers -/

section Complexes

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d k : ℕ}

/-- The finite set of the faces with `k` vertices, together with the empty set for `k = 0`, and the
finite set of the vertices. -/
private theorem exists_faceFamily (hK : K.faces.Finite) :
    ∃ (V : Finset ι) (𝒜 : ℕ → Finset (Finset ι)), V.card = K.faceCount 0 ∧
      (∀ v, v ∈ V ↔ ({v} : Finset ι) ∈ K) ∧ (∀ k, (𝒜 k).card = K.augFaceCount k) ∧
      (∀ k σ, σ ∈ 𝒜 k ↔ (σ = ∅ ∨ σ ∈ K) ∧ σ.card = k) ∧ ∀ k, ∀ σ ∈ 𝒜 k, σ ⊆ V := by
  classical
  have hV := hK.preimage (singleton_injective (α := ι)).injOn
  have hne : ∀ σ ∈ K, σ ≠ ∅ := fun σ hσ => (K.isRelLowerSet_faces hσ).1.ne_empty
  have hmem : ∀ k σ, σ ∈ (insert ∅ hK.toFinset).filter (fun σ => σ.card = k) ↔
      (σ = ∅ ∨ σ ∈ K) ∧ σ.card = k := fun k σ => by
    rw [mem_filter, mem_insert, Set.Finite.mem_toFinset]
    rfl
  refine ⟨hV.toFinset, fun k => (insert ∅ hK.toFinset).filter fun σ => σ.card = k, ?_, fun v => ?_,
    fun k => ?_, hmem, fun k σ hσ v hv => ?_⟩
  · rw [faceCount_def, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ singleton_injective]
    congr 1
    ext σ
    simp only [Set.Finite.coe_toFinset, Set.mem_image, zero_add]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, card_singleton v⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨v, rfl⟩ := card_eq_one.1 h2
      exact ⟨v, h1, rfl⟩
  · rw [Set.Finite.mem_toFinset]
    rfl
  · cases k with
    | zero =>
      rw [augFaceCount_zero, card_eq_one]
      refine ⟨∅, ext fun σ => ?_⟩
      rw [hmem, mem_singleton, card_eq_zero]
      exact ⟨And.right, fun h => ⟨.inl h, h⟩⟩
    | succ k =>
      rw [augFaceCount_succ, faceCount_def, ← Set.ncard_coe_finset]
      congr 1
      ext σ
      rw [mem_coe, hmem]
      refine ⟨fun h => ⟨h.1.resolve_left ?_, h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩
      rintro rfl
      exact absurd h.2 (by simp)
  · rw [Set.Finite.mem_toFinset]
    rcases ((hmem k σ).1 hσ).1 with rfl | h
    · exact absurd hv (notMem_empty v)
    · exact (K.isRelLowerSet_faces h).2 (singleton_subset_iff.2 hv) (singleton_nonempty v)

/-- **Sperner's inequality** (G. M. Ziegler, *Lectures on Polytopes*, Lemma 8.29): in a finite
complex with `n` vertices the numbers of faces with `k` and `k + 1` vertices satisfy
`(k + 1) f̃_{k+1} ≤ (n - k) f̃_k`. -/
theorem succ_mul_augFaceCount_succ_le (hK : K.faces.Finite) (k : ℕ) :
    (k + 1) * K.augFaceCount (k + 1) ≤ (K.faceCount 0 - k) * K.augFaceCount k := by
  classical
  obtain ⟨V, 𝒜, h1, -, h3, h4, h5⟩ := exists_faceFamily hK
  rw [← h1, ← h3, ← h3]
  refine succ_mul_card_le_of_erase_mem (fun σ hσ => ⟨h5 _ σ hσ, ((h4 _ _).1 hσ).2⟩)
    (fun σ hσ => ⟨h5 _ σ hσ, ((h4 _ _).1 hσ).2⟩) fun σ hσ x hx => ?_
  obtain ⟨h6, h7⟩ := (h4 _ _).1 hσ
  refine (h4 _ _).2 ⟨?_, by rw [card_erase_of_mem hx, h7]; rfl⟩
  rcases h6 with rfl | h6
  · exact absurd hx (notMem_empty x)
  · exact (σ.erase x).eq_empty_or_nonempty.imp_right fun h =>
      (K.isRelLowerSet_faces h6).2 (erase_subset _ _) h

/-- A finite complex with `n` vertices has at most `binom n k` faces with `k` vertices. -/
theorem augFaceCount_le_choose (hK : K.faces.Finite) (k : ℕ) :
    K.augFaceCount k ≤ (K.faceCount 0).choose k := by
  classical
  obtain ⟨V, 𝒜, h1, -, h3, h4, h5⟩ := exists_faceFamily hK
  rw [← h1, ← h3, ← card_powersetCard]
  exact card_le_card fun σ hσ => mem_powersetCard.2 ⟨h5 _ σ hσ, ((h4 _ _).1 hσ).2⟩

/-- A finite complex with `n` vertices has `binom n k` faces with `k` vertices if and only if all
nonempty sets of `k` vertices are faces. -/
theorem augFaceCount_eq_choose_iff (hK : K.faces.Finite) (k : ℕ) :
    K.augFaceCount k = (K.faceCount 0).choose k ↔
      ∀ σ : Finset ι, σ.Nonempty → (∀ v ∈ σ, ({v} : Finset ι) ∈ K) → σ.card = k → σ ∈ K := by
  classical
  obtain ⟨V, 𝒜, h1, h2, h3, h4, h5⟩ := exists_faceFamily hK
  have hsub : 𝒜 k ⊆ powersetCard k V := fun σ hσ =>
    mem_powersetCard.2 ⟨h5 _ σ hσ, ((h4 _ _).1 hσ).2⟩
  rw [← h1, ← h3, ← card_powersetCard]
  constructor
  · intro h σ hne hσ hc
    have := (eq_of_subset_of_card_le hsub h.ge).ge
      (mem_powersetCard.2 ⟨fun v hv => (h2 v).2 (hσ v hv), hc⟩)
    exact ((h4 _ _).1 this).1.resolve_left hne.ne_empty
  · intro h
    refine congrArg card (hsub.antisymm fun σ hσ => ?_)
    obtain ⟨h6, h7⟩ := mem_powersetCard.1 hσ
    exact (h4 _ _).2 ⟨σ.eq_empty_or_nonempty.imp_right fun hne =>
      h σ hne (fun v hv => (h2 v).1 (h6 hv)) h7, h7⟩

/-- If all sets of `k` vertices are faces and there are at least `k` vertices, then all sets of
`j ≤ k` vertices are faces. -/
theorem augFaceCount_eq_choose_of_le (hK : K.faces.Finite) {j : ℕ} (hjk : j ≤ k)
    (hk : k ≤ K.faceCount 0) (h : K.augFaceCount k = (K.faceCount 0).choose k) :
    K.augFaceCount j = (K.faceCount 0).choose j := by
  classical
  obtain ⟨V, 𝒜, h1, h2, h3, h4, h5⟩ := exists_faceFamily hK
  rw [augFaceCount_eq_choose_iff hK] at h ⊢
  intro σ hne hσ hc
  obtain ⟨τ, h6, h7, h8⟩ := exists_subsuperset_card_eq
    (fun v hv => (h2 v).2 (hσ v hv) : σ ⊆ V) (hc.le.trans hjk) (hk.trans h1.ge)
  exact (K.isRelLowerSet_faces (h τ (hne.mono h6) (fun v hv => (h2 v).1 (h7 hv)) h8)).2 h6 hne

/-- **Equality in Sperner's inequality** (G. M. Ziegler, *Lectures on Polytopes*, Lemma 8.29). Let
`K` be a finite complex with `n` vertices that has a face with `k` vertices, `k < n`. Then
`(k + 1) f̃_{k+1} = (n - k) f̃_k` if and only if all sets of `k + 1` vertices are faces. -/
theorem succ_mul_augFaceCount_succ_eq_iff (hK : K.faces.Finite) (h0 : K.augFaceCount k ≠ 0)
    (hk : k < K.faceCount 0) :
    (k + 1) * K.augFaceCount (k + 1) = (K.faceCount 0 - k) * K.augFaceCount k ↔
      K.augFaceCount (k + 1) = (K.faceCount 0).choose (k + 1) := by
  classical
  constructor
  · obtain ⟨V, 𝒜, h1, -, h3, h4, h5⟩ := exists_faceFamily hK
    rw [← h1, ← h3, ← h3]
    intro h
    rw [← card_powersetCard]
    refine congrArg card (eq_powersetCard_of_succ_mul_card_eq (ℬ := 𝒜 k)
      (fun σ hσ => ⟨h5 _ σ hσ, ((h4 _ _).1 hσ).2⟩)
      (fun σ hσ => ⟨h5 _ σ hσ, ((h4 _ _).1 hσ).2⟩) (fun σ hσ x hx => ?_)
      (card_pos.1 (by rw [h3]; exact Nat.pos_of_ne_zero h0)) (h1 ▸ hk) h)
    obtain ⟨h6, h7⟩ := (h4 _ _).1 hσ
    refine (h4 _ _).2 ⟨?_, by rw [card_erase_of_mem hx, h7]; rfl⟩
    rcases h6 with rfl | h6
    · exact absurd hx (notMem_empty x)
    · exact (σ.erase x).eq_empty_or_nonempty.imp_right fun h =>
        (K.isRelLowerSet_faces h6).2 (erase_subset _ _) h
  · intro h
    rw [h, augFaceCount_eq_choose_of_le hK (Nat.le_succ k) hk h, mul_comm,
      Nat.choose_succ_right_eq, mul_comm]

/-! ### Complexes with many vertices -/

/-- The alternating sum `D k - D (k - 1) + D (k - 2) - ⋯` of a monotone sequence of nonnegative
integers lies between `0` and `D k`. -/
theorem alternating_sum_mem_Icc {D : ℕ → ℤ} {k : ℕ} (h0 : 0 ≤ D 0)
    (h : ∀ j < k, D j ≤ D (j + 1)) :
    ∑ i ∈ range (k + 1), (-1) ^ (k - i) * D i ∈ Set.Icc 0 (D k) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by omega)
    have h3 : ∑ i ∈ range (k + 1), (-1 : ℤ) ^ (k + 1 - i) * D i =
        -∑ i ∈ range (k + 1), (-1) ^ (k - i) * D i := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hi)), pow_succ]
      ring
    rw [sum_range_succ, h3, Nat.sub_self, pow_zero, one_mul]
    have := h k (Nat.lt_succ_self k)
    constructor <;> linarith

/-- The inequality for the number of vertices that is used in the comparison of consecutive terms of
the `h`-numbers. -/
private theorem mul_le_mul_of_many_vertices {n j : ℕ} (hkd : k ≤ d) (hj : j < k)
    (hn : (d * k : ℤ) ≤ n + (k - 1) ^ 2) :
    ((j + 1) * (d - j) : ℤ) ≤ (n - j) * (k - j) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 1 + t := ⟨k - (j + 1), by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = j + 1 + t + e := ⟨d - (j + 1 + t), by omega⟩
  push_cast at hn ⊢
  have h1 : ((j + t : ℤ) + (j + 1 + t) * (e + 1)) ≤ n := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℤ) ≤ t + 1)
  have h3 : (0 : ℤ) ≤ t * (j * e) := by positivity
  have h4 : (0 : ℤ) ≤ t * t * e := by positivity
  have h5 : (0 : ℤ) ≤ t * e := by positivity
  have h6 : (0 : ℤ) ≤ t * t := by positivity
  nlinarith

section Defect

variable (K) in
/-- The difference of the terms of the `h`-numbers of the complex of all sets of vertices and of
`K`. -/
private noncomputable def defect (d k j : ℕ) : ℤ :=
  (d - j).choose (k - j) * ((K.faceCount 0).choose j - K.augFaceCount j)

private theorem defect_zero : defect K d k 0 = 0 := by simp [defect]

private theorem defect_le (hK : K.faces.Finite) {j : ℕ} (hkd : k ≤ d) (hj : j < k)
    (hn : (d * k : ℤ) ≤ K.faceCount 0 + (k - 1) ^ 2) (hjn : j ≤ K.faceCount 0) :
    defect K d k j ≤ defect K d k (j + 1) ∧
      (defect K d k j = defect K d k (j + 1) →
        (j + 1) * K.augFaceCount (j + 1) = (K.faceCount 0 - j) * K.augFaceCount j) := by
  set n := K.faceCount 0 with hn'
  have h1 : ((j + 1) * K.augFaceCount (j + 1) : ℤ) ≤ (n - j) * K.augFaceCount j := by
    have := succ_mul_augFaceCount_succ_le hK j
    rw [← hn', ← Nat.cast_le (α := ℤ)] at this
    push_cast [Nat.cast_sub hjn] at this
    exact this
  have h2 : ((j + 1) * n.choose (j + 1) : ℤ) = (n - j) * n.choose j := by
    have := Nat.choose_succ_right_eq n j
    rw [← Nat.cast_inj (R := ℤ)] at this
    push_cast [Nat.cast_sub hjn] at this
    linarith
  have h3 : ((k - j) * (d - j).choose (k - j) : ℤ) =
      (d - j) * (d - (j + 1)).choose (k - (j + 1)) := by
    have := Nat.add_one_mul_choose_eq (d - (j + 1)) (k - (j + 1))
    rw [show d - (j + 1) + 1 = d - j by omega, show k - (j + 1) + 1 = k - j by omega,
      ← Nat.cast_inj (R := ℤ)] at this
    push_cast [Nat.cast_sub hj.le, Nat.cast_sub (hj.le.trans hkd)] at this
    linarith
  have h4 := mul_le_mul_of_many_vertices hkd hj hn
  have h5 : (0 : ℤ) < (d - (j + 1)).choose (k - (j + 1)) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h6 : (0 : ℤ) ≤ n.choose j - K.augFaceCount j := by
    have := augFaceCount_le_choose hK j
    rw [← hn'] at this
    exact sub_nonneg.2 (by exact_mod_cast this)
  have h7 : (0 : ℤ) < k - j := by
    have : (j : ℤ) < k := by exact_mod_cast hj
    linarith
  have h8 : (0 : ℤ) < (j + 1) * (k - j) := mul_pos (by positivity) h7
  set c : ℤ := (((d - (j + 1)).choose (k - (j + 1)) : ℕ) : ℤ) with hc
  set x : ℤ := n.choose j - K.augFaceCount j with hx
  set y : ℤ := n.choose (j + 1) - K.augFaceCount (j + 1) with hy
  have h9 : (j + 1) * (k - j) * defect K d k j = c * ((j + 1) * (d - j) * x) := by
    rw [defect, ← hn', ← hx]
    linear_combination (j + 1) * x * h3
  have h10 : (j + 1) * (k - j) * defect K d k (j + 1) = c * ((k - j) * ((j + 1) * y)) := by
    rw [defect, ← hn', ← hc, ← hy]
    ring
  have h11 : (n - j) * x ≤ (j + 1) * y := by
    rw [hx, hy, mul_sub, mul_sub, h2]
    linarith
  have h12 : ((j + 1) * (d - j) * x : ℤ) ≤ (k - j) * ((n - j) * x) := by
    have := mul_le_mul_of_nonneg_right h4 h6
    linarith
  have h13 : ((k - j) * ((n - j) * x) : ℤ) ≤ (k - j) * ((j + 1) * y) :=
    mul_le_mul_of_nonneg_left h11 h7.le
  refine ⟨le_of_mul_le_mul_left ?_ h8, fun h => ?_⟩
  · rw [h9, h10]
    exact mul_le_mul_of_nonneg_left (h12.trans h13) h5.le
  · have h14 := congrArg (((j + 1) * (k - j) : ℤ) * ·) h
    simp only [h9, h10] at h14
    have h15 := mul_left_cancel₀ h5.ne' h14
    have h16 := mul_left_cancel₀ h7.ne' (h13.antisymm (h15 ▸ h12))
    rw [hx, hy, mul_sub, mul_sub, h2] at h16
    rw [← Nat.cast_inj (R := ℤ)]
    push_cast [Nat.cast_sub hjn]
    linarith

private theorem hNumber_add_sum_defect (hkd : k ≤ d) (hdn : d < K.faceCount 0) :
    K.hNumber d k + ∑ j ∈ range (k + 1), (-1) ^ (k - j) * defect K d k j =
      (K.faceCount 0 - d + k - 1).choose k := by
  have h1 : ∀ j, (PreAbstractSimplicialComplex.simplex
      (univ : Finset (Fin (K.faceCount 0)))).augFaceCount j =
      (K.faceCount 0).choose j := by
    rintro (_ | j)
    · simp
    · rw [augFaceCount_succ, faceCount_simplex, card_univ, Fintype.card_fin]
  rw [← hNumber_eq_of_augFaceCount_eq hdn hkd fun j _ => h1 j, hNumber_eq_sum hkd,
    hNumber_eq_sum hkd, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [h1, defect]
  ring

end Defect

/-- The hypothesis on the number of vertices gives `d ≤ n`, and `d < n` for `k ≥ 2`. -/
private theorem lt_or_eq_of_many_vertices {n : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (hn : (d * k : ℤ) ≤ n + (k - 1) ^ 2) : d < n ∨ d = n ∧ k = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 1 + t := ⟨k - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = 1 + t + e := ⟨d - (1 + t), by omega⟩
  push_cast at hn
  have h1 : ((1 + t + e + (t + t * e) : ℕ) : ℤ) ≤ n := by push_cast; linarith
  have h2 : 1 + t + e + (t + t * e) ≤ n := by exact_mod_cast h1
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · omega
  · exact .inl (by omega)

/-- **The upper bound for the h-numbers of complexes with many vertices** (G. M. Ziegler, *Lectures
on Polytopes*, Lemma 8.30). Let `K` be a finite complex with `n` vertices. If `k ≤ d` and
`d k - (k - 1) ^ 2 ≤ n`, then `h_k ≤ binom (n - d + k - 1) k`, where the `h`-numbers are formed as
for a complex of dimension `d - 1`. -/
theorem hNumber_le_of_many_vertices (hK : K.faces.Finite) (hkd : k ≤ d)
    (hn : (d * k : ℤ) ≤ K.faceCount 0 + (k - 1) ^ 2) :
    K.hNumber d k ≤ (K.faceCount 0 - d + k - 1).choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases lt_or_eq_of_many_vertices hk hkd hn with h | ⟨h, rfl⟩
  · have h1 := (alternating_sum_mem_Icc (D := defect K d k) defect_zero.ge fun j hj =>
      (defect_le hK hkd hj hn (by omega)).1).1
    have h2 := hNumber_add_sum_defect hkd h
    linarith
  · rw [hNumber_one hkd, h]
    simp

/-- **Equality in the upper bound for complexes with many vertices** (G. M. Ziegler, *Lectures on
Polytopes*, Lemma 8.30). Let `K` be a finite complex with `n` vertices that has a face with `k - 1`
vertices. If `k ≤ d` and `d k - (k - 1) ^ 2 ≤ n`, then `h_k = binom (n - d + k - 1) k` if and only
if `K` has `binom n k` faces with `k` vertices. -/
theorem hNumber_eq_iff_of_many_vertices (hK : K.faces.Finite) (hkd : k ≤ d)
    (hn : (d * k : ℤ) ≤ K.faceCount 0 + (k - 1) ^ 2) (h0 : K.augFaceCount (k - 1) ≠ 0) :
    K.hNumber d k = (K.faceCount 0 - d + k - 1).choose k ↔
      K.augFaceCount k = (K.faceCount 0).choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases lt_or_eq_of_many_vertices hk hkd hn with h | ⟨h, rfl⟩
  · refine ⟨fun heq => ?_, fun heq => hNumber_eq_of_augFaceCount_eq h hkd fun j hj =>
      augFaceCount_eq_choose_of_le hK hj (by omega) heq⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hle : ∀ j < i + 1, defect K d (i + 1) j ≤ defect K d (i + 1) (j + 1) := fun j hj =>
      (defect_le hK hkd hj hn (by omega)).1
    have h2 := hNumber_add_sum_defect hkd h
    obtain ⟨h3, h4⟩ := alternating_sum_mem_Icc (k := i) (D := defect K d (i + 1)) defect_zero.ge
      fun j hj => hle j (by omega)
    have h5 : ∑ j ∈ range (i + 1), (-1 : ℤ) ^ (i + 1 - j) * defect K d (i + 1) j =
        -∑ j ∈ range (i + 1), (-1) ^ (i - j) * defect K d (i + 1) j := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hj)), pow_succ]
      ring
    rw [heq, sum_range_succ, h5, Nat.sub_self, pow_zero, one_mul] at h2
    have h6 := hle i (Nat.lt_succ_self i)
    exact (succ_mul_augFaceCount_succ_eq_iff hK h0 (by omega)).1
      ((defect_le hK hkd (Nat.lt_succ_self i) hn (by omega)).2 (by linarith))
  · rw [hNumber_one hkd, h]
    simp

/-- **The upper bound theorem for complexes with many vertices** (G. M. Ziegler, *Lectures on
Polytopes*, Corollary 8.31). Let `K` be a finite complex with `n` vertices, and let `d < n` be such
that `h_{d-i} = h_i` for all `i ≤ d`. If `d m - (m - 1) ^ 2 ≤ n` for `m = ⌊d / 2⌋`, then `K` has at
most as many faces with `j` vertices as the cyclic polytope of dimension `d` with `n` vertices. -/
theorem augFaceCount_le_of_many_vertices (hK : K.faces.Finite)
    (hsymm : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i)
    (hn : (d * (d / 2 : ℕ) : ℤ) ≤ K.faceCount 0 + ((d / 2 : ℕ) - 1) ^ 2) {j : ℕ} (hj : j ≤ d) :
    K.augFaceCount j ≤ cyclicFaceNumber (K.faceCount 0) d j := by
  refine augFaceCount_le_cyclicFaceNumber hsymm (fun i hi => ?_) hj
  refine hNumber_le_of_many_vertices hK (by omega) ?_
  obtain ⟨t, ht⟩ : ∃ t, d / 2 = i + t := ⟨d / 2 - i, by omega⟩
  have h1 : (2 * (i + t) : ℤ) ≤ d := by
    have : 2 * (i + t) ≤ d := by omega
    exact_mod_cast this
  rw [ht] at hn
  push_cast at hn
  have h2 := mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg t)
  have h3 : (0 : ℤ) ≤ t * t := by positivity
  nlinarith

end Complexes

end TopComb.FaceNumbers
