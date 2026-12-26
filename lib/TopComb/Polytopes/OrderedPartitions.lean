module

public import TopComb.Polytopes.Permutohedron

/-!
# Ordered set partitions and the faces of the permutohedron

An ordered partition of `{0, …, n - 1}` is given by a total preorder `r`: the blocks are the classes
of `r`, in the order of `r`. `OrderedPartition n` is the poset of these preorders by inclusion of
relations; a larger relation has fewer blocks.

* `TopComb.Polytopes.chainOrderedPartition`: ordered partitions are the chains of proper nonempty
  subsets, by the partial unions of the blocks.
* `TopComb.Polytopes.orderedPartitionFaceOrderIso`: **the poset of the nonempty faces of the
  permutohedron is the poset of the ordered partitions**.
* `TopComb.Polytopes.permPoint_mem_orderedPartitionFace_iff`: the vertices of the face of `r` are the
  points of the permutations `σ` that refine `r`.
* `TopComb.Polytopes.affineDim_orderedPartitionFace`: the face of an ordered partition with `k`
  blocks has the dimension `n - k`.
-/

@[expose] public section

open Set Convex TopComb.Coxeter

namespace TopComb.Polytopes

variable {n : ℕ}

/-- The **ordered partitions** of `{0, …, n - 1}`, as total preorders: `r i j` means that the block of
`i` is the block of `j` or comes before it. -/
abbrev OrderedPartition (n : ℕ) : Type :=
  {r : Fin n → Fin n → Prop // (∀ i j, r i j ∨ r j i) ∧ ∀ i j k, r i j → r j k → r i k}

namespace OrderedPartition

/-- The ordered partition with the blocks `b ⁻¹ {0}, b ⁻¹ {1}, …`. -/
def ofMap (b : Fin n → ℕ) : OrderedPartition n :=
  ⟨fun i j => b i ≤ b j, fun i j => le_total (b i) (b j), fun _ _ _ h h' => h.trans h'⟩

open Classical in
/-- The proper nonempty unions of initial blocks. -/
noncomputable def initialUnions (r : OrderedPartition n) : Finset (ProperSubset n) :=
  Finset.univ.filter fun A => ∀ i j, r.1 i j → j ∈ A.1 → i ∈ A.1

theorem mem_initialUnions {r : OrderedPartition n} {A : ProperSubset n} :
    A ∈ r.initialUnions ↔ ∀ i j, r.1 i j → j ∈ A.1 → i ∈ A.1 := by
  simp [initialUnions]

theorem isChain_initialUnions (r : OrderedPartition n) :
    IsChain (· ≤ ·) (r.initialUnions : Set (ProperSubset n)) := by
  intro A hA B hB _
  have hA' := mem_initialUnions.1 (Finset.mem_coe.1 hA)
  have hB' := mem_initialUnions.1 (Finset.mem_coe.1 hB)
  by_contra! hcon
  obtain ⟨a, ha, haB⟩ := Finset.not_subset.1 hcon.1
  obtain ⟨b, hb, hbA⟩ := Finset.not_subset.1 hcon.2
  rcases r.2.1 a b with h | h
  · exact haB (hB' a b h hb)
  · exact hbA (hA' b a h ha)

/-- The ordered partition of a chain of subsets: `i` is not after `j` if every member of the chain with
the element `j` has the element `i`. -/
def ofChain (C : Finset (ProperSubset n)) (hC : IsChain (· ≤ ·) (C : Set (ProperSubset n))) :
    OrderedPartition n := by
  refine ⟨fun i j => ∀ A ∈ C, j ∈ A.1 → i ∈ A.1, fun i j => ?_, fun i j k h h' A hA hk =>
    h A hA (h' A hA hk)⟩
  by_contra! hcon
  obtain ⟨⟨A, hA, hjA, hiA⟩, B, hB, hiB, hjB⟩ := hcon
  rcases hC.total hA hB with h | h
  · exact hjB (h hjA)
  · exact hiA (h hiB)

theorem ofChain_initialUnions (r : OrderedPartition n) :
    ofChain r.initialUnions r.isChain_initialUnions = r := by
  classical
  refine Subtype.ext (funext fun i => funext fun j => propext ⟨fun h => ?_, fun h A hA hj =>
    mem_initialUnions.1 hA i j h hj⟩)
  by_contra hij
  let A : Finset (Fin n) := Finset.univ.filter fun k => r.1 k j
  have hjA : j ∈ A := by simpa [A] using r.2.1 j j
  have hiA : i ∉ A := by simpa [A] using hij
  refine hiA (h ⟨A, Finset.ne_empty_of_mem hjA, fun h => hiA (h ▸ Finset.mem_univ i)⟩
    (mem_initialUnions.2 fun k l hkl hl => ?_) hjA)
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact r.2.2 k l j hkl hl

theorem initialUnions_ofChain (C : Finset (ProperSubset n))
    (hC : IsChain (· ≤ ·) (C : Set (ProperSubset n))) : (ofChain C hC).initialUnions = C := by
  classical
  refine Finset.Subset.antisymm (fun A hA => ?_) fun A hA =>
    mem_initialUnions.2 fun i j h hj => h A hA hj
  rw [mem_initialUnions] at hA
  -- for `b ∉ A` there is a member of `C` that contains `A` and not `b`
  have hstep : ∀ b ∉ A.1, ∃ B ∈ C, A.1 ⊆ B.1 ∧ b ∉ B.1 := by
    intro b hb
    have hex : ∀ a ∈ A.1, ∃ B ∈ C, a ∈ B.1 ∧ b ∉ B.1 := by
      intro a ha
      by_contra! hcon
      exact hb (hA b a hcon ha)
    obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.2 A.2.1
    obtain ⟨B₀, hB₀, -, hbB₀⟩ := hex a₀ ha₀
    obtain ⟨B, hB, hmax⟩ := (C.filter fun B => b ∉ B.1).exists_max_image (fun B => B.1.card)
      ⟨B₀, Finset.mem_filter.2 ⟨hB₀, hbB₀⟩⟩
    obtain ⟨hB, hbB⟩ := Finset.mem_filter.1 hB
    refine ⟨B, hB, fun a ha => ?_, hbB⟩
    obtain ⟨D, hD, haD, hbD⟩ := hex a ha
    rcases hC.total hD hB with h | h
    · exact h haD
    · rw [Finset.eq_of_subset_of_card_le h (hmax D (Finset.mem_filter.2 ⟨hD, hbD⟩))]
      exact haD
  obtain ⟨b₀, hb₀⟩ : ∃ b, b ∉ A.1 := by
    by_contra! hcon
    exact A.2.2 (Finset.eq_univ_iff_forall.2 hcon)
  obtain ⟨B₀, hB₀, hAB₀, -⟩ := hstep b₀ hb₀
  obtain ⟨B, hB, hmin⟩ := (C.filter fun B => A.1 ⊆ B.1).exists_min_image (fun B => B.1.card)
    ⟨B₀, Finset.mem_filter.2 ⟨hB₀, hAB₀⟩⟩
  obtain ⟨hB, hAB⟩ := Finset.mem_filter.1 hB
  have hBA : B.1 ⊆ A.1 := by
    intro b hb
    by_contra hbA
    obtain ⟨D, hD, hAD, hbD⟩ := hstep b hbA
    rcases hC.total hB hD with h | h
    · exact hbD (h hb)
    · exact hbD (Finset.eq_of_subset_of_card_le h (hmin D (Finset.mem_filter.2 ⟨hD, hAD⟩)) ▸ hb)
  have hBA' : B = A := Subtype.ext (Finset.Subset.antisymm hBA hAB)
  exact hBA' ▸ hB

end OrderedPartition

open OrderedPartition

/-- **Ordered partitions are chains of proper nonempty subsets**, by the unions of the initial
blocks. -/
noncomputable def chainOrderedPartition (n : ℕ) :
    OrderedPartition n ≃o
      ({C : Finset (ProperSubset n) | IsChain (· ≤ ·) (C : Set (ProperSubset n))} :
        Set (Finset (ProperSubset n)))ᵒᵈ where
  toFun r := OrderDual.toDual ⟨r.initialUnions, r.isChain_initialUnions⟩
  invFun C := ofChain (OrderDual.ofDual C).1 (OrderDual.ofDual C).2
  left_inv := ofChain_initialUnions
  right_inv C := Subtype.ext (initialUnions_ofChain (OrderDual.ofDual C).1 (OrderDual.ofDual C).2)
  map_rel_iff' {r s} := by
    refine ⟨fun h => ?_, fun h A hA => mem_initialUnions.2 fun i j hij =>
      mem_initialUnions.1 hA i j (h i j hij)⟩
    rw [← ofChain_initialUnions r, ← ofChain_initialUnions s]
    exact fun i j hij A hA => hij A (h hA)

/-- **The poset of the nonempty faces of the permutohedron is the poset of the ordered partitions** of
`{0, …, n - 1}`. -/
noncomputable def orderedPartitionFaceOrderIso (n : ℕ) :
    OrderedPartition n ≃o
      {F : Set (Fin n → ℝ) // F ∈ PaperLib.polytopeFaces (permutohedron n)} :=
  (chainOrderedPartition n).trans (tightSystem_permutohedron n).orderIso

/-- **The vertices of the face of an ordered partition** `r` are the points of the permutations that
refine `r`: if the block of `i` is before the block of `j`, then `σ i < σ j`. -/
theorem permPoint_mem_orderedPartitionFace_iff (r : OrderedPartition n) (σ : Equiv.Perm (Fin n)) :
    permPoint σ ∈ (orderedPartitionFaceOrderIso n r).1 ↔ ∀ i j, ¬r.1 j i → σ i < σ j := by
  classical
  have hface : (orderedPartitionFaceOrderIso n r).1 = tightFace (permutohedron n)
      (fun A : ProperSubset n => permSum A.1) (fun A => permBound A.1) r.initialUnions := rfl
  have h1 : permPoint σ ∈ (orderedPartitionFaceOrderIso n r).1 ↔
      ∀ A ∈ r.initialUnions, ∀ a, a ∈ A.1 ↔ (σ a : ℕ) < A.1.card := by
    rw [hface]
    refine ⟨fun h A hA => (permBound_le σ A.1).2.1 ((permSum_apply _ _).symm.trans (h.2 A hA)),
      fun h => ⟨permPoint_mem σ, fun A hA =>
        (permSum_apply _ _).trans ((permBound_le σ A.1).2.2 (h A hA))⟩⟩
  rw [h1]
  constructor
  · intro h i j hij
    have h2 : ∃ A ∈ r.initialUnions, i ∈ A.1 ∧ j ∉ A.1 := by
      by_contra! hcon
      have h3 : (ofChain r.initialUnions r.isChain_initialUnions).1 j i := hcon
      rw [ofChain_initialUnions] at h3
      exact hij h3
    obtain ⟨A, hA, hi, hj⟩ := h2
    have h3 := (h A hA i).1 hi
    have h4 := (h A hA j).not.1 hj
    exact Fin.lt_def.2 (by omega)
  · intro h A hA
    have hlt : ∀ i ∈ A.1, ∀ j ∉ A.1, σ i < σ j := fun i hi j hj =>
      h i j fun hji => hj (mem_initialUnions.1 hA j i hji hi)
    have hcard : (A.1.map σ.toEmbedding).card = A.1.card := Finset.card_map _
    intro a
    constructor
    · intro ha
      have hsub : Finset.Iic (σ a) ⊆ A.1.map σ.toEmbedding := by
        intro k hk
        rw [Finset.mem_map]
        refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
        by_contra hk'
        have h2 := hlt a ha _ hk'
        rw [σ.apply_symm_apply] at h2
        exact (Finset.mem_Iic.1 hk).not_gt h2
      have h2 := Finset.card_le_card hsub
      rw [Fin.card_Iic, hcard] at h2
      omega
    · intro ha
      by_contra haA
      have hsub : A.1.map σ.toEmbedding ⊆ Finset.Iio (σ a) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
        exact Finset.mem_Iio.2 (hlt i hi a haA)
      have h2 := Finset.card_le_card hsub
      rw [Fin.card_Iio, hcard] at h2
      omega

/-- **The dimension of the face of an ordered partition** with the `k + 1` blocks
`b ⁻¹ {0}, …, b ⁻¹ {k}` is `n - (k + 1)`. -/
theorem affineDim_orderedPartitionFace {k : ℕ} (b : Fin n → Fin (k + 1))
    (hb : Function.Surjective b) :
    affineDim (orderedPartitionFaceOrderIso n (ofMap fun i => (b i : ℕ))).1 + (k + 1) = n := by
  classical
  set r := ofMap fun i => (b i : ℕ) with hr
  have hrel : ∀ i j, r.1 i j ↔ b i ≤ b j := fun i j => Iff.rfl
  let A : Fin k → ProperSubset n := fun m => ⟨Finset.univ.filter fun i => b i ≤ m.castSucc, by
      obtain ⟨i, hi⟩ := hb 0
      exact Finset.ne_empty_of_mem (a := i) (by simp [hi]), fun h => by
      obtain ⟨i, hi⟩ := hb (Fin.last k)
      have h1 : i ∈ Finset.univ.filter fun i => b i ≤ m.castSucc := h ▸ Finset.mem_univ i
      rw [Finset.mem_filter, hi] at h1
      exact (Fin.castSucc_lt_last m).not_ge h1.2⟩
  have hA : ∀ m i, i ∈ (A m).1 ↔ b i ≤ m.castSucc := fun m i => by simp [A]
  have hinj : Function.Injective A := by
    intro m m' h
    have h1 : ∀ i, b i ≤ m.castSucc ↔ b i ≤ m'.castSucc := fun i => by rw [← hA, ← hA, h]
    obtain ⟨i, hi⟩ := hb m.castSucc
    obtain ⟨i', hi'⟩ := hb m'.castSucc
    have h2 := (h1 i).1 hi.le
    have h3 := (h1 i').2 hi'.le
    rw [hi, Fin.castSucc_le_castSucc_iff] at h2
    rw [hi', Fin.castSucc_le_castSucc_iff] at h3
    exact le_antisymm h2 h3
  have himg : r.initialUnions = Finset.univ.image A := by
    ext B
    rw [mem_initialUnions, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨i, hi, hmax⟩ := B.1.exists_max_image b (Finset.nonempty_iff_ne_empty.2 B.2.1)
      have hiB : ∀ j, j ∈ B.1 ↔ b j ≤ b i := fun j => ⟨hmax j, fun hj => h j i hj hi⟩
      have hlast : b i ≠ Fin.last k := fun h' => B.2.2 (Finset.eq_univ_iff_forall.2 fun j =>
        (hiB j).2 (h' ▸ Fin.le_last _))
      refine ⟨(b i).castPred hlast, Finset.mem_univ _, Subtype.ext (Finset.ext fun j => ?_)⟩
      rw [hA, Fin.castSucc_castPred, hiB]
    · rintro ⟨m, -, rfl⟩ i j hij hj
      rw [hA] at hj ⊢
      exact ((hrel i j).1 hij).trans hj
  have h1 := affineDim_tightFace_permutohedron r.isChain_initialUnions
  have h2 : r.initialUnions.card = k := by
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h3 : 0 < n := (hb 0).choose.pos
  change affineDim (tightFace (permutohedron n) (fun A : ProperSubset n => permSum A.1)
    (fun A => permBound A.1) r.initialUnions) + (k + 1) = n
  omega

end TopComb.Polytopes
