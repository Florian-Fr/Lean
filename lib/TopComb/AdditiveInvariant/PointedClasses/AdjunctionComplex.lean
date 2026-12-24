module

public import TopComb.GCW.Adjunction
public import TopComb.GCW.Colimit
public import TopComb.GCW.Cylinder

/-!
# Adjunction spaces of `G`-complexes along cellular maps

Let `(B, A)` be a relative `G`-complex, `(Y, D)` a relative `G`-complex and `f : A → Y` a
`G`-map which is cellular in the following sense: the points of `A` on the boundary of an `n`-cell
of `(B, A)` are mapped into the `(n - 1)`-skeleton of `Y`. Then the adjunction space `Y ∪_f B` is a
relative `G`-complex with base `D`; its skeleta are the unions of the images of the skeleta of `Y`
and of `B ∖ A` (`TopComb.AdjunctionSpace.relGCWComplex`; T. tom Dieck, *Transformation Groups*,
II (1.10), (1.11)).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.AdjunctionSpace

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B Y : Type u} [TopologicalSpace B]
  [TopologicalSpace Y] [MulAction G B] [MulAction G Y] {A : Set B} {f : A → Y} {D : Set Y}

/-- The skeleta of the adjunction space. -/
def skelLT (KB : RelGCWComplex G (univ : Set B) A) (KY : RelGCWComplex G (univ : Set Y) D)
    (f : A → Y) (n : ℕ) : Set (AdjunctionSpace A f) :=
  inr '' KY.skeletonLT n ∪ inl '' (KB.skeletonLT n \ A)

variable {KB : RelGCWComplex G (univ : Set B) A} {KY : RelGCWComplex G (univ : Set Y) D}

theorem inr_mem_skelLT_iff {n : ℕ} {y : Y} :
    (inr y : AdjunctionSpace A f) ∈ skelLT KB KY f n ↔ y ∈ KY.skeletonLT n := by
  refine ⟨?_, fun h ↦ .inl ⟨y, h, rfl⟩⟩
  rintro (⟨y', h, he⟩ | ⟨b, h, he⟩)
  · rwa [← inr_injective he]
  · exact absurd he (inl_ne_inr h.2 y)

theorem inl_mem_skelLT_iff {n : ℕ} {b : B} (hb : b ∉ A) :
    (inl b : AdjunctionSpace A f) ∈ skelLT KB KY f n ↔ b ∈ KB.skeletonLT n := by
  refine ⟨?_, fun h ↦ .inr ⟨b, ⟨h, hb⟩, rfl⟩⟩
  rintro (⟨y', h, he⟩ | ⟨b', h, he⟩)
  · exact absurd he.symm (inl_ne_inr hb y')
  · rw [(inl_eq_inl_iff (f := f) h.2).1 he] at h
    exact h.1

theorem skelLT_mono : Monotone (skelLT KB KY f) := fun _ _ h ↦
  union_subset_union (image_mono (KY.skeletonLT_mono h))
    (image_mono (sdiff_subset_sdiff_left (KB.skeletonLT_mono h)))

/-- A set is closed if its trace on `Y` and its preimages in the skeleta of `B` are closed. -/
theorem isClosed_inl_inter {n : ℕ} {S : Set (AdjunctionSpace A f)} (hf : Continuous f)
    (hr : IsClosed (inr ⁻¹' S : Set Y)) (hS : IsClosed (S ∩ skelLT KB KY f n)) :
    IsClosed (inl ⁻¹' S ∩ KB.skeletonLT n) := by
  have hA : IsClosed ((inl ⁻¹' S : Set B) ∩ A) := by
    have h1 : (inl ⁻¹' S : Set B) ∩ A = Subtype.val '' (f ⁻¹' (inr ⁻¹' S)) := by
      ext b
      constructor
      · rintro ⟨h, hb⟩
        refine ⟨⟨b, hb⟩, ?_, rfl⟩
        change inr (f ⟨b, hb⟩) ∈ S
        rwa [← inl_eq_inr_of_mem hb]
      · rintro ⟨a, h, rfl⟩
        refine ⟨?_, a.2⟩
        change inl (a : B) ∈ S
        rw [inl_coe]
        exact h
    rw [h1]
    exact KB.isClosed_base.isClosedMap_subtype_val _ (hr.preimage hf)
  have h2 : (inl ⁻¹' S : Set B) ∩ KB.skeletonLT n =
      ((inl ⁻¹' S : Set B) ∩ A) ∪ (inl ⁻¹' (S ∩ skelLT KB KY f n) ∩ KB.skeletonLT n) := by
    ext b
    by_cases hb : b ∈ A
    · have := KB.base_subset_skeletonLT n hb
      simp only [mem_inter_iff, mem_union, mem_preimage, hb, this, and_true]
      exact ⟨.inl, fun h ↦ h.elim id And.left⟩
    · simp only [mem_inter_iff, mem_union, mem_preimage, hb, and_false, false_or,
        inl_mem_skelLT_iff hb]
      tauto
  rw [h2]
  exact hA.union ((hS.preimage continuous_inl).inter (KB.isClosed_skeletonLT n))

variable (h : IsEquivariantGluing G A f) (hf : Continuous f)
  (cB : ∀ n, GCellAttachment.{u, v, u} G (KB.skeletonLT n) (KB.skeletonLT (n + 1)) n)
  (hcell : ∀ n j (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 →
    ∀ hx : (cB n).charMap j x ∈ A, f ⟨_, hx⟩ ∈ KY.skeletonLT n)

include hcell in
/-- The boundary of an `n`-cell of `(B, A)` lies in the `(n - 1)`-skeleton. -/
theorem inl_charMap_mem {n : ℕ} (j : (cB n).ι) (x : CubeDisk n)
    (hx : ‖(x : Fin n → ℝ)‖ = 1) :
    (inl ((cB n).charMap j x) : AdjunctionSpace A f) ∈ skelLT KB KY f n := by
  by_cases hA : (cB n).charMap j x ∈ A
  · rw [inl_eq_inr_of_mem hA]
    exact inr_mem_skelLT_iff.2 (hcell n j x hx hA)
  · exact (inl_mem_skelLT_iff hA).2 ((cB n).charMap_mem_base j x hx)

theorem charMap_notMem {n : ℕ} (j : (cB n).ι) (x : CubeDisk n) (hx : ‖(x : Fin n → ℝ)‖ < 1) :
    (cB n).charMap j x ∉ A := fun hA ↦
  (cB n).charMap_notMem_base j x hx (KB.base_subset_skeletonLT n hA)

include hf hcell in
/-- The cells of the adjunction space: those of `Y` and those of `(B, A)`. -/
def cellAttachment (n : ℕ) :
    letI := mulAction h
    GCellAttachment.{u, v, u} G (skelLT KB KY f n) (skelLT KB KY f (n + 1)) n :=
  letI := mulAction h
  { ι := (KY.cells n).ι ⊕ (cB n).ι
    isotropy := Sum.elim (KY.cells n).isotropy (cB n).isotropy
    isClosed_isotropy := by
      rintro (j | j)
      exacts [(KY.cells n).isClosed_isotropy j, (cB n).isClosed_isotropy j]
    charMap := Sum.elim (fun j ↦ (⟨inr, continuous_inr⟩ : C(Y, _)).comp ((KY.cells n).charMap j))
      fun j ↦ (⟨inl, continuous_inl⟩ : C(B, _)).comp ((cB n).charMap j)
    smul_charMap := by
      rintro (j | j) g hg x
      · exact congrArg inr ((KY.cells n).smul_charMap j g hg x)
      · exact congrArg inl ((cB n).smul_charMap j g hg x)
    subset := skelLT_mono n.le_succ
    smul_mem_base := by
      rintro g _ (⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact .inl ⟨g • y, KY.smul_mem_skeletonLT g hy, rfl⟩
      · refine .inr ⟨g • b, ⟨KB.smul_mem_skeletonLT g hb.1, fun hA ↦ hb.2 ?_⟩, rfl⟩
        have := h.smul_mem g⁻¹ _ hA
        rwa [inv_smul_smul] at this
    smul_charMap_mem := by
      rintro (j | j) g x
      · exact .inl ⟨_, (KY.cells n).smul_charMap_mem j g x, rfl⟩
      · by_cases hx : ‖(x : Fin n → ℝ)‖ = 1
        · obtain ⟨y, hy, he⟩ | ⟨b, hb, he⟩ := inl_charMap_mem cB hcell j x hx
          · refine skelLT_mono n.le_succ (.inl ⟨g • y, KY.smul_mem_skeletonLT g hy, ?_⟩)
            exact congrArg (g • ·) he
          · refine skelLT_mono n.le_succ (.inr ⟨g • b, ⟨KB.smul_mem_skeletonLT g hb.1,
              fun hA ↦ hb.2 ?_⟩, congrArg (g • ·) he⟩)
            have := h.smul_mem g⁻¹ _ hA
            rwa [inv_smul_smul] at this
        · have hx' := (CubeDisk.norm_lt_one_or_eq_one x).resolve_right hx
          refine .inr ⟨g • (cB n).charMap j x, ⟨(cB n).smul_charMap_mem j g x, fun hA ↦ ?_⟩, rfl⟩
          have := h.smul_mem g⁻¹ _ hA
          rw [inv_smul_smul] at this
          exact charMap_notMem cB j x hx' this
    charMap_mem_base := by
      rintro (j | j) x hx
      · exact .inl ⟨_, (KY.cells n).charMap_mem_base j x hx, rfl⟩
      · exact inl_charMap_mem cB hcell j x hx
    charMap_notMem_base := by
      rintro (j | j) x hx
      · exact inr_mem_skelLT_iff.not.2 ((KY.cells n).charMap_notMem_base j x hx)
      · exact (inl_mem_skelLT_iff (charMap_notMem cB j x hx)).not.2
          ((cB n).charMap_notMem_base j x hx)
    injective := by
      have hn : ∀ (j : (cB n).ι) (x : CubeDisk n) (_ : ‖(x : Fin n → ℝ)‖ < 1) (g : G),
          g • (cB n).charMap j x ∉ A := fun j x hx g hA ↦ by
        have := h.smul_mem g⁻¹ _ hA
        rw [inv_smul_smul] at this
        exact charMap_notMem cB j x hx this
      rintro (j | j) (j' | j') g g' x x' hx hx' he
      · obtain ⟨rfl, h2, h3⟩ := (KY.cells n).injective hx hx' (inr_injective he)
        exact ⟨rfl, h2, h3⟩
      · exact absurd he.symm (inl_ne_inr (hn j' x' hx' g') _)
      · exact absurd he (inl_ne_inr (hn j x hx g) _)
      · obtain ⟨rfl, h2, h3⟩ := (cB n).injective hx hx'
          ((inl_eq_inl_iff (f := f) (hn j x hx g)).1 he)
        exact ⟨rfl, h2, h3⟩
    exists_eq := by
      rintro _ (⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩) hz
      · obtain ⟨j, g, x, hx, he⟩ := (KY.cells n).exists_eq y hy
          fun hy' ↦ hz (inr_mem_skelLT_iff.2 hy')
        exact ⟨.inl j, g, x, hx, congrArg inr he⟩
      · obtain ⟨j, g, x, hx, he⟩ := (cB n).exists_eq b hb.1
          fun hb' ↦ hz ((inl_mem_skelLT_iff hb.2).2 hb')
        exact ⟨.inr j, g, x, hx, congrArg inl he⟩
    isClosed_of := fun S hS hSA hSc ↦ by
      have hr : IsClosed (inr ⁻¹' S : Set Y) := by
        refine (KY.cells n).isClosed_of _ (fun y hy ↦ inr_mem_skelLT_iff.1 (hS hy)) ?_
          fun j ↦ hSc (.inl j)
        have : (inr ⁻¹' S : Set Y) ∩ KY.skeletonLT n = inr ⁻¹' (S ∩ skelLT KB KY f n) := by
          ext y
          simp only [mem_inter_iff, mem_preimage, inr_mem_skelLT_iff]
        rw [this]
        exact hSA.preimage continuous_inr
      refine isClosed_iff.2 ⟨(cB n).isClosed_of _ (fun b hb ↦ ?_)
        (isClosed_inl_inter hf hr hSA) fun j ↦ hSc (.inr j), hr⟩
      by_cases hA : b ∈ A
      · exact KB.base_subset_skeletonLT _ hA
      · exact (inl_mem_skelLT_iff hA).1 (hS hb) }

include hf hcell in
/-- **The adjunction space of `G`-complexes along a cellular map** is a `G`-complex. -/
def relGCWComplex :
    letI := mulAction h
    RelGCWComplex G (univ : Set (AdjunctionSpace A f)) (inr '' D) :=
  letI := mulAction h
  { skeletonLT := skelLT KB KY f
    skeletonLT_zero := by
      rw [skelLT, KY.skeletonLT_zero, KB.skeletonLT_zero, sdiff_self]
      simp
    isGCellAttachment := fun n ↦ ⟨cellAttachment h hf cB hcell n⟩
    isClosed_base := (isClosedEmbedding_inr KB.isClosed_base hf).isClosedMap _ KY.isClosed_base
    iUnion_skeletonLT := by
      refine eq_univ_of_forall fun z ↦ ?_
      rcases inl_or_inr z with ⟨b, rfl⟩ | ⟨y, rfl⟩
      · by_cases hA : b ∈ A
        · rw [inl_eq_inr_of_mem hA]
          obtain ⟨n, hn⟩ := mem_iUnion.1 (KY.iUnion_skeletonLT.symm.subset (mem_univ (f ⟨b, hA⟩)))
          exact mem_iUnion.2 ⟨n, inr_mem_skelLT_iff.2 hn⟩
        · obtain ⟨n, hn⟩ := mem_iUnion.1 (KB.iUnion_skeletonLT.symm.subset (mem_univ b))
          exact mem_iUnion.2 ⟨n, (inl_mem_skelLT_iff hA).2 hn⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.1 (KY.iUnion_skeletonLT.symm.subset (mem_univ y))
        exact mem_iUnion.2 ⟨n, inr_mem_skelLT_iff.2 hn⟩
    isClosed_of_inter := fun S _ hS ↦ by
      have hr : IsClosed (inr ⁻¹' S : Set Y) := by
        refine KY.isClosed_of_inter _ (subset_univ _) fun n ↦ ?_
        have : (inr ⁻¹' S : Set Y) ∩ KY.skeletonLT n = inr ⁻¹' (S ∩ skelLT KB KY f n) := by
          ext y
          simp only [mem_inter_iff, mem_preimage, inr_mem_skelLT_iff]
        rw [this]
        exact (hS n).preimage continuous_inr
      exact isClosed_iff.2 ⟨KB.isClosed_of_inter _ (subset_univ _)
        fun n ↦ isClosed_inl_inter hf hr (hS n), hr⟩ }

/-- If the two complexes are finite-dimensional, so is the adjunction space. -/
theorem relGCWComplex_skeletonLT_eq_univ {n : ℕ} (hB : KB.skeletonLT n = univ)
    (hY : KY.skeletonLT n = univ) :
    letI := mulAction h
    (relGCWComplex h hf cB hcell).skeletonLT n = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  rcases inl_or_inr z with ⟨b, rfl⟩ | ⟨y, rfl⟩
  · by_cases hA : b ∈ A
    · rw [inl_eq_inr_of_mem hA]
      exact inr_mem_skelLT_iff.2 (hY.symm.subset (mem_univ _))
    · exact (inl_mem_skelLT_iff hA).2 (hB.symm.subset (mem_univ _))
  · exact inr_mem_skelLT_iff.2 (hY.symm.subset (mem_univ _))

end TopComb.AdjunctionSpace
