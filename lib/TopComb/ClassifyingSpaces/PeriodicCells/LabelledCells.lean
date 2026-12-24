module

public import TopComb.GCW.ClassicalCW
public import TopComb.GCW.OrbitChart

/-!
# Cell attachments with cells labelled by the group

Let the finite discrete group `G` act on `X` and let `B` arise from `A` by attaching equivariant
cells. Suppose that `B ∖ A` is covered by closed sets `F_g`, `g ∈ G`, of `X`, that are disjoint on
`B ∖ A`, permuted by the action, `g F_h ⊆ F_{gh}`, and such that `F_1 ∩ (B ∖ A)` is connected
(`TopComb.CellSectors`). Then in every presentation of `B` as obtained from `A` by attaching cells
the ordinary cells correspond to the elements of `G`: there is one ordinary cell in each `F_g`
(`TopComb.CellSectors.exists_label`). So the statement holds for a presentation that has been chosen
from the mere existence of one, as in `TopComb.RelGCWComplex.cells`.
-/

@[expose] public section

noncomputable section

open Metric Set Topology

namespace TopComb

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable (G) in
/-- Closed sets `F_g`, `g ∈ G`, that cover `B ∖ A` and are disjoint there, are permuted by the
action of `G`, and for which `F_1 ∩ (B ∖ A)` is connected. -/
structure CellSectors (A B : Set X) where
  /-- The set `F_g`. -/
  sector : G → Set X
  isClosed_sector : ∀ g, IsClosed (sector g)
  exists_mem : ∀ x ∈ B \ A, ∃ g, x ∈ sector g
  eq_of_mem : ∀ x ∈ B \ A, ∀ g h, x ∈ sector g → x ∈ sector h → g = h
  smul_mem : ∀ g h x, x ∈ sector h → g • x ∈ sector (g * h)
  isPreconnected : IsPreconnected (sector 1 ∩ (B \ A))
  nonempty : (sector 1 ∩ (B \ A)).Nonempty

namespace CellSectors

variable {A B : Set X} (F : CellSectors G A B)

/-- The label of a point of `B ∖ A`. -/
def label (x : ↥(B \ A)) : G := (F.exists_mem x.1 x.2).choose

theorem mem_sector_label (x : ↥(B \ A)) : x.1 ∈ F.sector (F.label x) :=
  (F.exists_mem x.1 x.2).choose_spec

theorem label_eq {x : ↥(B \ A)} {g : G} (h : x.1 ∈ F.sector g) : F.label x = g :=
  F.eq_of_mem x.1 x.2 _ _ (F.mem_sector_label x) h

theorem isLocallyConstant_label [Finite G] : IsLocallyConstant F.label := fun s ↦ by
  have h : F.label ⁻¹' s = (⋃ g ∈ sᶜ, (Subtype.val ⁻¹' F.sector g : Set ↥(B \ A)))ᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hx g hg hxg ↦ hg (F.label_eq hxg ▸ hx), fun hx ↦ ?_⟩
    by_contra hs
    exact hx _ hs (F.mem_sector_label x)
  rw [h]
  exact ((toFinite sᶜ).isClosed_biUnion fun g _ ↦
    (F.isClosed_sector g).preimage continuous_subtype_val).isOpen_compl

variable [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] {n : ℕ}
  (c : GCellAttachment.{0, 0, 0} G A B n)

include c in
omit [DiscreteTopology G] [ContinuousSMul G X] in
theorem smul_mem_diff (g : G) {x : X} (hx : x ∈ B \ A) : g • x ∈ B \ A := by
  obtain ⟨j, h, y, hy, rfl⟩ := c.exists_eq x hx.1 hx.2
  rw [smul_smul]
  refine ⟨c.smul_charMap_mem j _ y, fun h' ↦ c.charMap_notMem_base j y hy ?_⟩
  have h₁ := c.smul_mem_base (g * h)⁻¹ _ h'
  rwa [inv_smul_smul] at h₁

include c in
omit [DiscreteTopology G] in
/-- The points of `F_g` in `B ∖ A` form a connected set. -/
theorem isPreconnected_label (g : G) : IsPreconnected {x : ↥(B \ A) | F.label x = g} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : (Subtype.val '' {x : ↥(B \ A) | F.label x = g} : Set X) =
      (fun x ↦ g • x) '' (F.sector 1 ∩ (B \ A)) := by
    ext x
    constructor
    · rintro ⟨x, rfl, rfl⟩
      refine ⟨(F.label x)⁻¹ • x.1, ⟨?_, smul_mem_diff c _ x.2⟩, smul_inv_smul _ _⟩
      have := F.smul_mem (F.label x)⁻¹ _ _ (F.mem_sector_label x)
      rwa [inv_mul_cancel] at this
    · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
      refine ⟨⟨g • x, smul_mem_diff c g h₂⟩, F.label_eq ?_, rfl⟩
      have := F.smul_mem g _ _ h₁
      rwa [mul_one] at this
  rw [h]
  exact F.isPreconnected.image _ (continuous_const_smul g).continuousOn

omit [DiscreteTopology G] [ContinuousSMul G X] in
theorem ordMap_mem_diff (o : c.OrdCell) {x : Fin n → ℝ}
    (hx : x ∈ ball (0 : Fin n → ℝ) 1) : c.ordMap o x ∈ B \ A := by
  refine ⟨c.ordMap_mem o x, fun h ↦ ?_⟩
  obtain ⟨g, y, hy, he⟩ := c.ordMap_mem_openCell o hx
  rw [← he] at h
  refine c.charMap_notMem_base o.1 y hy ?_
  have h₁ := c.smul_mem_base g⁻¹ _ h
  rwa [inv_smul_smul] at h₁

/-- The centre of an ordinary open cell. -/
def center (o : c.OrdCell) : ↥(B \ A) :=
  ⟨c.ordMap o 0, ordMap_mem_diff c o (mem_ball_self one_pos)⟩

/-- All points of an ordinary open cell have the same label. -/
theorem label_ordMap [Finite G] (o : c.OrdCell) {x : Fin n → ℝ}
    (hx : x ∈ ball (0 : Fin n → ℝ) 1) :
    F.label ⟨c.ordMap o x, ordMap_mem_diff c o hx⟩ = F.label (center c o) := by
  let p : ball (0 : Fin n → ℝ) 1 → ↥(B \ A) := fun y ↦ ⟨c.ordMap o y, ordMap_mem_diff c o y.2⟩
  have hp : Continuous p := (continuousOn_iff_continuous_domRestrict.1
    ((c.continuousOn_ordMap o).mono ball_subset_closedBall)).subtype_mk _
  have : PreconnectedSpace (ball (0 : Fin n → ℝ) 1) :=
    Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  exact (F.isLocallyConstant_label.comp_continuous hp).apply_eq_of_preconnectedSpace ⟨x, hx⟩
    ⟨0, mem_ball_self one_pos⟩

omit [DiscreteTopology G] [ContinuousSMul G X] in
theorem exists_ordMap_eq (x : ↥(B \ A)) :
    ∃ o : c.OrdCell, ∃ y ∈ ball (0 : Fin n → ℝ) 1, c.ordMap o y = x := by
  obtain ⟨j, g, y, hy, h⟩ := c.exists_eq x.1 x.2.1 x.2.2
  exact ⟨⟨j, g⟩, y, mem_ball_zero_iff.2 hy, (c.ordMap_mk j g y).trans h⟩

/-- The ordinary open cell that contains a point of `B ∖ A`. -/
def cellOf (x : ↥(B \ A)) : c.OrdCell := (exists_ordMap_eq c x).choose

omit [DiscreteTopology G] [ContinuousSMul G X] in
theorem cellOf_eq {x : ↥(B \ A)} {o : c.OrdCell} {y : Fin n → ℝ}
    (hy : y ∈ ball (0 : Fin n → ℝ) 1) (h : c.ordMap o y = x) : cellOf c x = o := by
  obtain ⟨y', hy', h'⟩ := (exists_ordMap_eq c x).choose_spec
  exact (c.ordMap_injOn hy' hy (h'.trans h.symm)).1

theorem isLocallyConstant_cellOf (hA : IsClosed A) : IsLocallyConstant (cellOf c) := by
  have (j : c.ι) : DiscreteTopology (G ⧸ c.isotropy j) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  have hd : DiscreteTopology c.Labels := inferInstance
  intro s
  let V : Set ↥(DiskFamily.boundary c.Labels n)ᶜ := {p | p.1.2 ∈ s}
  have hV : IsOpen V := (isOpen_discrete (α := c.Labels) s).preimage
    (continuous_snd.comp continuous_subtype_val)
  have h₁ := (c.isOpenEmbedding_interiorChart hA).isOpenMap _ hV
  have h₂ := h₁.preimage (continuous_inclusion (sdiff_subset : B \ A ⊆ B))
  convert h₂ using 1
  ext x
  obtain ⟨o, y, hy, h⟩ := exists_ordMap_eq c x
  have hyb : ((⟨y, ball_subset_closedBall hy⟩, o) : CubeDisk n × c.Labels) ∈
      (DiskFamily.boundary c.Labels n)ᶜ := (mem_ball_zero_iff.1 hy).ne
  have hc : c.interiorChart ⟨_, hyb⟩ = inclusion sdiff_subset x := Subtype.ext
    ((c.ordMap_coe o ⟨y, ball_subset_closedBall hy⟩).symm.trans h)
  rw [mem_preimage, cellOf_eq c hy h, mem_preimage, ← hc]
  exact ⟨fun hs ↦ ⟨⟨_, hyb⟩, hs, rfl⟩, fun ⟨p, hp, he⟩ ↦ by
    have h₃ := (c.isOpenEmbedding_interiorChart hA).injective he
    rw [h₃] at hp
    exact hp⟩

/-- **The ordinary cells are labelled by the elements of the group.** The label `ℓ` is equivariant,
and the closed cell with label `g` lies in `F_g`. -/
theorem exists_label [Finite G] (hA : IsClosed A) :
    ∃ ℓ : c.OrdCell ≃ G, (∀ (g : G) (o : c.OrdCell), ℓ ⟨o.1, g • o.2⟩ = g * ℓ o) ∧
      ∀ (o : c.OrdCell), ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, c.ordMap o x ∈ F.sector (ℓ o) := by
  let ℓ : c.OrdCell → G := fun o ↦ F.label (center c o)
  have hcell (o : c.OrdCell) : cellOf c (center c o) = o :=
    cellOf_eq c (mem_ball_self one_pos) rfl
  have hinj : Function.Injective ℓ := fun o o' h ↦ by
    have h₁ := (isLocallyConstant_cellOf c hA).apply_eq_of_isPreconnected
      (F.isPreconnected_label c (ℓ o')) (x := center c o) (y := center c o') h rfl
    rwa [hcell, hcell] at h₁
  have hopen (o : c.OrdCell) {x : Fin n → ℝ} (hx : x ∈ ball (0 : Fin n → ℝ) 1) :
      c.ordMap o x ∈ F.sector (ℓ o) := by
    have h := F.mem_sector_label ⟨c.ordMap o x, ordMap_mem_diff c o hx⟩
    rwa [F.label_ordMap c o hx] at h
  have heq (g : G) (o : c.OrdCell) : ℓ ⟨o.1, g • o.2⟩ = g * ℓ o := by
    refine F.label_eq ?_
    change c.ordMap ⟨o.1, g • o.2⟩ 0 ∈ _
    rw [← c.smul_ordMap g o 0]
    exact F.smul_mem _ _ _ (hopen o (mem_ball_self one_pos))
  have hsurj : Function.Surjective ℓ := fun g ↦ by
    obtain ⟨x, hx₁, hx₂⟩ := F.nonempty
    obtain ⟨o, y, hy, h⟩ := exists_ordMap_eq c ⟨x, hx₂⟩
    have h₁ : ℓ o = 1 := by
      have h₂ := F.label_ordMap c o hy
      refine h₂.symm.trans ?_
      exact F.label_eq (h ▸ hx₁ : c.ordMap o y ∈ F.sector 1)
    exact ⟨⟨o.1, g • o.2⟩, by rw [heq, h₁, mul_one]⟩
  refine ⟨Equiv.ofBijective ℓ ⟨hinj, hsurj⟩, heq, fun o x hx ↦ ?_⟩
  have h₁ : closure (ball (0 : Fin n → ℝ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have h₂ := (h₁ ▸ c.continuousOn_ordMap o).image_closure
  have h₃ : c.ordMap o '' ball 0 1 ⊆ F.sector (ℓ o) := image_subset_iff.2 fun _ hy ↦ hopen o hy
  exact closure_minimal h₃ (F.isClosed_sector _) (h₂ ⟨x, h₁ ▸ hx, rfl⟩)

include F in
/-- There is exactly one equivariant cell, and it is free. -/
theorem nonempty_unique_and_isotropy_eq_bot [Finite G] (hA : IsClosed A) :
    Nonempty (Unique c.ι) ∧ ∀ j, c.isotropy j = ⊥ := by
  obtain ⟨ℓ, hℓ, -⟩ := F.exists_label c hA
  refine ⟨⟨⟨⟨(ℓ.symm 1).1⟩, fun j ↦ ?_⟩⟩, fun j ↦ (Subgroup.eq_bot_iff_forall _).2 fun h hh ↦ ?_⟩
  · let o : c.OrdCell := ⟨j, ((1 : G) : G ⧸ c.isotropy j)⟩
    have h₁ : (⟨o.1, (ℓ o)⁻¹ • o.2⟩ : c.OrdCell) = ℓ.symm 1 := by
      rw [Equiv.eq_symm_apply, hℓ, inv_mul_cancel]
    exact congrArg Sigma.fst h₁
  · let o : c.OrdCell := ⟨j, ((1 : G) : G ⧸ c.isotropy j)⟩
    have h₁ : h • o.2 = o.2 := by
      change ((h * 1 : G) : G ⧸ c.isotropy j) = ((1 : G) : G ⧸ c.isotropy j)
      rw [mul_one]
      exact QuotientGroup.eq.2 (by simpa using inv_mem hh)
    have h₂ := hℓ h o
    rw [h₁] at h₂
    exact (mul_eq_right.1 h₂.symm)

end CellSectors

end TopComb
