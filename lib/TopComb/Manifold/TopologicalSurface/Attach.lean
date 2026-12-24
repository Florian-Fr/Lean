module

public import TopComb.Manifold.TopologicalSurface.DiskParam

/-!
# Attaching discs along arcs of the boundary circle

Let `N` be a compact subset of a Hausdorff space with a polygon complex model with free boundary
`B`, and let `χ` be a continuous injection of the closed disc which meets `N` exactly in the images
of one, two or three disjoint closed arcs of the boundary circle, contained in `B`. Then the union
of `N` and the disc has a model, and its free boundary consists of the part of `B` off the disc and
of the images of the closed complementary arcs. The boundary circle divided into six equal arcs, an
arbitrary set of which is attached, is treated in `TopComb.Surface.ModelOn.attach_hexagon`.

## Main definitions and results

* `TopComb.Surface.arcSet`: a closed arc of the boundary circle of the disc.
* `TopComb.Surface.ModelOn.attach_one`, `TopComb.Surface.ModelOn.attach_two`,
  `TopComb.Surface.ModelOn.attach_three`: attaching a disc along one, two or three arcs.
* `TopComb.Surface.ModelOn.attach_hexagon`: attaching a hexagon along any set of sides.
-/

@[expose] public section

open Set Topology Function

noncomputable section

universe u

namespace TopComb.Surface

/-- The arc of the boundary circle of the disc between the angles `a` and `b`, in turns. -/
def arcSet (a b : ℝ) : Set Disk := circPt '' Icc a b

theorem norm_of_mem_arcSet {a b : ℝ} {z : Disk} (h : z ∈ arcSet a b) : ‖(z : ℂ)‖ = 1 := by
  obtain ⟨t, -, rfl⟩ := h; exact norm_circPt t

theorem isCompact_arcSet (a b : ℝ) : IsCompact (arcSet a b) :=
  isCompact_Icc.image continuous_circPt

theorem arcSet_add_one (a b : ℝ) : arcSet (a + 1) (b + 1) = arcSet a b := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [← circPt_add_one, sub_add_cancel]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circPt_add_one t⟩

theorem arcSet_union {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    arcSet a b ∪ arcSet b c = arcSet a c := by
  rw [arcSet, arcSet, arcSet, ← image_union, Icc_union_Icc_eq_Icc h h']

theorem arcSet_one (a : ℝ) : arcSet a (a + 1) = {z : Disk | ‖(z : ℂ)‖ = 1} := by
  ext z
  refine ⟨norm_of_mem_arcSet, fun h => ?_⟩
  obtain ⟨t, ht, rfl⟩ := exists_circPt a h
  exact ⟨t, Ico_subset_Icc_self ht, rfl⟩

/-- A parametrization of the brick read backwards. -/
theorem exists_brickInv {θ : Disk → ℂ} (h1 : Continuous θ) (h2 : Injective θ)
    (h3 : range θ = Brick) : ∃ g : ℂ → Disk, ContinuousOn g Brick ∧ (∀ z, g (θ z) = z) ∧
      ∀ p ∈ Brick, θ (g p) = p := by
  have he := (h1.isClosedEmbedding h2).isEmbedding
  have hl : LeftInverse (invFun θ) θ := leftInverse_invFun h2
  have hr : ∀ p ∈ Brick, θ (invFun θ p) = p := fun p hp => by
    obtain ⟨z, rfl⟩ := h3 ▸ hp
    rw [hl]
  refine ⟨invFun θ, ?_, hl, hr⟩
  rw [he.isInducing.continuousOn_iff]
  exact continuousOn_id.congr hr

variable {M : Type u} [TopologicalSpace M] [T2Space M] {N B : Set M}

theorem mem_brick_iff {x y : ℝ} : (⟨x, y⟩ : ℂ) ∈ Brick ↔ x ∈ Icc (0 : ℝ) 2 ∧ y ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The passage from plane coordinates to the coordinates of `ℂ`. -/
theorem continuous_mkPair : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous

/-- **Attaching a disc along two arcs.** -/
theorem ModelOn.attach_two (h : ModelOn N B) (hN : IsCompact N) {a b c d : ℝ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hda : d < a + 1) (χ : Disk → M) (hχ : Continuous χ)
    (hi : Injective χ) (hd : ∀ z, χ z ∈ N ↔ z ∈ arcSet a b ∪ arcSet c d)
    (hB : ∀ z ∈ arcSet a b ∪ arcSet c d, χ z ∈ B) :
    ModelOn (N ∪ range χ) (B \ range χ ∪ χ '' (arcSet b c ∪ arcSet d (a + 1))) := by
  obtain ⟨θ, h1, h2, h3, k1, k2, k3, k4⟩ := exists_quad hab hbc hcd hda
  obtain ⟨g, g1, g2, g3⟩ := exists_brickInv h1 h2 h3
  have hmem : ∀ p ∈ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)), (⟨p.1, p.2⟩ : ℂ) ∈ Brick :=
    fun p hp => ⟨hp.1, hp.2⟩
  have hside : ∀ p ∈ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)),
      g ⟨p.1, p.2⟩ ∈ arcSet a b ∪ arcSet c d ↔ p.1 = 0 ∨ p.1 = 2 := by
    intro p hp
    have e := g3 _ (hmem p hp)
    have k1' := k1 (g ⟨p.1, p.2⟩)
    have k3' := k3 (g ⟨p.1, p.2⟩)
    rw [e] at k1' k3'
    exact (or_congr k1'.symm k3'.symm).trans or_comm
  have hr : (fun p : ℝ × ℝ => χ (g ⟨p.1, p.2⟩)) '' (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) = range χ := by
    ext x
    constructor
    · rintro ⟨p, -, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      have hz : θ z ∈ Brick := h3 ▸ ⟨z, rfl⟩
      exact ⟨((θ z).re, (θ z).im), ⟨hz.1, hz.2⟩, congrArg χ (g2 z)⟩
  have key := h.band hN (x₀ := 0) (x₁ := 2) (y₀ := 0) (y₁ := 1) two_pos one_pos
    (fun p : ℝ × ℝ => χ (g ⟨p.1, p.2⟩))
    (hχ.comp_continuousOn (g1.comp continuous_mkPair.continuousOn hmem)) ?_ ?_ ?_
  · rw [hr] at key
    have hs : (fun p : ℝ × ℝ => χ (g ⟨p.1, p.2⟩)) '' (Icc (0 : ℝ) 2 ×ˢ {0, 1}) =
        χ '' (arcSet b c ∪ arcSet d (a + 1)) := by
      ext x
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rcases hy with rfl | rfl
        · refine ⟨_, .inr ((k4 _).1 ?_), rfl⟩
          rw [g3 ⟨x, 0⟩ ⟨hx, le_rfl, zero_le_one⟩]
        · refine ⟨_, .inl ((k2 _).1 ?_), rfl⟩
          rw [g3 ⟨x, 1⟩ ⟨hx, zero_le_one, le_rfl⟩]
      · rintro ⟨z, hz, rfl⟩
        have hzB : θ z ∈ Brick := h3 ▸ ⟨z, rfl⟩
        refine ⟨((θ z).re, (θ z).im), ⟨hzB.1, ?_⟩, congrArg χ (g2 z)⟩
        rcases hz with hz | hz
        · exact .inr ((k2 z).2 hz)
        · exact .inl ((k4 z).2 hz)
    rwa [hs] at key
  · intro p hp q hq hpq
    have e : θ (g ⟨p.1, p.2⟩) = θ (g ⟨q.1, q.2⟩) := congrArg θ (hi hpq)
    rw [g3 _ (hmem p hp), g3 _ (hmem q hq)] at e
    exact Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)
  · exact fun p hp => (hd _).trans (hside p hp)
  · exact fun p hp hs => hB _ ((hside p hp).2 hs)

/-- **Attaching a disc along one arc.** -/
theorem ModelOn.attach_one (h : ModelOn N B) (hN : IsCompact N) (hBN : B ⊆ N) {a b : ℝ}
    (hab : a < b) (hba : b < a + 1) (χ : Disk → M) (hχ : Continuous χ) (hi : Injective χ)
    (hd : ∀ z, χ z ∈ N ↔ z ∈ arcSet a b) (hB : ∀ z ∈ arcSet a b, χ z ∈ B) :
    ModelOn (N ∪ range χ) (B \ range χ ∪ χ '' arcSet b (a + 1)) := by
  obtain ⟨c, hbc, hca⟩ := exists_between hba
  obtain ⟨d, hcd, hda⟩ := exists_between hca
  obtain ⟨θ, h1, h2, h3, k1, k2, k3, k4⟩ := exists_quad hab hbc hcd hda
  obtain ⟨g, g1, g2, g3⟩ := exists_brickInv h1 h2 h3
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := exists_brickMap
  have hβB : ∀ z, β z ∈ Brick := fun z => b3 ▸ ⟨z, rfl⟩
  have harc : arcSet b c ∪ arcSet c d ∪ arcSet d (a + 1) = arcSet b (a + 1) := by
    rw [arcSet_union hbc.le hcd.le, arcSet_union (by linarith) hda.le]
  -- the part of the disc over `[0, 1] × [0, 1]`
  let η : Disk → ℂ := fun z => ⟨(β z).re / 2, (β z).im⟩
  have hηc : Continuous η := continuous_mkPair.comp
    (((Complex.continuous_re.comp b1).div_const 2).prodMk (Complex.continuous_im.comp b1))
  have hηB : ∀ z, η z ∈ Brick := fun z => by
    obtain ⟨h, h'⟩ := hβB z
    exact ⟨⟨by change 0 ≤ (β z).re / 2; linarith [h.1],
      by change (β z).re / 2 ≤ 2; linarith [h.2]⟩, h'⟩
  have hηi : Injective η := fun z w hzw => by
    obtain ⟨e1, e2⟩ := Complex.ext_iff.1 (show η z = η w from hzw)
    change (β z).re / 2 = (β w).re / 2 at e1
    change (β z).im = (β w).im at e2
    exact b2 (Complex.ext (by linarith) e2)
  have hgη : ∀ z, θ (g (η z)) = η z := fun z => g3 _ (hηB z)
  have hηr : ∀ p : ℂ, p ∈ Brick → p.re ≤ 1 → ∃ z, η z = p := by
    intro p hp hp1
    have : (⟨2 * p.re, p.im⟩ : ℂ) ∈ range β := by
      rw [b3]; exact ⟨⟨by linarith [hp.1.1], by change 2 * p.re ≤ 2; linarith⟩, hp.2⟩
    obtain ⟨z, hz⟩ := this
    refine ⟨z, ?_⟩
    simp only [η, hz]
    apply Complex.ext <;> simp
  have hre : ∀ z, χ z ∈ N ↔ (θ z).re = 2 := fun z => (hd z).trans (k1 z).symm
  -- the boundary circle of that part
  have hηn : ∀ z : Disk, ‖(z : ℂ)‖ = 1 ↔
      (η z).re = 1 ∨ (η z).im = 1 ∨ (η z).re = 0 ∨ (η z).im = 0 := by
    intro z
    have e1 : (η z).re = 1 ↔ (β z).re = 2 := by simp only [η]; constructor <;> intro h <;> linarith
    have e2 : (η z).re = 0 ↔ (β z).re = 0 := by simp only [η]; constructor <;> intro h <;> linarith
    rw [e1, e2, brick_right_iff (hβB z), brick_left_iff (hβB z)]
    change _ ↔ _ ∨ (β z).im = 1 ∨ _ ∨ (β z).im = 0
    rw [brick_top_iff (hβB z), brick_bottom_iff (hβB z)]
    constructor
    · intro hz
      obtain ⟨t, ht, rfl⟩ := exists_circPt 0 hz
      rw [zero_add] at ht
      rw [b4 t (Ico_subset_Icc_self ht)]
      have h6 : 6 * t ∈ Icc (0 : ℝ) 6 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rcases brickLoop_cases h6 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl ⟨_, h, rfl⟩
      · exact .inr (.inl ⟨_, h, rfl⟩)
      · exact .inr (.inr (.inl ⟨_, h, rfl⟩))
      · exact .inr (.inr (.inr ⟨_, h, rfl⟩))
    · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩ | ⟨v, hv, h⟩ | ⟨v, hv, h⟩) <;>
      · rw [b5 v ⟨by linarith [hv.1], by linarith [hv.2]⟩ z h.symm]; exact norm_circPt _
  have hdis : Disjoint N (range (χ ∘ g ∘ η)) := by
    rw [disjoint_left]
    rintro _ hx ⟨z, rfl⟩
    have := (hre _).1 hx
    rw [show θ ((g ∘ η) z) = η z from hgη z] at this
    have h' := (hβB z).1.2
    simp only [η] at this; linarith
  have s1 := h.disc hN hBN (χ ∘ g ∘ η) (hχ.comp (g1.comp_continuous hηc hηB))
    (fun z w hzw => hηi (by rw [← hgη z, ← hgη w]; exact congrArg θ (hi hzw))) hdis
  have hN1 : IsCompact (N ∪ range (χ ∘ g ∘ η)) :=
    hN.union (isCompact_range (hχ.comp (g1.comp_continuous hηc hηB)))
  have hmem : ∀ p ∈ (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)), (⟨p.1, p.2⟩ : ℂ) ∈ Brick :=
    fun p hp => ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  -- membership in the first part, on points of the disc
  have hP0 : ∀ z, χ z ∈ range (χ ∘ g ∘ η) ↔ (θ z).re ≤ 1 := by
    intro z
    constructor
    · rintro ⟨w, hw⟩
      rw [← hi hw]
      change (θ (g (η w))).re ≤ 1
      rw [hgη]; have h' := (hβB w).1.2; simp only [η]; linarith
    · intro hz
      obtain ⟨w, hw⟩ := hηr _ (h3 ▸ ⟨z, rfl⟩ : θ z ∈ Brick) hz
      exact ⟨w, by simp only [comp_apply, hw, g2]⟩
  have hS0 : ∀ z, χ z ∈ (χ ∘ g ∘ η) '' {z : Disk | ‖(z : ℂ)‖ = 1} ↔ (θ z).re ≤ 1 ∧
      ((θ z).re = 1 ∨ (θ z).im = 1 ∨ (θ z).re = 0 ∨ (θ z).im = 0) := by
    intro z
    constructor
    · rintro ⟨w, hw, hwz⟩
      refine ⟨(hP0 z).1 ⟨w, hwz⟩, ?_⟩
      rw [← hi hwz]
      change (θ (g (η w))).re = 1 ∨ (θ (g (η w))).im = 1 ∨ (θ (g (η w))).re = 0 ∨
        (θ (g (η w))).im = 0
      rw [hgη]; exact (hηn w).1 hw
    · rintro ⟨h1', h2'⟩
      obtain ⟨w, hw⟩ := hηr _ (h3 ▸ ⟨z, rfl⟩ : θ z ∈ Brick) h1'
      refine ⟨w, (hηn w).2 (by rwa [hw]), by simp only [comp_apply, hw, g2]⟩
  have s2 := s1.band hN1 (x₀ := 1) (x₁ := 2) (y₀ := 0) (y₁ := 1) one_lt_two one_pos
    (fun p : ℝ × ℝ => χ (g ⟨p.1, p.2⟩))
    (hχ.comp_continuousOn (g1.comp continuous_mkPair.continuousOn hmem)) ?_ ?_ ?_
  · have hQ : ∀ z, χ z ∈ (fun p : ℝ × ℝ => χ (g ⟨p.1, p.2⟩)) '' (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) ↔
        1 ≤ (θ z).re := by
      intro z
      have hzB : θ z ∈ Brick := h3 ▸ ⟨z, rfl⟩
      constructor
      · rintro ⟨p, hp, hpz⟩
        rw [← hi hpz]
        rw [g3 _ (hmem p hp)]; exact hp.1.1
      · exact fun h' => ⟨((θ z).re, (θ z).im), ⟨⟨h', hzB.1.2⟩, hzB.2⟩, congrArg χ (g2 z)⟩
    have hE : ∀ z, χ z ∈ (fun p : ℝ × ℝ => χ (g ⟨p.1, p.2⟩)) '' (Icc (1 : ℝ) 2 ×ˢ {0, 1}) ↔
        1 ≤ (θ z).re ∧ ((θ z).im = 0 ∨ (θ z).im = 1) := by
      intro z
      have hzB : θ z ∈ Brick := h3 ▸ ⟨z, rfl⟩
      constructor
      · rintro ⟨p, hp, hpz⟩
        have hp' : p ∈ (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
          refine ⟨hp.1, ?_⟩
          rcases hp.2 with h' | h' <;> rw [h'] <;> constructor <;> norm_num
        rw [← hi hpz]
        rw [g3 _ (hmem p hp')]; exact ⟨hp.1.1, hp.2⟩
      · exact fun h' => ⟨((θ z).re, (θ z).im), ⟨⟨h'.1, hzB.1.2⟩, h'.2⟩, congrArg χ (g2 z)⟩
    have hEr : (fun p : ℝ × ℝ => χ (g ⟨p.1, p.2⟩)) '' (Icc (1 : ℝ) 2 ×ˢ {0, 1}) ⊆ range χ := by
      rintro _ ⟨p, -, rfl⟩; exact ⟨_, rfl⟩
    have hQr : (fun p : ℝ × ℝ => χ (g ⟨p.1, p.2⟩)) '' (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) ⊆
        range χ := by
      rintro _ ⟨p, -, rfl⟩; exact ⟨_, rfl⟩
    have hPr : range (χ ∘ g ∘ η) ⊆ range χ := by rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩
    refine s2.congr ?_ ?_
    · ext x
      by_cases hx : x ∈ range χ
      · obtain ⟨z, rfl⟩ := hx
        have : (θ z).re ≤ 1 ∨ 1 ≤ (θ z).re := le_total _ _
        rw [mem_union, mem_union, mem_union, hP0, hQ]
        simp only [mem_range_self, or_true, iff_true]
        tauto
      · have h1' : x ∉ range (χ ∘ g ∘ η) := fun h' => hx (hPr h')
        have h2' := fun h' => hx (hQr h')
        rw [mem_union, mem_union, mem_union]
        tauto
    · intro x _
      by_cases hx : x ∈ range χ
      · obtain ⟨z, rfl⟩ := hx
        have hzB : θ z ∈ Brick := h3 ▸ ⟨z, rfl⟩
        have hb : χ z ∈ B → (θ z).re = 2 := fun h' => (hre z).1 (hBN h')
        have hR : χ z ∈ B \ range χ ∪ χ '' arcSet b (a + 1) ↔
            (θ z).im = 1 ∨ (θ z).re = 0 ∨ (θ z).im = 0 := by
          rw [← harc, mem_union, hi.mem_set_image, mem_union, mem_union]
          rw [show z ∈ arcSet b c ↔ (θ z).im = 1 from (k2 z).symm,
            show z ∈ arcSet c d ↔ (θ z).re = 0 from (k3 z).symm,
            show z ∈ arcSet d (a + 1) ↔ (θ z).im = 0 from (k4 z).symm]
          have : χ z ∉ B \ range χ := fun h' => h'.2 ⟨z, rfl⟩
          tauto
        rw [hR, mem_union, mem_sdiff, mem_union, hS0, hQ, hE]
        constructor
        · rintro (⟨h' | ⟨h', h''⟩, h1'⟩ | ⟨h', h''⟩)
          · exact absurd (by rw [hb h']; norm_num) h1'
          · rcases h'' with h'' | h''
            · exact absurd h''.ge h1'
            · exact h''
          · rcases h'' with h'' | h''
            · exact .inr (.inr h'')
            · exact .inl h''
        · intro h'
          by_cases h1' : 1 ≤ (θ z).re
          · refine .inr ⟨h1', ?_⟩
            rcases h' with h' | h' | h'
            · exact .inr h'
            · rw [h'] at h1'; norm_num at h1'
            · exact .inl h'
          · exact .inl ⟨.inr ⟨(not_le.1 h1').le, .inr h'⟩, h1'⟩
      · have h1' : x ∉ (χ ∘ g ∘ η) '' {z : Disk | ‖(z : ℂ)‖ = 1} := by
          rintro ⟨w, -, hw⟩; exact hx ⟨_, hw⟩
        have h2' := fun h' => hx (hQr h')
        have h3' := fun h' => hx (hEr h')
        have h4' : x ∉ χ '' arcSet b (a + 1) := by rintro ⟨w, -, hw⟩; exact hx ⟨_, hw⟩
        rw [mem_union, mem_sdiff, mem_union, mem_union, mem_sdiff]
        tauto
  · intro p hp q hq hpq
    have e : θ (g ⟨p.1, p.2⟩) = θ (g ⟨q.1, q.2⟩) := congrArg θ (hi hpq)
    rw [g3 _ (hmem p hp), g3 _ (hmem q hq)] at e
    exact Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)
  · intro p hp
    rw [mem_union, hre, hP0, g3 _ (hmem p hp)]
    have := hp.1.1
    constructor
    · rintro (h' | h')
      · exact .inr h'
      · exact .inl (le_antisymm h' this)
    · rintro (h' | h')
      · exact .inr h'.le
      · exact .inl h'
  · intro p hp hs
    rcases hs with hs | hs
    · refine .inr ((hS0 _).2 ?_)
      rw [g3 _ (hmem p hp)]; exact ⟨hs.le, .inl hs⟩
    · refine .inl (hB _ ((k1 _).1 ?_))
      rw [g3 _ (hmem p hp)]; exact hs

/-! ### Attaching a hexagon -/

/-- The `j`-th of the six arcs of length `1 / 6` of the circle, for a natural number `j`. -/
def hexArc (j : ℕ) : Set Disk := arcSet (j / 6) ((j + 1) / 6)

theorem hexArc_mod (j : ℕ) : hexArc (j % 6) = hexArc j := by
  have key : ∀ (q r : ℕ), hexArc (r + 6 * q) = hexArc r := by
    intro q r
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [← ih, hexArc, hexArc, ← arcSet_add_one ((r + 6 * q : ℕ) / 6)]
      congr 1 <;> push_cast <;> ring
  conv_rhs => rw [← Nat.mod_add_div j 6]
  exact (key _ _).symm

theorem mem_arcSet_div_six {n m : ℕ} (h : n < m) {z : Disk} :
    z ∈ arcSet (n / 6) (m / 6) ↔ ∃ j, n ≤ j ∧ j < m ∧ z ∈ hexArc j := by
  induction m, h using Nat.le_induction with
  | base =>
    constructor
    · intro hz; exact ⟨n, le_rfl, n.lt_succ_self, by simpa [hexArc] using hz⟩
    · rintro ⟨j, h1, h2, hz⟩
      obtain rfl : j = n := by omega
      simpa [hexArc] using hz
  | succ m hm ih =>
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_succ_le hm)
    rw [← arcSet_union (b := (m : ℝ) / 6) (by linarith) (by push_cast; linarith), mem_union, ih]
    constructor
    · rintro (⟨j, h1, h2, hz⟩ | hz)
      · exact ⟨j, h1, by omega, hz⟩
      · exact ⟨m, by omega, by omega, by simpa [hexArc] using hz⟩
    · rintro ⟨j, h1, h2, hz⟩
      rcases (show j < m ∨ j = m by omega) with h' | rfl
      · exact .inl ⟨j, h1, h', hz⟩
      · exact .inr (by simpa [hexArc] using hz)

/-- Six consecutive arcs, from any position on, are all six arcs. -/
theorem exists_hexArc_iff (S : Fin 6 → Prop) (i : ℕ) (z : Disk) :
    (∃ j : Fin 6, S j ∧ z ∈ hexArc j) ↔
      ∃ j, i ≤ j ∧ j < i + 6 ∧ S ⟨j % 6, Nat.mod_lt _ (by norm_num)⟩ ∧ z ∈ hexArc j := by
  constructor
  · rintro ⟨j, hj, hz⟩
    have hj6 := j.2
    have key : ∀ k : ℕ, k % 6 = j → S ⟨k % 6, Nat.mod_lt _ (by norm_num)⟩ ∧ z ∈ hexArc k := by
      intro k hk
      refine ⟨by convert hj using 1; exact Fin.ext hk, ?_⟩
      rw [← hexArc_mod, hk]; exact hz
    exact ⟨i + (j + 6 - i % 6) % 6, by omega, by omega, key _ (by omega)⟩
  · rintro ⟨j, -, -, hj, hz⟩
    exact ⟨_, hj, by rw [hexArc_mod]; exact hz⟩

/-- **Attaching a disc along three alternate arcs** of the division of the circle into six equal
arcs. -/
theorem ModelOn.attach_three (h : ModelOn N B) (hN : IsCompact N) (i : ℕ) (χ : Disk → M)
    (hχ : Continuous χ) (hi : Injective χ)
    (hd : ∀ z, χ z ∈ N ↔ z ∈ hexArc i ∨ z ∈ hexArc (i + 2) ∨ z ∈ hexArc (i + 4))
    (hB : ∀ z, z ∈ hexArc i ∨ z ∈ hexArc (i + 2) ∨ z ∈ hexArc (i + 4) → χ z ∈ B) :
    ModelOn (N ∪ range χ) (B \ range χ ∪
      χ '' {z | z ∈ hexArc (i + 1) ∨ z ∈ hexArc (i + 3) ∨ z ∈ hexArc (i + 5)}) := by
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := exists_brickMap
  have hβB : ∀ z, β z ∈ Brick := fun z => b3 ▸ ⟨z, rfl⟩
  let r : AngleMap := AngleMap.rotate (-(i / 6 : ℝ))
  have hval : ∀ t, r.diskHomeomorph (circPt t) = circPt (t - i / 6) := fun t => by
    rw [← polarD_one, ← polarD_one, r.diskHomeomorph_polarD]; congr 1
  let θ : Disk → ℂ := β ∘ r.diskHomeomorph
  have h1 : Continuous θ := b1.comp r.diskHomeomorph.continuous
  have h2 : Injective θ := b2.comp r.diskHomeomorph.injective
  have h3 : range θ = Brick := by
    change range (β ∘ r.diskHomeomorph) = _
    rw [r.diskHomeomorph.surjective.range_comp, b3]
  obtain ⟨g, g1, g2, g3⟩ := exists_brickInv h1 h2 h3
  have hθB : ∀ z, θ z ∈ Brick := fun z => h3 ▸ ⟨z, rfl⟩
  have key : ∀ (k : ℕ), k < 6 → ∀ z,
      (∃ v ∈ Icc (k : ℝ) (k + 1), brickLoop v = θ z) ↔ z ∈ hexArc (i + k) := by
    intro k hk z
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hk6 : (k : ℝ) + 1 ≤ 6 := by exact_mod_cast hk
    constructor
    · rintro ⟨v, hv, hvz⟩
      have := b5 v ⟨by linarith [hv.1], by linarith [hv.2]⟩ _ hvz.symm
      refine ⟨v / 6 + i / 6, ⟨?_, ?_⟩, r.diskHomeomorph.injective ?_⟩
      · push_cast; linarith [hv.1]
      · push_cast; linarith [hv.2]
      · rw [hval, add_sub_cancel_right, this]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := hx
      push_cast at hx1 hx2
      refine ⟨6 * (x - i / 6), ⟨by linarith, by linarith⟩, ?_⟩
      change _ = β (r.diskHomeomorph (circPt x))
      rw [hval, b4 _ ⟨by linarith, by linarith⟩]
  have s0 : ∀ z, z ∈ hexArc i ↔ (θ z).re = 2 := fun z => by
    have := key 0 (by norm_num) z
    rw [brick_right_iff (hθB z), ← add_zero i, ← this]; norm_num
  have s1 : ∀ z, z ∈ hexArc (i + 1) ↔ (θ z).im = 1 ∧ 1 ≤ (θ z).re := fun z => by
    have := key 1 (by norm_num) z
    rw [brick_topRight_iff (hθB z), ← this]; norm_num
  have s2 : ∀ z, z ∈ hexArc (i + 2) ↔ (θ z).im = 1 ∧ (θ z).re ≤ 1 := fun z => by
    have := key 2 (by norm_num) z
    rw [brick_topLeft_iff (hθB z), ← this]; norm_num
  have s3 : ∀ z, z ∈ hexArc (i + 3) ↔ (θ z).re = 0 := fun z => by
    have := key 3 (by norm_num) z
    rw [brick_left_iff (hθB z), ← this]; norm_num
  have s4 : ∀ z, z ∈ hexArc (i + 4) ↔ (θ z).im = 0 ∧ (θ z).re ≤ 1 := fun z => by
    have := key 4 (by norm_num) z
    rw [brick_bottomLeft_iff (hθB z), ← this]; norm_num
  have s5 : ∀ z, z ∈ hexArc (i + 5) ↔ (θ z).im = 0 ∧ 1 ≤ (θ z).re := fun z => by
    have := key 5 (by norm_num) z
    rw [brick_bottomRight_iff (hθB z), ← this]; norm_num
  simp only [s0, s2, s4] at hd hB
  simp only [s1, s3, s5]
  clear s0 s1 s2 s3 s4 s5 key hval b4 b5
  let f₁ : ℝ × ℝ → M := fun p => χ (g ⟨p.2, p.1⟩)
  let f₂ : ℝ × ℝ → M := fun p => χ (g ⟨p.1, p.2⟩)
  have hm₁ : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)), (⟨p.2, p.1⟩ : ℂ) ∈ Brick :=
    fun p hp => ⟨⟨hp.2.1, by change p.2 ≤ 2; linarith [hp.2.2]⟩, hp.1⟩
  have hm₂ : ∀ p ∈ (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)), (⟨p.1, p.2⟩ : ℂ) ∈ Brick :=
    fun p hp => ⟨⟨by change 0 ≤ p.1; linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hf₁ : ContinuousOn f₁ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := hχ.comp_continuousOn
    (g1.comp (continuous_mkPair.comp continuous_swap).continuousOn hm₁)
  have hf₂ : ContinuousOn f₂ (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) := hχ.comp_continuousOn
    (g1.comp continuous_mkPair.continuousOn hm₂)
  have hQ₁ : ∀ z, χ z ∈ f₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↔ (θ z).re ≤ 1 := by
    intro z
    constructor
    · rintro ⟨p, hp, hpz⟩
      rw [← hi hpz, g3 _ (hm₁ p hp)]; exact hp.2.2
    · exact fun h' => ⟨((θ z).im, (θ z).re), ⟨(hθB z).2, (hθB z).1.1, h'⟩, congrArg χ (g2 z)⟩
  have hE₁ : ∀ z, χ z ∈ f₁ '' (Icc (0 : ℝ) 1 ×ˢ {0, 1}) ↔ (θ z).re = 0 ∨ (θ z).re = 1 := by
    intro z
    constructor
    · rintro ⟨p, hp, hpz⟩
      have hp' : p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
        refine ⟨hp.1, ?_⟩
        rcases hp.2 with h' | h' <;> rw [h'] <;> constructor <;> norm_num
      rw [← hi hpz, g3 _ (hm₁ p hp')]; exact hp.2
    · exact fun h' => ⟨((θ z).im, (θ z).re), ⟨(hθB z).2, h'⟩, congrArg χ (g2 z)⟩
  have hQ₂ : ∀ z, χ z ∈ f₂ '' (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) ↔ 1 ≤ (θ z).re := by
    intro z
    constructor
    · rintro ⟨p, hp, hpz⟩
      rw [← hi hpz, g3 _ (hm₂ p hp)]; exact hp.1.1
    · exact fun h' => ⟨((θ z).re, (θ z).im), ⟨⟨h', (hθB z).1.2⟩, (hθB z).2⟩, congrArg χ (g2 z)⟩
  have hE₂ : ∀ z, χ z ∈ f₂ '' (Icc (1 : ℝ) 2 ×ˢ {0, 1}) ↔
      1 ≤ (θ z).re ∧ ((θ z).im = 0 ∨ (θ z).im = 1) := by
    intro z
    constructor
    · rintro ⟨p, hp, hpz⟩
      have hp' : p ∈ (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
        refine ⟨hp.1, ?_⟩
        rcases hp.2 with h' | h' <;> rw [h'] <;> constructor <;> norm_num
      rw [← hi hpz, g3 _ (hm₂ p hp')]; exact ⟨hp.1.1, hp.2⟩
    · exact fun h' => ⟨((θ z).re, (θ z).im), ⟨⟨h'.1, (hθB z).1.2⟩, h'.2⟩, congrArg χ (g2 z)⟩
  have hr₁ : ∀ s, f₁ '' s ⊆ range χ := by rintro s _ ⟨p, -, rfl⟩; exact ⟨_, rfl⟩
  have hr₂ : ∀ s, f₂ '' s ⊆ range χ := by rintro s _ ⟨p, -, rfl⟩; exact ⟨_, rfl⟩
  have t1 := h.band hN (x₀ := 0) (x₁ := 1) (y₀ := 0) (y₁ := 1) one_pos one_pos f₁ hf₁ ?_ ?_ ?_
  rotate_left
  · intro p hp q hq hpq
    have e : θ (g ⟨p.2, p.1⟩) = θ (g ⟨q.2, q.1⟩) := congrArg θ (hi hpq)
    rw [g3 _ (hm₁ p hp), g3 _ (hm₁ q hq)] at e
    exact Prod.ext (congrArg Complex.im e) (congrArg Complex.re e)
  · intro p hp
    have := hp.2.2
    rw [hd, g3 _ (hm₁ p hp)]
    constructor
    · rintro (h' | h' | h')
      · change p.2 = 2 at h'; linarith
      · exact .inr h'.1
      · exact .inl h'.1
    · rintro (h' | h')
      · exact .inr (.inr ⟨h', this⟩)
      · exact .inr (.inl ⟨h', this⟩)
  · intro p hp hs
    refine hB _ ?_
    rw [g3 _ (hm₁ p hp)]
    rcases hs with h' | h'
    · exact .inr (.inr ⟨h', hp.2.2⟩)
    · exact .inr (.inl ⟨h', hp.2.2⟩)
  have t2 := t1.band (hN.union ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hf₁))
    (x₀ := 1) (x₁ := 2) (y₀ := 0) (y₁ := 1) one_lt_two one_pos f₂ hf₂ ?_ ?_ ?_
  rotate_left
  · intro p hp q hq hpq
    have e : θ (g ⟨p.1, p.2⟩) = θ (g ⟨q.1, q.2⟩) := congrArg θ (hi hpq)
    rw [g3 _ (hm₂ p hp), g3 _ (hm₂ q hq)] at e
    exact Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)
  · intro p hp
    have := hp.1.1
    rw [mem_union, hd, hQ₁, g3 _ (hm₂ p hp)]
    constructor
    · rintro ((h' | h' | h') | h')
      · exact .inr h'
      · exact .inl (le_antisymm h'.2 this)
      · exact .inl (le_antisymm h'.2 this)
      · exact .inl (le_antisymm h' this)
    · rintro (h' | h')
      · exact .inr h'.le
      · exact .inl (.inl h')
  · intro p hp hs
    rw [mem_union, mem_sdiff, hQ₁, hE₁, g3 _ (hm₂ p hp)]
    rcases hs with h' | h'
    · exact .inr (.inr h')
    · refine .inl ⟨hB _ ?_, ?_⟩
      · rw [g3 _ (hm₂ p hp)]; exact .inl h'
      · change ¬ p.1 ≤ 1; rw [h']; norm_num
  refine t2.congr ?_ ?_
  · ext x
    by_cases hx : x ∈ range χ
    · obtain ⟨z, rfl⟩ := hx
      have : (θ z).re ≤ 1 ∨ 1 ≤ (θ z).re := le_total _ _
      rw [mem_union, mem_union, mem_union, hQ₁, hQ₂]
      simp only [mem_range_self, or_true, iff_true]
      tauto
    · have h1' := fun h' => hx (hr₁ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) h')
      have h2' := fun h' => hx (hr₂ (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) h')
      rw [mem_union, mem_union, mem_union]
      tauto
  · intro x hxU
    by_cases hx : x ∈ range χ
    · obtain ⟨z, rfl⟩ := hx
      rw [mem_union, mem_sdiff, mem_union, mem_sdiff, hQ₁, hE₁, hQ₂, hE₂, mem_union,
        hi.mem_set_image]
      have hn : χ z ∉ B \ range χ := fun h' => h'.2 ⟨z, rfl⟩
      constructor
      · rintro (⟨⟨h', h''⟩ | h', h3'⟩ | ⟨h', h''⟩)
        · exact absurd (le_total _ _) (not_or.2 ⟨h'', h3'⟩)
        · rcases h' with h' | h'
          · exact .inr (.inr (.inl h'))
          · exact absurd h'.ge h3'
        · rcases h'' with h'' | h''
          · exact .inr (.inr (.inr ⟨h'', h'⟩))
          · exact .inr (.inl ⟨h'', h'⟩)
      · rintro (h' | h' | h' | h')
        · exact absurd h' hn
        · exact .inr ⟨h'.2, .inr h'.1⟩
        · exact .inl ⟨.inr (.inl h'), by rw [h']; norm_num⟩
        · exact .inr ⟨h'.2, .inl h'.1⟩
    · have a1 := fun h' => hx (hr₁ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) h')
      have a2 := fun h' => hx (hr₂ (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) h')
      have a3 := fun h' => hx (hr₁ (Icc (0 : ℝ) 1 ×ˢ {0, 1}) h')
      have a4 := fun h' => hx (hr₂ (Icc (1 : ℝ) 2 ×ˢ {0, 1}) h')
      have a5 : ∀ s, x ∉ χ '' s := by rintro s ⟨w, -, hw⟩; exact hx ⟨_, hw⟩
      have a6 := a5 {z | (θ z).im = 1 ∧ 1 ≤ (θ z).re ∨ (θ z).re = 0 ∨
        (θ z).im = 0 ∧ 1 ≤ (θ z).re}
      rw [mem_union, mem_sdiff, mem_union, mem_sdiff, mem_union, mem_sdiff]
      tauto

/-- The cyclic patterns of subsets of six elements. -/
theorem hexagon_patterns : ∀ S : Fin 6 → Bool, (∀ j, S j = false) ∨ (∀ j, S j = true) ∨
    (∃ i < 6, ∃ k < 12, i < k ∧ k < i + 6 ∧
      ∀ j < 12, i ≤ j → j < i + 6 → S ⟨j % 6, Nat.mod_lt _ (by norm_num)⟩ = decide (j < k)) ∨
    (∃ i < 6, ∃ k < 12, ∃ l < 12, ∃ m < 12, i < k ∧ k < l ∧ l < m ∧ m < i + 6 ∧
      ∀ j < 12, i ≤ j → j < i + 6 →
        S ⟨j % 6, Nat.mod_lt _ (by norm_num)⟩ = (decide (j < k) || decide (l ≤ j ∧ j < m))) ∨
    (∃ i < 6, ∀ j < 6, S ⟨(i + j) % 6, Nat.mod_lt _ (by norm_num)⟩ = decide (j % 2 = 0)) := by
  decide +kernel

/-- **Attaching a hexagon.** Let `χ` be a continuous injection of the closed disc that meets `N`
exactly in the images of the arcs `hexArc j` of the circle with `S j`, contained in `B`. Then the
union of `N` and the disc has a model, whose free boundary consists of the part of `B` off the disc
and of the images of the other arcs. -/
theorem ModelOn.attach_hexagon (h : ModelOn N B) (hN : IsCompact N) (hBN : B ⊆ N)
    (S : Fin 6 → Prop) (χ : Disk → M) (hχ : Continuous χ) (hi : Injective χ)
    (hd : ∀ z, χ z ∈ N ↔ ∃ j, S j ∧ z ∈ hexArc j)
    (hB : ∀ z, (∃ j, S j ∧ z ∈ hexArc j) → χ z ∈ B) :
    ModelOn (N ∪ range χ) (B \ range χ ∪ χ '' {z | ∃ j, ¬ S j ∧ z ∈ hexArc j}) := by
  classical
  have hall : ∀ z : Disk, (∃ j : Fin 6, z ∈ hexArc j) ↔ ‖(z : ℂ)‖ = 1 := by
    intro z
    have h0 := mem_arcSet_div_six (n := 0) (m := 6) (by norm_num) (z := z)
    have h1 : z ∈ arcSet ((0 : ℕ) / 6) ((6 : ℕ) / 6) ↔ ‖(z : ℂ)‖ = 1 := by
      have : z ∈ arcSet 0 (0 + 1) ↔ ‖(z : ℂ)‖ = 1 := by rw [arcSet_one]; rfl
      rw [← this]; norm_num
    rw [← h1, h0]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, Nat.zero_le _, j.2, hj⟩
    · rintro ⟨j, -, hj, hz⟩; exact ⟨⟨j, hj⟩, hz⟩
  have hS : ∀ j, S j ↔ decide (S j) = true := fun j => by simp
  have hS' : ∀ j, ¬ S j ↔ decide (S j) = false := fun j => by simp
  rcases hexagon_patterns fun j => decide (S j) with h0 | h0 | ⟨i, hi6, k, hk, hik, hki, h0⟩ |
    ⟨i, hi6, k, hk, l, hl, m, hm, hik, hkl, hlm, hmi, h0⟩ | ⟨i, -, h0⟩
  · refine (h.disc hN hBN χ hχ hi ?_).congr rfl ?_
    · rw [disjoint_left]
      rintro _ hx ⟨z, rfl⟩
      obtain ⟨j, hj, -⟩ := (hd z).1 hx
      exact (hS' j).2 (h0 j) hj
    · intro x _
      have h3 : B \ range χ = B := by
        refine sdiff_eq_left.2 (disjoint_left.2 ?_)
        rintro _ hx ⟨z, rfl⟩
        obtain ⟨j, hj, -⟩ := (hd z).1 (hBN hx)
        exact (hS' j).2 (h0 j) hj
      have h4 : {z : Disk | ∃ j, ¬ S j ∧ z ∈ hexArc j} = {z : Disk | ‖(z : ℂ)‖ = 1} := by
        ext z
        rw [mem_ofPred_eq, mem_ofPred_eq, ← hall]
        exact ⟨fun ⟨j, _, hz⟩ => ⟨j, hz⟩, fun ⟨j, hz⟩ => ⟨j, (hS' j).2 (h0 j), hz⟩⟩
      rw [h3, h4]
  · have hiff : ∀ z : Disk, (∃ j, S j ∧ z ∈ hexArc j) ↔ ‖(z : ℂ)‖ = 1 := fun z => by
      rw [← hall]
      exact ⟨fun ⟨j, _, hz⟩ => ⟨j, hz⟩, fun ⟨j, hz⟩ => ⟨j, (hS j).2 (h0 j), hz⟩⟩
    refine (h.cap hN χ hχ hi (fun z => (hd z).trans (hiff z))
      fun z hz => hB z ((hiff z).2 hz)).congr rfl fun x _ => ?_
    have h4 : {z : Disk | ∃ j, ¬ S j ∧ z ∈ hexArc j} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun j hj => absurd ((hS j).2 (h0 j)) hj
    rw [h4, image_empty, union_empty]
  · have e1 : ((i + 6 : ℕ) : ℝ) / 6 = (i : ℝ) / 6 + 1 := by push_cast; ring
    have hA : ∀ z, (∃ j, S j ∧ z ∈ hexArc j) ↔ z ∈ arcSet (i / 6) (k / 6) := by
      intro z
      rw [exists_hexArc_iff S i, mem_arcSet_div_six hik]
      constructor
      · rintro ⟨j, h1, h2, h3, h4⟩
        have := h0 j (by omega) h1 h2
        rw [(hS _).1 h3] at this
        exact ⟨j, h1, by simpa using this.symm, h4⟩
      · rintro ⟨j, h1, h2, h4⟩
        exact ⟨j, h1, by omega, (hS _).2 (by rw [h0 j (by omega) h1 (by omega)]; simpa), h4⟩
    have hA' : {z : Disk | ∃ j, ¬ S j ∧ z ∈ hexArc j} = arcSet (k / 6) (i / 6 + 1) := by
      ext z
      rw [mem_ofPred_eq, exists_hexArc_iff (fun j => ¬ S j) i, ← e1, mem_arcSet_div_six hki]
      constructor
      · rintro ⟨j, h1, h2, h3, h4⟩
        have := h0 j (by omega) h1 h2
        rw [(hS' _).1 h3] at this
        exact ⟨j, by simpa using this.symm, h2, h4⟩
      · rintro ⟨j, h1, h2, h4⟩
        exact ⟨j, by omega, h2, (hS' _).2 (by rw [h0 j (by omega) (by omega) h2]; simpa), h4⟩
    have hik' : (i : ℝ) < k := by exact_mod_cast hik
    have hki' : (k : ℝ) < i + 6 := by exact_mod_cast hki
    rw [hA']
    exact h.attach_one hN hBN (by linarith) (by linarith) χ hχ hi
      (fun z => (hd z).trans (hA z)) fun z hz => hB z ((hA z).2 hz)
  · have e1 : ((i + 6 : ℕ) : ℝ) / 6 = (i : ℝ) / 6 + 1 := by push_cast; ring
    have hA : ∀ z, (∃ j, S j ∧ z ∈ hexArc j) ↔
        z ∈ arcSet (i / 6) (k / 6) ∪ arcSet (l / 6) (m / 6) := by
      intro z
      rw [exists_hexArc_iff S i, mem_union, mem_arcSet_div_six hik, mem_arcSet_div_six hlm]
      constructor
      · rintro ⟨j, h1, h2, h3, h4⟩
        have := h0 j (by omega) h1 h2
        rw [(hS _).1 h3] at this
        have h5 : j < k ∨ l ≤ j ∧ j < m := by simpa using this.symm
        rcases h5 with h5 | h5
        · exact .inl ⟨j, h1, h5, h4⟩
        · exact .inr ⟨j, h5.1, h5.2, h4⟩
      · rintro (⟨j, h1, h2, h4⟩ | ⟨j, h1, h2, h4⟩)
        · exact ⟨j, h1, by omega,
            (hS _).2 (by rw [h0 j (by omega) h1 (by omega)]; simp [h2]), h4⟩
        · exact ⟨j, by omega, by omega,
            (hS _).2 (by rw [h0 j (by omega) (by omega) (by omega)]; simp [h1, h2]), h4⟩
    have hA' : {z : Disk | ∃ j, ¬ S j ∧ z ∈ hexArc j} =
        arcSet (k / 6) (l / 6) ∪ arcSet (m / 6) (i / 6 + 1) := by
      ext z
      rw [mem_ofPred_eq, exists_hexArc_iff (fun j => ¬ S j) i, ← e1, mem_union,
        mem_arcSet_div_six hkl, mem_arcSet_div_six hmi]
      constructor
      · rintro ⟨j, h1, h2, h3, h4⟩
        have := h0 j (by omega) h1 h2
        rw [(hS' _).1 h3] at this
        have h5 : k ≤ j ∧ (l ≤ j → m ≤ j) := by simpa using this.symm
        rcases lt_or_ge j l with h6 | h6
        · exact .inl ⟨j, h5.1, h6, h4⟩
        · exact .inr ⟨j, h5.2 h6, h2, h4⟩
      · rintro (⟨j, h1, h2, h4⟩ | ⟨j, h1, h2, h4⟩)
        · refine ⟨j, by omega, by omega, (hS' _).2 ?_, h4⟩
          rw [h0 j (by omega) (by omega) (by omega), decide_eq_false (by omega),
            decide_eq_false (by omega)]; rfl
        · refine ⟨j, by omega, by omega, (hS' _).2 ?_, h4⟩
          rw [h0 j (by omega) (by omega) (by omega), decide_eq_false (by omega),
            decide_eq_false (by omega)]; rfl
    have hik' : (i : ℝ) < k := by exact_mod_cast hik
    have hkl' : (k : ℝ) < l := by exact_mod_cast hkl
    have hlm' : (l : ℝ) < m := by exact_mod_cast hlm
    have hmi' : (m : ℝ) < i + 6 := by exact_mod_cast hmi
    rw [hA']
    exact h.attach_two hN (by linarith) (by linarith) (by linarith) (by linarith) χ hχ hi
      (fun z => (hd z).trans (hA z)) fun z hz => hB z ((hA z).2 hz)
  · have key : ∀ (T : Fin 6 → Prop) (z : Disk), (∃ j, T j ∧ z ∈ hexArc j) ↔
        ∃ j < 6, T ⟨(i + j) % 6, Nat.mod_lt _ (by norm_num)⟩ ∧ z ∈ hexArc (i + j) := by
      intro T z
      rw [exists_hexArc_iff T i]
      constructor
      · rintro ⟨j, h1, h2, h3, h4⟩
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h1
        exact ⟨j', by omega, h3, h4⟩
      · rintro ⟨j, h1, h3, h4⟩
        exact ⟨i + j, by omega, by omega, h3, h4⟩
    have hA : ∀ z, (∃ j, S j ∧ z ∈ hexArc j) ↔
        z ∈ hexArc i ∨ z ∈ hexArc (i + 2) ∨ z ∈ hexArc (i + 4) := by
      intro z
      rw [key]
      constructor
      · rintro ⟨j, h1, h3, h4⟩
        have := h0 j h1
        rw [(hS _).1 h3] at this
        have h5 : j % 2 = 0 := by simpa using this.symm
        obtain rfl | rfl | rfl : j = 0 ∨ j = 2 ∨ j = 4 := by omega
        exacts [.inl h4, .inr (.inl h4), .inr (.inr h4)]
      · rintro (h4 | h4 | h4)
        exacts [⟨0, by norm_num, (hS _).2 (h0 0 (by norm_num)), h4⟩,
          ⟨2, by norm_num, (hS _).2 (h0 2 (by norm_num)), h4⟩,
          ⟨4, by norm_num, (hS _).2 (h0 4 (by norm_num)), h4⟩]
    have hA' : {z : Disk | ∃ j, ¬ S j ∧ z ∈ hexArc j} =
        {z | z ∈ hexArc (i + 1) ∨ z ∈ hexArc (i + 3) ∨ z ∈ hexArc (i + 5)} := by
      ext z
      rw [mem_ofPred_eq, mem_ofPred_eq, key (fun j => ¬ S j)]
      constructor
      · rintro ⟨j, h1, h3, h4⟩
        have := h0 j h1
        rw [(hS' _).1 h3] at this
        have h5 : ¬ j % 2 = 0 := fun h' => by simp [h'] at this
        obtain rfl | rfl | rfl : j = 1 ∨ j = 3 ∨ j = 5 := by omega
        exacts [.inl h4, .inr (.inl h4), .inr (.inr h4)]
      · rintro (h4 | h4 | h4)
        exacts [⟨1, by norm_num, (hS' _).2 (h0 1 (by norm_num)), h4⟩,
          ⟨3, by norm_num, (hS' _).2 (h0 3 (by norm_num)), h4⟩,
          ⟨5, by norm_num, (hS' _).2 (h0 5 (by norm_num)), h4⟩]
    rw [hA']
    exact h.attach_three hN i χ hχ hi (fun z => (hd z).trans (hA z))
      fun z hz => hB z ((hA z).2 hz)

end TopComb.Surface
