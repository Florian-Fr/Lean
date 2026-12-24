module

public import TopComb.Manifold.TopologicalSurface.Handles
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Parametrized discs in the plane

By the Schoenflies theorem a parametrized Jordan curve in the plane extends to a parametrization
of its filled hull by the closed unit disc (`TopComb.Surface.exists_disk_of_circle`). Applied to
the boundary of the rectangle `Brick = [0, 2] × [0, 1]` this gives homeomorphisms of the disc onto
the rectangle which carry four given consecutive arcs of the circle onto the four sides
(`TopComb.Surface.exists_quad`) or the six arcs of length `1 / 6` onto the six sides of the brick
(`TopComb.Surface.exists_brickMap`), the horizontal sides being divided at their midpoints.

## Main definitions and results

* `TopComb.Surface.circPt`: the point of the disc on the unit circle at a given angle (in turns).
* `TopComb.Surface.exists_disk_of_circle`: the Schoenflies theorem with prescribed boundary values.
* `TopComb.Surface.Brick`, `TopComb.Surface.exists_quad`, `TopComb.Surface.exists_brickMap`.
-/

@[expose] public section

open Set Topology Function TauCeti

noncomputable section

namespace TopComb.Surface

/-! ### Points of the boundary circle -/

/-- The point of the closed disc on the unit circle at angle `t`, in turns. -/
def circPt (t : ℝ) : Disk := (circS t).toDisk

@[simp]
theorem coe_circPt (t : ℝ) : (circPt t : ℂ) = circ t := rfl

theorem norm_circPt (t : ℝ) : ‖(circPt t : ℂ)‖ = 1 := norm_circ t

theorem continuous_circPt : Continuous circPt := continuous_S1_toDisk.comp continuous_circS

theorem circPt_eq_circPt_iff {t t' : ℝ} : circPt t = circPt t' ↔ ∃ k : ℤ, t = t' + k := by
  rw [← circ_eq_circ_iff]; exact Subtype.ext_iff

theorem circPt_add_one (t : ℝ) : circPt (t + 1) = circPt t :=
  circPt_eq_circPt_iff.2 ⟨1, by simp⟩

theorem polarD_one (t : ℝ) : polarD 1 one_mem_Icc t = circPt t :=
  Subtype.ext (by simp [polar])

/-- Every point of the unit circle is at some angle of a given half-open turn. -/
theorem exists_circPt (a : ℝ) {z : Disk} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ t ∈ Ico a (a + 1), circPt t = z := by
  obtain ⟨l, -, τ, -, rfl⟩ := exists_edgeDisk one_pos hz
  have e : edgeDisk 1 l τ = circPt (l + τ) := Subtype.ext (by rw [coe_edgeDisk]; simp)
  refine ⟨toIcoMod one_pos a (l + τ), toIcoMod_mem_Ico one_pos a _, ?_⟩
  rw [e, circPt_eq_circPt_iff]
  refine ⟨-toIcoDiv one_pos a (l + τ), ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul one_pos a ((l : ℝ) + τ)
  rw [zsmul_eq_mul, mul_one] at this
  push_cast; linarith

theorem circPt_injOn (a : ℝ) : InjOn circPt (Ico a (a + 1)) := by
  intro s hs t ht h
  obtain ⟨k, hk⟩ := circPt_eq_circPt_iff.1 h
  have h1 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
  have : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [hk, this]; simp

/-! ### The Schoenflies theorem with prescribed boundary values -/

/-- A continuous injection of the unit circle into the plane has a Jordan curve as its range. -/
theorem isJordanCurve_range_circle {b : S1 → ℂ} (hb : Continuous b) (hi : Injective b) :
    IsJordanCurve (range b) :=
  isJordanCurve_iff.2 ⟨((hb.isClosedEmbedding hi).isEmbedding.toHomeomorph).symm.trans
    (sphereCircleHomeomorph 0 one_pos)⟩

/-- **The Schoenflies theorem with prescribed boundary values.** A continuous injection `b` of the
unit circle into the plane extends to a homeomorphism of the closed unit disc onto the filled hull
of the range of `b`. -/
theorem exists_disk_of_circle {b : S1 → ℂ} (hb : Continuous b) (hi : Injective b) :
    ∃ χ : Disk → ℂ, Continuous χ ∧ Injective χ ∧ (∀ z : S1, χ z.toDisk = b z) ∧
      range χ = filledHull (range b) ∧ ∀ z : Disk, χ z ∈ range b ↔ ‖(z : ℂ)‖ = 1 := by
  obtain ⟨E, h1, -, h3⟩ := (isJordanCurve_range_circle hb hi).exists_homeomorph_image_sphere
  have hmem : ∀ z, E.symm (b z) ∈ Metric.sphere (0 : ℂ) 1 := fun z => by
    have : b z ∈ E '' Metric.sphere 0 1 := h1 ▸ ⟨z, rfl⟩
    obtain ⟨w, hw, hwz⟩ := this
    rw [← hwz, E.symm_apply_apply]; exact hw
  let ψ₀ : S1 → S1 := fun z => ⟨E.symm (b z), hmem z⟩
  have hψc : Continuous ψ₀ := (E.symm.continuous.comp hb).subtype_mk _
  have hψi : Injective ψ₀ := fun z w h => hi (E.symm.injective (congrArg Subtype.val h))
  have hψs : Surjective ψ₀ := by
    intro w
    have : E w ∈ range b := h1 ▸ ⟨w, w.2, rfl⟩
    obtain ⟨z, hz⟩ := this
    exact ⟨z, Subtype.ext (by simp [ψ₀, hz])⟩
  let ψ : S1 ≃ₜ S1 := (Equiv.ofBijective ψ₀ ⟨hψi, hψs⟩).toHomeomorphOfIsInducing
    (hψc.isClosedEmbedding hψi).isInducing
  have hval : ∀ z : S1, E (coneHomeomorph ψ z.toDisk : ℂ) = b z := fun z => by
    rw [coneHomeomorph_of_norm ψ z.toDisk (norm_coe_S1 z)]
    change E (E.symm (b _)) = _
    rw [E.apply_symm_apply]; rfl
  refine ⟨fun z => E (coneHomeomorph ψ z), E.continuous.comp
    (continuous_subtype_val.comp (coneHomeomorph ψ).continuous), fun z w h =>
    (coneHomeomorph ψ).injective (Subtype.ext (E.injective h)), hval, ?_, fun z => ?_⟩
  · rw [← h3]
    ext x
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, (coneHomeomorph ψ z).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(coneHomeomorph ψ).symm ⟨w, hw⟩, by simp⟩
  · rw [← h1, E.injective.mem_set_image, mem_sphere_zero_iff_norm, norm_coneHomeomorph]

/-- The filled hull of a set contained in a closed convex set lies in that set. -/
theorem filledHull_subset_of_convex {K C : Set ℂ} (hK : K.Nonempty) (hC : Convex ℝ C)
    (hCc : IsClosed C) (h : K ⊆ C) : filledHull K ⊆ C :=
  (filledHull_subset_closedConvexHull hK).trans (closedConvexHull_min h hC hCc)

/-! ### The brick -/

/-- The rectangle `[0, 2] × [0, 1]`. -/
def Brick : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 2 ∧ z.im ∈ Icc (0 : ℝ) 1}

theorem brick_eq : Brick = Complex.reCLM ⁻¹' Icc (0 : ℝ) 2 ∩ Complex.imCLM ⁻¹' Icc (0 : ℝ) 1 := rfl

theorem convex_brick : Convex ℝ Brick := by
  rw [brick_eq]
  exact ((convex_Icc 0 2).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc 0 1).linear_preimage Complex.imCLM.toLinearMap)

theorem isClosed_brick : IsClosed Brick := by
  rw [brick_eq]
  exact (isClosed_Icc.preimage Complex.reCLM.continuous).inter
    (isClosed_Icc.preimage Complex.imCLM.continuous)

theorem isCompact_brick : IsCompact Brick := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_brick
    (isBounded_iff_forall_norm_le.2 ⟨3, fun z hz => ?_⟩)
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]
  linarith [hz.1.2, hz.2.2]

/-- The boundary of the brick as a curve on `[0, 6]`: the right side, the top, the left side, the
bottom, counterclockwise and at unit speed from the lower right corner. -/
def brickLoop (v : ℝ) : ℂ :=
  ⟨2 - max 0 (min (v - 1) 2) + max 0 (min (v - 4) 2), max 0 (min v 1) - max 0 (min (v - 3) 1)⟩

theorem continuous_brickLoop : Continuous brickLoop := by
  have : brickLoop = fun v => ((2 - max 0 (min (v - 1) 2) + max 0 (min (v - 4) 2) : ℝ) : ℂ) +
      ((max 0 (min v 1) - max 0 (min (v - 3) 1) : ℝ) : ℂ) * Complex.I := by
    funext v; apply Complex.ext <;> simp [brickLoop]
  rw [this]; fun_prop

theorem brickLoop_right {v : ℝ} (h : v ∈ Icc (0 : ℝ) 1) : brickLoop v = ⟨2, v⟩ := by
  obtain ⟨h0, h1⟩ := h
  simp only [brickLoop, Complex.mk.injEq]
  constructor
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)),
      max_eq_left ((min_le_left _ _).trans (by linarith))]; ring
  · rw [min_eq_left h1, max_eq_right h0, max_eq_left ((min_le_left _ _).trans (by linarith))]; ring

theorem brickLoop_top {v : ℝ} (h : v ∈ Icc (1 : ℝ) 3) : brickLoop v = ⟨3 - v, 1⟩ := by
  obtain ⟨h0, h1⟩ := h
  simp only [brickLoop, Complex.mk.injEq]
  constructor
  · rw [min_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_left ((min_le_left _ _).trans (by linarith))]; ring
  · rw [min_eq_right h0, max_eq_right zero_le_one,
      max_eq_left ((min_le_left _ _).trans (by linarith))]; ring

theorem brickLoop_left {v : ℝ} (h : v ∈ Icc (3 : ℝ) 4) : brickLoop v = ⟨0, 4 - v⟩ := by
  obtain ⟨h0, h1⟩ := h
  simp only [brickLoop, Complex.mk.injEq]
  constructor
  · rw [min_eq_right (by linarith), max_eq_right (by norm_num),
      max_eq_left ((min_le_left _ _).trans (by linarith))]; ring
  · rw [min_eq_right (by linarith), max_eq_right zero_le_one, min_eq_left (by linarith),
      max_eq_right (by linarith)]; ring

theorem brickLoop_bottom {v : ℝ} (h : v ∈ Icc (4 : ℝ) 6) : brickLoop v = ⟨v - 4, 0⟩ := by
  obtain ⟨h0, h1⟩ := h
  simp only [brickLoop, Complex.mk.injEq]
  constructor
  · rw [min_eq_right (by linarith), max_eq_right (by norm_num), min_eq_left (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_right zero_le_one, min_eq_right (by linarith),
      max_eq_right zero_le_one]; ring

/-- The four sides of the brick on the curve `brickLoop`. -/
theorem brickLoop_cases {v : ℝ} (h : v ∈ Icc (0 : ℝ) 6) :
    (v ∈ Icc (0 : ℝ) 1 ∧ (brickLoop v).re = 2 ∧ (brickLoop v).im = v) ∨
    (v ∈ Icc (1 : ℝ) 3 ∧ (brickLoop v).re = 3 - v ∧ (brickLoop v).im = 1) ∨
    (v ∈ Icc (3 : ℝ) 4 ∧ (brickLoop v).re = 0 ∧ (brickLoop v).im = 4 - v) ∨
    (v ∈ Icc (4 : ℝ) 6 ∧ (brickLoop v).re = v - 4 ∧ (brickLoop v).im = 0) := by
  rcases le_total v 1 with h1 | h1
  · left; rw [brickLoop_right ⟨h.1, h1⟩]; exact ⟨⟨h.1, h1⟩, rfl, rfl⟩
  rcases le_total v 3 with h3 | h3
  · right; left; rw [brickLoop_top ⟨h1, h3⟩]; exact ⟨⟨h1, h3⟩, rfl, rfl⟩
  rcases le_total v 4 with h4 | h4
  · right; right; left; rw [brickLoop_left ⟨h3, h4⟩]; exact ⟨⟨h3, h4⟩, rfl, rfl⟩
  · right; right; right; rw [brickLoop_bottom ⟨h4, h.2⟩]; exact ⟨⟨h4, h.2⟩, rfl, rfl⟩

theorem brickLoop_injOn : InjOn brickLoop (Ico 0 6) := by
  intro v hv w hw h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  have h1 := hv.2
  have h2 := hw.2
  rcases brickLoop_cases ⟨hv.1, hv.2.le⟩ with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
  rcases brickLoop_cases ⟨hw.1, hw.2.le⟩ with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ |
    ⟨a', b', c'⟩ <;>
  rw [b, b'] at hr <;> rw [c, c'] at hi <;> linarith [a.1, a.2, a'.1, a'.2]

/-- The boundary of the brick as a map of the circle. -/
def brickCirc (z : S1) : ℂ := circLift (fun t => brickLoop (6 * Int.fract t)) z

theorem brickCirc_circS (t : ℝ) : brickCirc (circS t) = brickLoop (6 * Int.fract t) :=
  circLift_circS (g := fun t => brickLoop (6 * Int.fract t)) (fun t => by simp) t

theorem brickLoop_zero : brickLoop 0 = ⟨2, 0⟩ := brickLoop_right ⟨le_rfl, zero_le_one⟩

theorem brickLoop_six : brickLoop 6 = ⟨2, 0⟩ := by
  rw [brickLoop_bottom ⟨by norm_num, le_rfl⟩]; norm_num

theorem brickCirc_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    brickCirc (circS t) = brickLoop (6 * t) := by
  rw [brickCirc_circS]
  rcases ht.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨ht.1, h⟩]
  · rw [Int.fract_one, mul_zero, mul_one, brickLoop_zero, brickLoop_six]

theorem continuous_brickCirc : Continuous brickCirc := by
  refine continuous_circLift (g := fun t => brickLoop (6 * Int.fract t)) (fun t => by
    rw [Int.fract_add_one]) ?_
  refine ContinuousOn.comp_fract'' (f := fun s => brickLoop (6 * s)) ?_ ?_
  · exact (continuous_brickLoop.comp (continuous_const.mul continuous_id)).continuousOn
  · simp [brickLoop_zero, brickLoop_six]

theorem injective_brickCirc : Injective brickCirc := by
  refine injective_circLift (g := fun t => brickLoop (6 * Int.fract t)) (fun t => by
    rw [Int.fract_add_one]) fun s hs t ht h => ?_
  simp only at h
  rw [Int.fract_eq_self.2 hs, Int.fract_eq_self.2 ht] at h
  have := brickLoop_injOn ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ h
  linarith

theorem brickLoop_mem {v : ℝ} (h : v ∈ Icc (0 : ℝ) 6) : brickLoop v ∈ Brick := by
  rcases brickLoop_cases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
  exact ⟨⟨by linarith [a.1, a.2], by linarith [a.1, a.2]⟩,
    ⟨by linarith [a.1, a.2], by linarith [a.1, a.2]⟩⟩

theorem frontier_brick_subset : frontier Brick ⊆ range brickCirc := by
  have hopen : IsOpen {z : ℂ | z.re ∈ Ioo (0 : ℝ) 2 ∧ z.im ∈ Ioo (0 : ℝ) 1} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hint : {z : ℂ | z.re ∈ Ioo (0 : ℝ) 2 ∧ z.im ∈ Ioo (0 : ℝ) 1} ⊆ interior Brick :=
    interior_maximal (fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩) hopen
  intro z hz
  have hzB : z ∈ Brick := isClosed_brick.frontier_subset hz
  have hzi : z ∉ interior Brick := hz.2
  have key : ∀ v ∈ Icc (0 : ℝ) 6, brickLoop v = z → z ∈ range brickCirc := fun v hv h =>
    ⟨circS (v / 6), by
      rw [brickCirc_of_mem ⟨by linarith [hv.1], by linarith [hv.2]⟩, ← h]; congr 1; ring⟩
  obtain ⟨⟨a, b⟩, c, d⟩ := hzB
  rcases b.lt_or_eq with b' | b'
  rotate_left
  · exact key z.im ⟨c, by linarith⟩ (by rw [brickLoop_right ⟨c, d⟩, ← b'])
  rcases a.lt_or_eq with a' | a'
  rotate_left
  · exact key (4 - z.im) ⟨by linarith, by linarith⟩ (by
      rw [brickLoop_left ⟨by linarith, by linarith⟩]; apply Complex.ext <;> simp [← a'])
  rcases c.lt_or_eq with c' | c'
  rotate_left
  · exact key (z.re + 4) ⟨by linarith, by linarith⟩ (by
      rw [brickLoop_bottom ⟨by linarith, by linarith⟩]; apply Complex.ext <;> simp [← c'])
  rcases d.lt_or_eq with d' | d'
  · exact absurd (hint ⟨⟨a', b'⟩, c', d'⟩) hzi
  · exact key (3 - z.re) ⟨by linarith, by linarith⟩ (by
      rw [brickLoop_top ⟨by linarith, by linarith⟩]; apply Complex.ext <;> simp [d'])

theorem filledHull_range_brickCirc : filledHull (range brickCirc) = Brick := by
  refine subset_antisymm (filledHull_subset_of_convex ⟨_, circS 0, rfl⟩ convex_brick isClosed_brick
    ?_) (subset_filledHull_of_frontier_subset isCompact_brick.isBounded frontier_brick_subset)
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, ht, h⟩ := exists_circPt 0 (z := z.toDisk) (norm_coe_S1 z)
  have : circS t = z := S1.toDisk_injective h
  rw [zero_add] at ht
  rw [← this, brickCirc_of_mem ⟨ht.1, ht.2.le⟩]
  exact brickLoop_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A parametrization of the brick by the disc with boundary values `brickLoop (6 t)`. -/
theorem exists_brickMap : ∃ β : Disk → ℂ, Continuous β ∧ Injective β ∧ range β = Brick ∧
    (∀ t ∈ Icc (0 : ℝ) 1, β (circPt t) = brickLoop (6 * t)) ∧
    ∀ v ∈ Icc (0 : ℝ) 6, ∀ z, β z = brickLoop v → z = circPt (v / 6) := by
  obtain ⟨β, h1, h2, h3, h4, -⟩ := exists_disk_of_circle continuous_brickCirc injective_brickCirc
  have h5 : ∀ t ∈ Icc (0 : ℝ) 1, β (circPt t) = brickLoop (6 * t) := fun t ht =>
    (h3 _).trans (brickCirc_of_mem ht)
  refine ⟨β, h1, h2, h4.trans filledHull_range_brickCirc, h5, fun v hv z hz => h2 ?_⟩
  rw [h5 _ ⟨by linarith [hv.1], by linarith [hv.2]⟩, hz]; congr 1; ring

theorem brick_right_iff {p : ℂ} (hp : p ∈ Brick) :
    p.re = 2 ↔ ∃ v ∈ Icc (0 : ℝ) 1, brickLoop v = p := by
  constructor
  · intro h
    exact ⟨p.im, hp.2, by rw [brickLoop_right hp.2, ← h]⟩
  · rintro ⟨v, hv, rfl⟩; rw [brickLoop_right hv]

theorem brick_topRight_iff {p : ℂ} (hp : p ∈ Brick) :
    p.im = 1 ∧ 1 ≤ p.re ↔ ∃ v ∈ Icc (1 : ℝ) 2, brickLoop v = p := by
  constructor
  · rintro ⟨h, h'⟩
    have := hp.1.2
    exact ⟨3 - p.re, ⟨by linarith, by linarith⟩, by
      rw [brickLoop_top ⟨by linarith, by linarith⟩]; apply Complex.ext <;> simp [h]⟩
  · rintro ⟨v, hv, rfl⟩
    rw [brickLoop_top ⟨hv.1, by linarith [hv.2]⟩]
    exact ⟨rfl, by change 1 ≤ 3 - v; linarith [hv.2]⟩

theorem brick_topLeft_iff {p : ℂ} (hp : p ∈ Brick) :
    p.im = 1 ∧ p.re ≤ 1 ↔ ∃ v ∈ Icc (2 : ℝ) 3, brickLoop v = p := by
  constructor
  · rintro ⟨h, h'⟩
    have := hp.1.1
    exact ⟨3 - p.re, ⟨by linarith, by linarith⟩, by
      rw [brickLoop_top ⟨by linarith, by linarith⟩]; apply Complex.ext <;> simp [h]⟩
  · rintro ⟨v, hv, rfl⟩
    rw [brickLoop_top ⟨by linarith [hv.1], hv.2⟩]
    exact ⟨rfl, by change 3 - v ≤ 1; linarith [hv.1]⟩

theorem brick_left_iff {p : ℂ} (hp : p ∈ Brick) :
    p.re = 0 ↔ ∃ v ∈ Icc (3 : ℝ) 4, brickLoop v = p := by
  constructor
  · intro h
    have := hp.2
    exact ⟨4 - p.im, ⟨by linarith [this.2], by linarith [this.1]⟩, by
      rw [brickLoop_left ⟨by linarith [this.2], by linarith [this.1]⟩]
      apply Complex.ext <;> simp [h]⟩
  · rintro ⟨v, hv, rfl⟩; rw [brickLoop_left hv]

theorem brick_bottomLeft_iff {p : ℂ} (hp : p ∈ Brick) :
    p.im = 0 ∧ p.re ≤ 1 ↔ ∃ v ∈ Icc (4 : ℝ) 5, brickLoop v = p := by
  constructor
  · rintro ⟨h, h'⟩
    have := hp.1.1
    exact ⟨p.re + 4, ⟨by linarith, by linarith⟩, by
      rw [brickLoop_bottom ⟨by linarith, by linarith⟩]; apply Complex.ext <;> simp [h]⟩
  · rintro ⟨v, hv, rfl⟩
    rw [brickLoop_bottom ⟨hv.1, by linarith [hv.2]⟩]
    exact ⟨rfl, by change v - 4 ≤ 1; linarith [hv.2]⟩

theorem brick_bottomRight_iff {p : ℂ} (hp : p ∈ Brick) :
    p.im = 0 ∧ 1 ≤ p.re ↔ ∃ v ∈ Icc (5 : ℝ) 6, brickLoop v = p := by
  constructor
  · rintro ⟨h, h'⟩
    have := hp.1.2
    exact ⟨p.re + 4, ⟨by linarith, by linarith⟩, by
      rw [brickLoop_bottom ⟨by linarith, by linarith⟩]; apply Complex.ext <;> simp [h]⟩
  · rintro ⟨v, hv, rfl⟩
    rw [brickLoop_bottom ⟨by linarith [hv.1], hv.2⟩]
    exact ⟨rfl, by change 1 ≤ v - 4; linarith [hv.1]⟩

theorem brick_top_iff {p : ℂ} (hp : p ∈ Brick) :
    p.im = 1 ↔ ∃ v ∈ Icc (1 : ℝ) 3, brickLoop v = p := by
  constructor
  · intro h
    have := hp.1
    exact ⟨3 - p.re, ⟨by linarith [this.2], by linarith [this.1]⟩, by
      rw [brickLoop_top ⟨by linarith [this.2], by linarith [this.1]⟩]
      apply Complex.ext <;> simp [h]⟩
  · rintro ⟨v, hv, rfl⟩; rw [brickLoop_top hv]

theorem brick_bottom_iff {p : ℂ} (hp : p ∈ Brick) :
    p.im = 0 ↔ ∃ v ∈ Icc (4 : ℝ) 6, brickLoop v = p := by
  constructor
  · intro h
    have := hp.1
    exact ⟨p.re + 4, ⟨by linarith [this.1], by linarith [this.2]⟩, by
      rw [brickLoop_bottom ⟨by linarith [this.1], by linarith [this.2]⟩]
      apply Complex.ext <;> simp [h]⟩
  · rintro ⟨v, hv, rfl⟩; rw [brickLoop_bottom hv]

/-! ### Four arcs of the circle and the four sides of the brick -/

/-- The breakpoints of the piecewise linear angle map used in `exists_quad`. -/
def quadSeq (x y z : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => x
  | 2 => y
  | 3 => z
  | n + 4 => 1 + n

theorem strictMono_quadSeq {x y z : ℝ} (h1 : 0 < x) (h2 : x < y) (h3 : y < z) (h4 : z < 1) :
    StrictMono (quadSeq x y z) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => exact h1
  | 1 => exact h2
  | 2 => exact h3
  | 3 => simpa [quadSeq] using h4
  | n + 4 => simp only [quadSeq]; push_cast; linarith

/-- **Four consecutive arcs onto the four sides.** For `a < b < c < d < a + 1` there is a
homeomorphism of the closed disc onto the brick carrying the arcs `[a, b]`, `[b, c]`, `[c, d]` and
`[d, a + 1]` of the circle onto the right side, the top, the left side and the bottom. -/
theorem exists_quad {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 1) :
    ∃ θ : Disk → ℂ, Continuous θ ∧ Injective θ ∧ range θ = Brick ∧
      (∀ z, (θ z).re = 2 ↔ ∃ t ∈ Icc a b, circPt t = z) ∧
      (∀ z, (θ z).im = 1 ↔ ∃ t ∈ Icc b c, circPt t = z) ∧
      (∀ z, (θ z).re = 0 ↔ ∃ t ∈ Icc c d, circPt t = z) ∧
      (∀ z, (θ z).im = 0 ↔ ∃ t ∈ Icc d (a + 1), circPt t = z) := by
  obtain ⟨β, h1, h2, h3, h4, h5⟩ := exists_brickMap
  let D : PLData :=
    { m := 4
      a := quadSeq (b - a) (c - a) (d - a)
      b := quadSeq (1 / 6) (1 / 2) (2 / 3)
      m_pos := by norm_num
      a_mono := strictMono_quadSeq (by linarith) (by linarith) (by linarith) (by linarith)
      b_mono := strictMono_quadSeq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      a_zero := rfl
      a_m := by simp [quadSeq]
      b_zero := rfl
      b_m := by simp [quadSeq] }
  let g : AngleMap := (AngleMap.rotate (-a)).trans (AngleMap.pl D)
  have g0 : g a = 0 := by
    have := AngleMap.pl_apply_a D (k := 0) (Nat.zero_le _)
    simpa [g, D, quadSeq] using this
  have g1 : g b = 1 / 6 := by
    have := AngleMap.pl_apply_a D (k := 1) (by simp [D])
    simpa [g, D, quadSeq, sub_eq_add_neg] using this
  have g2 : g c = 1 / 2 := by
    have := AngleMap.pl_apply_a D (k := 2) (by simp [D])
    simpa [g, D, quadSeq, sub_eq_add_neg] using this
  have g3 : g d = 2 / 3 := by
    have := AngleMap.pl_apply_a D (k := 3) (by simp [D])
    simpa [g, D, quadSeq, sub_eq_add_neg] using this
  have g4 : g (a + 1) = 1 := by rw [g.map_add_one, g0, zero_add]
  have hval : ∀ t, g.diskHomeomorph (circPt t) = circPt (g t) := fun t => by
    rw [← polarD_one, ← polarD_one, g.diskHomeomorph_polarD]
  have hB : ∀ z, β (g.diskHomeomorph z) ∈ Brick := fun z => h3 ▸ ⟨_, rfl⟩
  have key : ∀ (s t : ℝ), a ≤ s → t ≤ a + 1 → ∀ z,
      (∃ v ∈ Icc (6 * g s) (6 * g t), brickLoop v = β (g.diskHomeomorph z)) ↔
        ∃ x ∈ Icc s t, circPt x = z := by
    intro s t hs ht z
    have hs' : 0 ≤ g s := g0 ▸ g.strictMono.monotone hs
    have ht' : g t ≤ 1 := g4 ▸ g.strictMono.monotone ht
    constructor
    · rintro ⟨v, hv, hvz⟩
      have := h5 v ⟨by linarith [hv.1], by linarith [hv.2]⟩ _ hvz.symm
      refine ⟨g.symm (v / 6), ⟨?_, ?_⟩, g.diskHomeomorph.injective ?_⟩
      · rw [← g.strictMono.le_iff_le, g.apply_symm_apply]; linarith [hv.1]
      · rw [← g.strictMono.le_iff_le, g.apply_symm_apply]; linarith [hv.2]
      · rw [hval, g.apply_symm_apply, this]
    · rintro ⟨x, hx, rfl⟩
      have e1 := g.strictMono.monotone hx.1
      have e2 := g.strictMono.monotone hx.2
      refine ⟨6 * g x, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hval, h4 _ ⟨by linarith, by linarith⟩]
  refine ⟨β ∘ g.diskHomeomorph, h1.comp g.diskHomeomorph.continuous,
    h2.comp g.diskHomeomorph.injective, ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [g.diskHomeomorph.surjective.range_comp, h3]
  · rw [← key a b le_rfl (by linarith), comp_apply, brick_right_iff (hB z), g0, g1]; norm_num
  · rw [← key b c hab.le (by linarith), comp_apply, brick_top_iff (hB z), g1, g2]; norm_num
  · rw [← key c d (by linarith) hda.le, comp_apply, brick_left_iff (hB z), g2, g3]; norm_num
  · rw [← key d (a + 1) (by linarith) le_rfl, comp_apply, brick_bottom_iff (hB z), g3, g4]
    norm_num

end TopComb.Surface
