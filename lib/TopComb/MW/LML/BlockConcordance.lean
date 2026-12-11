module

public import TopComb.MW.LML.AssemblyClutching
public import TopComb.MW.LML.BlockFraming

@[expose] public section

/-!
# A standard PL concordance realizes the boundary framing exactly

The side of the moving disk is a cylinder over its normalized rim. Its time coordinate
runs linearly from height `1/2` to `2`. Transporting a concordance along this cylinder
makes it a concordance on the actual cup. Gluing the lid then extends the rim change.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel UKCollar

variable {k q ca β p : ℕ}

/-- The usual closed concordance cylinder in disk-product coordinates. -/
abbrev rimCylinder (k p : ℕ) : Set (ℝ × (Fin (k + 1) → ℝ) × (Fin p → ℝ)) :=
  Icc (0 : ℝ) 1 ×ˢ diskRim k p

abbrev rimStart (x : diskRim k p) : rimCylinder k p := ⟨(0, x.val), ⟨le_rfl, zero_le_one⟩, x.property⟩

abbrev rimEnd (x : diskRim k p) : rimCylinder k p := ⟨(1, x.val), ⟨zero_le_one, le_rfl⟩, x.property⟩

/-- A PL concordance from the given rim change to the identity. The interior of the cylinder
need not be level-preserving. -/
structure RimConcordance (δ : PLEquiv (diskRim k p) (diskRim k p)) where
  equiv : PLEquiv (rimCylinder k p) (rimCylinder k p)
  start : ∀ x, equiv.toHomeomorph (rimStart x) = rimStart (δ.toHomeomorph x)
  finish : ∀ x, equiv.toHomeomorph (rimEnd x) = rimEnd x

/-- A point of the normalized collar in the real surgery coordinates. -/
def collarMap (z : ℝ × Wsp k q ca) : Pt k q ca β :=
  toPt (1 / 2 + (3 / 2) * z.1) z.2.1 ((2 : ℝ) • z.2.2)

private def collarLinear : (ℝ × Wsp k q ca) →ₗ[ℝ] Pt k q ca β where
  toFun z := toPt ((3 / 2) * z.1) z.2.1 ((2 : ℝ) • z.2.2)
  map_add' z z' := by
    change toPt ((3 / 2) * (z.1 + z'.1)) _ ((2 : ℝ) • (z.2.2 + z'.2.2)) = _
    rw [mul_add, smul_add]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by simp [toPt]))))
  map_smul' t z := by
    change toPt ((3 / 2) * (t * z.1)) _ ((2 : ℝ) • t • z.2.2) = _
    rw [smul_comm (2 : ℝ) t, show (3 / 2) * (t * z.1) = t * ((3 / 2) * z.1) by ring]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by simp [toPt]))))

theorem isPLOn_collarMap : TauCeti.IsPLOn (collarMap (k := k) (q := q) (ca := ca) (β := β)) univ := by
  let u : Pt k q ca β := (1 / 2, 0, 0, 0, 0)
  have h := isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (ℝ × Wsp k q ca) u +
    (collarLinear (k := k) (q := q) (ca := ca) (β := β)).toContinuousLinearMap.toContinuousAffineMap) univ
  refine h.congr fun z _ => ?_
  change (1 / 2 + 3 / 2 * z.1, _, _, _, (0 : Fin β → ℝ)) = (1 / 2 + 3 / 2 * z.1, 0 + z.2.1,
    0 + (split ((2 : ℝ) • z.2.2)).1, 0 + (split ((2 : ℝ) • z.2.2)).2, 0 + 0)
  simp

theorem collarMap_inj : Function.Injective (collarMap (k := k) (q := q) (ca := ca) (β := β)) := by
  intro z z' h
  simp only [collarMap, toPt, Prod.mk.injEq] at h
  obtain ⟨hs, hx, hy, ha, _⟩ := h
  exact Prod.ext (by linarith) (Prod.ext hx (smul_right_injective _ two_ne_zero (injective_split (Prod.ext hy ha))))

theorem image_collarMap : collarMap '' rimCylinder k (q + ca) = cupSide k q ca β := by
  ext z
  constructor
  · rintro ⟨⟨t, x, u⟩, ⟨ht, hx, hu⟩, rfl⟩
    have h : max ‖(split ((2 : ℝ) • u)).1‖ ‖(split ((2 : ℝ) • u)).2‖ ≤ 2 := by
      rw [norm_split_eq, norm_smul, Real.norm_ofNat]
      linarith [mem_closedBall_zero_iff.1 hu]
    refine ⟨⟨?_, ?_⟩, hx, mem_closedBall_zero_iff.2 (max_le_iff.1 h).1,
      mem_closedBall_zero_iff.2 (max_le_iff.1 h).2, rfl⟩
    · change 1 / 2 ≤ 1 / 2 + 3 / 2 * t
      linarith [ht.1]
    · change 1 / 2 + 3 / 2 * t ≤ 2
      linarith [ht.2]
  · obtain ⟨s,x,y,a,b⟩ := z
    rintro ⟨hs, hx, hy, ha, hb⟩
    have hb' : b = 0 := hb
    subst b
    let u := Fin.append y a
    have hu : ‖u‖ ≤ 2 := by
      rw [show u = Fin.append y a from rfl, ← norm_split_eq, split_append]
      exact max_le (mem_closedBall_zero_iff.1 hy) (mem_closedBall_zero_iff.1 ha)
    have h2 : (2 : ℝ) • (1 / 2 : ℝ) • u = u := by rw [smul_smul]; norm_num
    refine ⟨((s - 1 / 2) * (2 / 3), x, (1 / 2 : ℝ) • u), ⟨⟨?_, ?_⟩, hx, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · change 0 ≤ (s - 1 / 2) * (2 / 3)
      linarith [hs.1]
    · change (s - 1 / 2) * (2 / 3) ≤ 1
      linarith [hs.2]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
    · simp only [collarMap, toPt, h2]
      rw [show u = Fin.append y a from rfl, split_append,
        show 1 / 2 + (3 / 2) * ((s - 1 / 2) * (2 / 3)) = s by ring]

/-- The normalized PL collar coordinates on the actual side of the cup. -/
def collarEquiv : PLEquiv (rimCylinder k (q + ca)) (cupSide k q ca β) :=
  PLEquiv.ofInjOn' (isCompactPolyhedron_prod (isCompactPolyhedron_Icc _ _)
    (isCompactPolyhedron_prod (TopComb.MW.L4.isCompactPolyhedron_sphere _) (isCell_closedBall_zero 1).isCompactPolyhedron))
    (isPLOn_collarMap.mono (subset_univ _)) collarMap_inj.injOn image_collarMap

theorem collarEquiv_apply (z : rimCylinder k (q + ca)) :
    ((collarEquiv (β := β)).toHomeomorph z : Pt k q ca β) = collarMap z.val :=
  PLEquiv.ofInjOn'_apply _ _ _ _ _

theorem collarEquiv_start (x : diskRim k (q + ca)) :
    ((collarEquiv (β := β)).toHomeomorph (rimStart x) : Pt k q ca β) = (cupRimEquiv (β := β)).toHomeomorph x := by
  rw [collarEquiv_apply, cupRimEquiv_apply, upperCupEquiv_apply, upperCupMap_rim x.property.1]
  simp only [collarMap, mul_zero, add_zero]

/-- Transfer a normalized concordance to the cylinder already embedded in the cup model. -/
def RimConcordance.onCup {δ : PLEquiv (diskRim k (q+ca)) (diskRim k (q+ca))} (C : RimConcordance δ) :
    CupConcordance (((cupRimEquiv (β := β)).symm.trans δ).trans cupRimEquiv) := by
  let e := collarEquiv (k := k) (q := q) (ca := ca) (β := β)
  let r := cupRimEquiv (k := k) (q := q) (ca := ca) (β := β)
  refine ⟨(e.symm.trans C.equiv).trans e, ?_, ?_⟩
  · intro z hz
    let x := r.toHomeomorph.symm ⟨z,hz⟩
    have he : e.toHomeomorph (rimStart x) = ⟨z,cupRim_sub_side hz⟩ := Subtype.ext
      ((collarEquiv_start x).trans (congrArg Subtype.val (r.toHomeomorph.apply_symm_apply ⟨z,hz⟩)))
    change (e.toHomeomorph (C.equiv.toHomeomorph (e.toHomeomorph.symm _)) : Pt k q ca β) = r.toHomeomorph (δ.toHomeomorph x)
    rw [← he, Homeomorph.symm_apply_apply, C.start]
    exact collarEquiv_start _
  · intro z hz hs
    let w := e.toHomeomorph.symm ⟨z,hz⟩
    let x : diskRim k (q+ca) := ⟨w.val.2, w.property.2⟩
    have he : collarMap (β := β) w.val = z := (collarEquiv_apply w).symm.trans
      (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply ⟨z,hz⟩))
    have ht : 1 / 2 + (3 / 2) * w.val.1 = 2 := (congrArg Pt.s he).trans hs
    have hw : w = rimEnd x := Subtype.ext (Prod.ext (by linarith) rfl)
    change (e.toHomeomorph (C.equiv.toHomeomorph w) : Pt k q ca β) = z
    rw [hw, C.finish, ← hw]
    exact congrArg Subtype.val (e.toHomeomorph.apply_symm_apply ⟨z,hz⟩)

/-- A null PL concordance on the standard product cylinder realizes a pointwise extension. -/
theorem RimConcordance.extends {δ : PLEquiv (diskRim k p) (diskRim k p)} (C : RimConcordance δ) :
    RimExtends δ :=
  extends_diskProduct_of_concordance (q := p) (ca := 0) (β := 0) δ (RimConcordance.onCup (q := p) (ca := 0) C)

/-- A concordance realization of the rank-stability correction suffices for the compact-rim
stability input consumed by LML. -/
theorem blockRimStability_of_concordances
    (stable : ∀ (k q ca : ℕ), k + 2 ≤ q - 1 → ∀ c : RayCoordinates q, ∀ δ : BlockRim k (q+ca),
      ∃ a : BlockRim k (q-1), Nonempty (RimConcordance (((c.change a.radiusChange).onDiskRim ca).trans δ.val))) :
    BlockRimStabilityStmt := by
  intro k q ca hq c δ
  obtain ⟨a, ⟨C⟩⟩ := stable k q ca hq c δ
  exact ⟨a, C.extends⟩

end TopComb.MW.LinearFrame.LML
