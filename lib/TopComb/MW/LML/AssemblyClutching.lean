module

public import TopComb.MW.LML.MovingFraming

@[expose] public section

/-!
# Realization of a null framing concordance on the model disk

The moving disk already contains a product collar, running from the seam at height
`1/2` to the lid at height `2`. A PL concordance of the rim change to the identity
therefore extends over the disk by the identity on the lid. A concordance may move
points between height levels in the interior of the collar.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel TopComb.UKCollar

variable {k q ca β : ℕ}

/-- Transverse coordinates of the moving disk in its given model. -/
def movingFiber (q ca β : ℕ) : Set ((Fin q → ℝ) × (Fin ca → ℝ) × (Fin β → ℝ)) :=
  closedBall 0 2 ×ˢ (closedBall 0 2 ×ˢ {0})

/-- The actual collar of the rim of the upper moving disk. -/
def cupSide (k q ca β : ℕ) : Set (Pt k q ca β) :=
  Icc (1/2) 2 ×ˢ (CubeBd (k+1) ×ˢ movingFiber q ca β)

/-- The entire flat lid of the disk, including its meeting with the collar. -/
def cupLid (k q ca β : ℕ) : Set (Pt k q ca β) :=
  {(2 : ℝ)} ×ˢ (Cube (k+1) ×ˢ movingFiber q ca β)

/-- The rim where the upper disk is attached to the lower sheet chart. -/
def cupRim (k q ca β : ℕ) : Set (Pt k q ca β) :=
  upperMoving k q ca β ∩ {z | z.s = 1/2}

private theorem poly_movingFiber : IsCompactPolyhedron (movingFiber q ca β) := by
  have h0 : IsCompactPolyhedron ({0} : Set (Fin β → ℝ)) := by
    simpa using isCompactPolyhedron_convexHull_finset ({0} : Finset (Fin β → ℝ))
  exact isCompactPolyhedron_prod (isCell_closedBall_zero 2).isCompactPolyhedron
    (isCompactPolyhedron_prod (isCell_closedBall_zero 2).isCompactPolyhedron h0)

private theorem poly_side : IsCompactPolyhedron (cupSide k q ca β) :=
  isCompactPolyhedron_prod (isCompactPolyhedron_Icc _ _)
    (isCompactPolyhedron_prod (TopComb.MW.L4.isCompactPolyhedron_sphere _) poly_movingFiber)

private theorem poly_lid : IsCompactPolyhedron (cupLid k q ca β) := by
  have h : IsCompactPolyhedron ({2} : Set ℝ) := by
    simpa using isCompactPolyhedron_convexHull_finset ({2} : Finset ℝ)
  exact isCompactPolyhedron_prod h
    (isCompactPolyhedron_prod (isCell_closedBall_zero 1).isCompactPolyhedron poly_movingFiber)

private theorem fiber_iff (z : Pt k q ca β) : z.2.2 ∈ movingFiber q ca β ↔ z.w ≤ 2 ∧ z.b = 0 := by
  change (z.y ∈ closedBall 0 2 ∧ z.a ∈ closedBall 0 2 ∧ z.b ∈ {0}) ↔ _
  simp only [mem_closedBall_zero_iff, mem_singleton_iff, Pt.w, max_le_iff, and_assoc]

theorem cupSide_union_lid : cupSide k q ca β ∪ cupLid k q ca β = upperMoving k q ca β := by
  ext z
  rw [upperMoving_iff]
  change ((z.s ∈ Icc (1/2) 2 ∧ z.x ∈ CubeBd (k+1) ∧ z.2.2 ∈ movingFiber q ca β) ∨
    (z.s = 2 ∧ z.x ∈ Cube (k+1) ∧ z.2.2 ∈ movingFiber q ca β)) ↔ _
  rw [fiber_iff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro (⟨hs, hx, hw, hb⟩ | ⟨hs, hx, hw, hb⟩)
    · exact ⟨Or.inr ⟨hx, 2-z.s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring⟩, hw, hb⟩
    · exact ⟨Or.inl ⟨hx, hs⟩, hw, hb⟩
  · rintro ⟨(⟨hx, hs⟩ | ⟨hx, r, hr, hs⟩), hw, hb⟩
    · exact Or.inr ⟨hs, hx, hw, hb⟩
    · change z.s = 2 - 1 * r at hs
      exact Or.inl ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, hx, hw, hb⟩

theorem cupRim_sub_side : cupRim k q ca β ⊆ cupSide k q ca β := by
  rintro z ⟨hz, hs⟩
  rw [← cupSide_union_lid] at hz
  rcases hz with h | h
  · exact h
  · have he : z.s = 2 := h.1
    exact False.elim (by change z.s = 1/2 at hs; linarith)

/-- A null concordance of a rim framing change is fixed at its inner end. Both end
conditions prescribe values on the whole ribbon, including its transverse boundary. -/
structure CupConcordance (δ : PLEquiv (cupRim k q ca β) (cupRim k q ca β)) where
  equiv : PLEquiv (cupSide k q ca β) (cupSide k q ca β)
  outer : ∀ z (hz : z ∈ cupRim k q ca β),
    (equiv.toHomeomorph ⟨z, cupRim_sub_side hz⟩ : Pt k q ca β) = δ.toHomeomorph ⟨z,hz⟩
  inner : ∀ z (hz : z ∈ cupSide k q ca β), z.s = 2 →
    (equiv.toHomeomorph ⟨z,hz⟩ : Pt k q ca β) = z

/-- Glue the identity on the lid to the given concordance on the collar. -/
theorem extends_upperMoving_of_concordance {δ : PLEquiv (cupRim k q ca β) (cupRim k q ca β)}
    (C : CupConcordance δ) :
    ∃ Φ : PLEquiv (upperMoving k q ca β) (upperMoving k q ca β),
      (∀ z (hz : z ∈ cupRim k q ca β),
        (Φ.toHomeomorph ⟨z,hz.1⟩ : Pt k q ca β) = δ.toHomeomorph ⟨z,hz⟩) ∧
      ∀ z (hz : z ∈ cupLid k q ca β),
        (Φ.toHomeomorph ⟨z,cupSide_union_lid ▸ Or.inr hz⟩ : Pt k q ca β) = z := by
  have ha : ∀ z (hs : z ∈ cupSide k q ca β) (hl : z ∈ cupLid k q ca β),
      (C.equiv.toHomeomorph ⟨z,hs⟩ : Pt k q ca β) = (PLEquiv.refl _).toHomeomorph ⟨z,hl⟩ :=
    fun z hs hl => C.inner z hs hl.1
  obtain ⟨e, hside, hlid⟩ := PLEquiv.exists_union poly_side poly_lid C.equiv (PLEquiv.refl _)
    ha (fun z hz => ⟨z, hz.1, hz.2, (C.inner z hz.1 hz.2.1).symm⟩)
  refine ⟨e.cast cupSide_union_lid cupSide_union_lid, fun z hz => ?_, fun z hz => ?_⟩
  · rw [PLEquiv.cast_apply, hside z (cupRim_sub_side hz), C.outer z hz]
  · rw [PLEquiv.cast_apply, hlid z hz]
    rfl

theorem upperCupEquiv_mapsRim : (upperCupEquiv (k := k) (q := q) (ca := ca) (β := β)).MapsPair
    (diskRim k (q+ca)) (cupRim k q ca β) := by
  intro z
  let u := upperCupEquiv (k := k) (q := q) (ca := ca) (β := β)
  have m := upperCupEquiv_apply (β := β) (q := q) (ca := ca) z
  have h : (u.toHomeomorph z : Pt k q ca β).s = 1/2 ↔ z.val.1 ∈ CubeBd (k+1) := by
    have hs : (u.toHomeomorph z : Pt k q ca β).s = (upperCupMap (k := k) (q := q) (ca := ca) (β := β) z.val).s :=
      congrArg Pt.s m
    rw [hs]
    exact upperCupMap_seam_iff (k := k) (q := q) (ca := ca) (β := β) z.val z.2.1
  exact ⟨fun hz => ⟨h.1 hz.2, z.2.2⟩, fun hz => ⟨(u.toHomeomorph z).2, h.2 hz.1⟩⟩

/-- The disk-product coordinates on the moving rim. -/
def cupRimEquiv : PLEquiv (diskRim k (q+ca)) (cupRim k q ca β) :=
  upperCupEquiv.restrictPair diskRim_subset inter_subset_left upperCupEquiv_mapsRim

theorem cupRimEquiv_apply (z : diskRim k (q+ca)) :
    ((cupRimEquiv (β := β)).toHomeomorph z : Pt k q ca β) =
      (upperCupEquiv (k := k) (q := q) (ca := ca) (β := β)).toHomeomorph
        ⟨z, diskRim_subset z.2⟩ :=
  PLEquiv.restrictPair_apply _ _ _ _ _

/-- In unit disk-product coordinates, a concordance to the identity gives an automorphism
of the entire product whose restriction is exactly the input framing change. -/
theorem extends_diskProduct_of_concordance
    (δ : PLEquiv (diskRim k (q+ca)) (diskRim k (q+ca)))
    (C : CupConcordance (((cupRimEquiv (β := β)).symm.trans δ).trans cupRimEquiv)) :
    RimExtends δ := by
  obtain ⟨Φ, hΦ, _⟩ := extends_upperMoving_of_concordance C
  let u := upperCupEquiv (k := k) (q := q) (ca := ca) (β := β)
  let r := cupRimEquiv (k := k) (q := q) (ca := ca) (β := β)
  refine ⟨(u.trans Φ).trans u.symm, fun z => ?_⟩
  let w := r.toHomeomorph z
  have h := hΦ w w.2
  change (Φ.toHomeomorph ⟨(w : Pt k q ca β), w.2.1⟩ : Pt k q ca β) =
    r.toHomeomorph (δ.toHomeomorph (r.toHomeomorph.symm w)) at h
  rw [show r.toHomeomorph.symm w = z from r.toHomeomorph.symm_apply_apply z] at h
  have hw : (w : Pt k q ca β) = u.toHomeomorph ⟨z, diskRim_subset z.2⟩ := cupRimEquiv_apply z
  have hw' : (⟨(w : Pt k q ca β), w.2.1⟩ : upperMoving k q ca β) =
      u.toHomeomorph ⟨z, diskRim_subset z.2⟩ := Subtype.ext hw
  rw [hw'] at h
  let y : Cube (k+1) ×ˢ Cube (q+ca) := ⟨δ.toHomeomorph z, diskRim_subset (δ.toHomeomorph z).2⟩
  have h' : Φ.toHomeomorph (u.toHomeomorph ⟨z, diskRim_subset z.2⟩) = u.toHomeomorph y :=
    Subtype.ext (h.trans (cupRimEquiv_apply (δ.toHomeomorph z)))
  exact congrArg Subtype.val ((congrArg u.toHomeomorph.symm h').trans (u.toHomeomorph.symm_apply_apply y))

end TopComb.MW.LinearFrame.LML
