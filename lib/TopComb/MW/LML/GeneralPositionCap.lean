module

public import TopComb.MW.LML.GeneralPositionSweep
public import TopComb.Unknot.ColumnPair

@[expose] public section

/-!
# Trimming the moving cap

The collar can be shortened to any prescribed height strictly between the
cut wall and the raised boundary. This leaves a disk wholly clear of the
closed cut. The remaining prisms can therefore be made thin both parallel
and normal to the wall.
-/

noncomputable section

open Set Metric Geometry

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {C : CutCoordinates D}
    {P : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}

theorem stripMap_axis (C : CutCoordinates D) (a b : ℝ) (q : (Fin nr → ℝ) × ℝ) :
    stripMap (C.map (b,0)) (C.map (a,0)) q = (q.1,C.map (b + q.2 * (a-b),0)) := by
  rw [stripMap_apply, ← C.map.map_sub, ← C.map.map_smul, ← C.map.map_add]
  congr 2
  ext <;> simp

/-- The wall defining function is positive off the top and has strictly
negative derivative along the sweep toward that top. -/
theorem stripMap_wallHeight (C : CutCoordinates D) (b : ℝ) (q : (Fin nr → ℝ) × ℝ) :
    (C.map.symm (stripMap (C.map (b,0)) (C.map (1/2,0)) q).2).1 - 1/2 =
      (b - 1/2) * (1 - q.2) := by
  rw [stripMap_axis, C.map.symm_apply_apply]
  ring

theorem mem_axisStrip {S : Set (Fin nr → ℝ)} {a b : ℝ} (hab : a < b)
    {p : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)} :
    p ∈ descendingStrip S (C.map (b,0)) (C.map (a,0)) ↔
      p.1 ∈ S ∧ ∃ r ∈ Icc a b, p.2 = C.map (r,0) := by
  rw [← image_stripMap]
  constructor
  · rintro ⟨q,⟨hx,ht⟩,rfl⟩
    rw [stripMap_axis]
    exact ⟨hx,_,⟨by nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hab.le)],
      by nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hab.le)]⟩,rfl⟩
  · rintro ⟨hx,r,hr,he⟩
    let t := (b-r)/(b-a)
    have hpos := sub_pos.2 hab
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 hr.2) hpos.le,
      (div_le_one hpos).2 (by linarith [hr.1])⟩
    refine ⟨(p.1,t),⟨hx,ht⟩,Prod.ext rfl ?_⟩
    have hl : b + t * (a-b) = r := by
      dsimp [t]
      field_simp
      ring
    rw [stripMap_axis, he]
    change C.map (b + t * (a-b),0) = C.map (r,0)
    rw [hl]

private theorem axis_not_mem_cut {r : ℝ} (hr : 1/2 < r) : C.map (r,0) ∉ C.closedCut := by
  rintro ⟨z,hz,he⟩
  have h := C.map.injective he
  exact hr.not_ge (h ▸ hz).1.2

namespace RaisedMovingCap

variable (R : RaisedMovingCap C P)

/-- Cap enlarged up to the intermediate height. -/
def trimmed (h : ℝ) : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) :=
  R.cap ∪ descendingStrip (D.u '' CubeBd (k+1)) (C.map (R.height,0)) (C.map (h,0))

private theorem nested_strip {a b c : ℝ} (hab : a<b) (hbc : b<c) (S : Set (Fin nr → ℝ)) :
    descendingStrip S (C.map (c,0)) (C.map (a,0)) =
      descendingStrip S (C.map (c,0)) (C.map (b,0)) ∪
        descendingStrip S (C.map (b,0)) (C.map (a,0)) := by
  ext p
  rw [mem_union,mem_axisStrip (hab.trans hbc),mem_axisStrip hbc,mem_axisStrip hab]
  constructor
  · rintro ⟨hx,r,hr,he⟩
    rcases le_total b r with h | h
    · exact Or.inl ⟨hx,r,⟨h,hr.2⟩,he⟩
    · exact Or.inr ⟨hx,r,⟨hr.1,h⟩,he⟩
  · rintro (⟨hx,r,hr,he⟩ | ⟨hx,r,hr,he⟩)
    · exact ⟨hx,r,⟨hab.le.trans hr.1,hr.2⟩,he⟩
    · exact ⟨hx,r,⟨hr.1,hr.2.trans hbc.le⟩,he⟩

theorem split {h : ℝ} (ha : 1/2<h) (hb : h<R.height) :
    P = R.trimmed h ∪ descendingStrip (D.u '' CubeBd (k+1)) (C.map (h,0)) (C.map (1/2,0)) := by
  exact R.moving_eq.trans (by rw [nested_strip ha hb,trimmed,union_assoc])

theorem trimmed_ball_boundary {h : ℝ} (ha : 1/2<h) (hb : h<R.height) :
    IsPLBallE (k+1) (R.trimmed h) ∧ plBoundary (k+1) (R.trimmed h) =
      (D.u '' CubeBd (k+1)) ×ˢ {C.map (h,0)} := by
  apply attach_straightStrip R.cap_ball R.cap_boundary
  · refine Subset.antisymm ?_ ?_
    · intro p hp
      apply R.collar_trace.subset
      refine ⟨hp.1,?_⟩
      rw [nested_strip ha hb]
      exact Or.inl hp.2
    · rintro p ⟨hx,hz⟩
      refine ⟨plBoundary_subset _ _ (R.cap_boundary.symm ▸ (show p ∈ _ ×ˢ _ from ⟨hx,hz⟩)), ?_⟩
      exact (mem_axisStrip hb).2 ⟨hx,R.height,⟨hb.le,le_rfl⟩,mem_singleton_iff.1 hz⟩
  · exact fun he => hb.ne (congrArg Prod.fst (C.map.injective he))

theorem trimmed_clear {h : ℝ} (ha : 1/2<h) (hb : h<R.height) :
    ∀ p ∈ R.trimmed h, p.2 ∉ C.closedCut := by
  rintro p (hk|hs)
  · exact R.cap_clear p hk
  · obtain ⟨_,r,hr,he⟩ := (mem_axisStrip hb).1 hs
    rw [he]
    exact axis_not_mem_cut (ha.trans_le hr.1)

theorem trimmed_trace {h : ℝ} (ha : 1/2<h) (hb : h<R.height) :
    R.trimmed h ∩ descendingStrip (D.u '' CubeBd (k+1)) (C.map (h,0)) (C.map (1/2,0)) =
      (D.u '' CubeBd (k+1)) ×ˢ {C.map (h,0)} := by
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hk|hj,hs⟩
    · have hfull : p ∈ descendingStrip (D.u '' CubeBd (k+1)) (C.map (R.height,0)) (C.map (1/2,0)) := by
        rw [nested_strip ha hb]; exact Or.inr hs
      have hz := mem_singleton_iff.1 (R.collar_trace.subset ⟨hk,hfull⟩).2
      obtain ⟨_,r,hr,he⟩ := (mem_axisStrip ha).1 hs
      have hrh : r = R.height := congrArg Prod.fst (C.map.injective (he.symm.trans hz))
      exact (hb.not_ge (hrh ▸ hr.2)).elim
    · obtain ⟨hx,r,hr,he⟩ := (mem_axisStrip hb).1 hj
      obtain ⟨_,s,hs,he'⟩ := (mem_axisStrip ha).1 hs
      have hrs := congrArg Prod.fst (C.map.injective (he.symm.trans he'))
      change r = s at hrs
      subst s
      exact ⟨hx, by rwa [show h = r from le_antisymm hr.1 hs.2]⟩
  · rintro p ⟨hx,hz⟩
    have he := mem_singleton_iff.1 hz
    exact ⟨Or.inr ((mem_axisStrip hb).2 ⟨hx,h,⟨le_rfl,hb.le⟩,he⟩),
      (mem_axisStrip ha).2 ⟨hx,h,⟨ha.le,le_rfl⟩,he⟩⟩

/-- For any chosen triangulation of the seam and any smaller height, the
moving disk sweeps off the wall to a PL ball disjoint from the closed cut. -/
theorem collapsesIn_trimmed (L : SimplicialComplex ℝ (Fin nr → ℝ)) (hL : L.faces.Finite)
    (hS : L.space = D.u '' CubeBd (k+1)) {h : ℝ} (ha : 1/2<h) (hb : h<R.height) :
    CollapsesIn (StripPrism L (C.map (h,0)) (C.map (1/2,0))) P (R.trimmed h) := by
  have hne : C.map (1/2,0) ≠ C.map (h,0) :=
    fun he => ha.ne (congrArg Prod.fst (C.map.injective he))
  have hcol := collapsesIn_straightStrip L hL hne
    (R.trimmed_ball_boundary ha hb).1.isCompactPolyhedron'.isClosed (by rw [hS]; exact R.trimmed_trace ha hb)
  rw [hS] at hcol
  exact (congrArg (fun Z => CollapsesIn (StripPrism L (C.map (h,0)) (C.map (1/2,0))) Z (R.trimmed h))
    (R.split ha hb)).mpr hcol

end RaisedMovingCap
end TopComb.MW.LML
