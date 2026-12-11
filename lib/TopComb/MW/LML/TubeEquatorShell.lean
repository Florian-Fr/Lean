module

public import TopComb.MW.LML.TubeEquatorGauge
public import TopComb.MW.LML.BlockHorn
public import TopComb.MW.PLB.Support

@[expose] public section

/-!
# The compact cup at the equatorial clutching map

Parametrize the small transverse sphere over the disk and its shell over the
boundary by one copy of the disk times the unit transverse sphere. The whole
outer edge maps by the literal north inclusion.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeEquator

open Set Metric TauCeti UKCollar TopComb.MW.LML.BlockHorn

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "W" => fun k m : ℕ => V (k+1) × V m

private theorem hornChart (k : ℕ) :
    ∃ e : PLEquiv (Cube (k+1)) (horn (k+1) (Cube (k+1))), ∀ z : Cube (k+1),
      z.val ∈ CubeBd (k+1) → (e.toHomeomorph z).val = (z.val,1) := by
  let B := Cube (k+1)
  have hb := isPLBall_closedBall (k+1)
  obtain ⟨hH,bd⟩ := horn_ball_boundary hb
  let b := (projectLevel (plBoundary (k+1) B) 1).symm
  let v := b.cast rfl bd.symm
  obtain ⟨e,he⟩ := PLEquiv.exists_extend_plBoundary hb hH v
  refine ⟨e,fun z hz => ?_⟩
  have on : z.val ∈ plBoundary (k+1) B := (plBoundary_closedBall _).symm ▸ hz
  exact (he _ on).trans (PLEquiv.cast_apply _ _ _ ⟨_,on⟩)

private abbrev ShellSource (k m : ℕ) := (V (k+1) × ℝ) × V m

private def shellHeight (r t : ℝ) := r+(1-r)*t

private theorem shellHeight_mem {r t : ℝ} (h1 : r < 1) (ht : t ∈ times) : shellHeight r t ∈ Icc r 1 := by
  unfold shellHeight
  exact ⟨by nlinarith [ht.1],by nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 ht.2)]⟩

private def shellBand (k m : ℕ) (r : ℝ) (z : ShellSource k m) : W k m :=
  (z.1.1,cubeShellMap r (z.2,shellHeight r z.1.2))

private theorem shellBand_pl (k m : ℕ) (r : ℝ) : TauCeti.IsPLOn (shellBand k m r) univ := by
  let p := (ContinuousLinearMap.fst ℝ (V (k+1) × ℝ) (V m)).toContinuousAffineMap
  have x := isPLOn_continuousAffineMap ((ContinuousLinearMap.fst ℝ (V (k+1)) ℝ).toContinuousAffineMap.comp p) univ
  have t := isPLOn_continuousAffineMap ((ContinuousLinearMap.snd ℝ (V (k+1)) ℝ).toContinuousAffineMap.comp p) univ
  have y := isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (V (k+1) × ℝ) (V m)).toContinuousAffineMap univ
  exact x.prodMk ((isPLOn_cubeShellMap r).comp (y.prodMk (isPLOn_add (isPLOn_const' r univ)
    (isPLOn_const_mul t (1-r)))) (mapsTo_univ _ _))

private theorem exists_shellBand (k m : ℕ) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    ∃ e : PLEquiv (horn (k+1) (Cube (k+1)) ×ˢ CubeBd m)
      ((Cube (k+1) ×ˢ sphere (0 : V m) r) ∪ (CubeBd (k+1) ×ˢ cubeShell m r)),
      ∀ z, (e.toHomeomorph z).val = shellBand k m r z := by
  let H := horn (k+1) (Cube (k+1))
  let S := H ×ˢ CubeBd m
  have law := cubeShell_inverseLaws m r hr
  have args (z : ShellSource k m) (hz : z ∈ S) : (z.2,shellHeight r z.1.2) ∈ CubeBd m ×ˢ Icc r 1 :=
    ⟨hz.2,shellHeight_mem h1 (horn_subset hz.1).2⟩
  have inj : InjOn (shellBand k m r) S := by
    intro x hx y hy e
    have ex : x.1.1 = y.1.1 := congrArg (fun p : W k m => p.1) e
    have ey : (x.2,shellHeight r x.1.2) = (y.2,shellHeight r y.1.2) :=
      (law.2.2.1 (args x hx)).symm.trans ((congrArg (cubeShellInverse r) (congrArg Prod.snd e)).trans (law.2.2.1 (args y hy)))
    have eh := congrArg (fun p : V m × ℝ => p.2) ey
    change r+(1-r)*x.1.2 = r+(1-r)*y.1.2 at eh
    exact Prod.ext (Prod.ext ex (mul_left_cancel₀ (sub_ne_zero.2 h1.ne') (add_left_cancel eh))) (congrArg Prod.fst ey)
  have im : shellBand k m r '' S = (Cube (k+1) ×ˢ sphere (0 : V m) r) ∪ CubeBd (k+1) ×ˢ cubeShell m r := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      rcases hw.1 with h | h
      · refine Or.inl ⟨h.1,mem_sphere_zero_iff_norm.2 ?_⟩
        have e := norm_cubeShellMap hr (args w hw).2 (⟨w.2,hw.2⟩ : CubeBd m)
        exact e.trans (by simp [shellHeight,show w.1.2=0 from h.2])
      · exact Or.inr ⟨(plBoundary_closedBall _).le h.1,law.1 (args w hw)⟩
    · intro hz
      have hs : z.2 ∈ cubeShell m r := by
        rcases hz with h | h
        · change r ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ 1
          rw [mem_sphere_zero_iff_norm.1 h.2]
          exact ⟨le_rfl,h1.le⟩
        · exact h.2
      let y := (cubeShellInverse r z.2).1
      let t := (‖z.2‖-r)/(1-r)
      have hp := sub_pos.2 h1
      have inum : t ∈ times := ⟨div_nonneg (sub_nonneg.2 hs.1) hp.le,(div_le_one hp).2 (by linarith [hs.2])⟩
      have st : shellHeight r t = ‖z.2‖ := by dsimp [shellHeight,t]; field_simp; ring
      have hm : (z.1,t) ∈ H := by
        rcases hz with h | h
        · exact Or.inl ⟨h.1,by change (‖z.2‖-r)/(1-r)=0; rw [mem_sphere_zero_iff_norm.1 h.2]; simp⟩
        · exact Or.inr ⟨(plBoundary_closedBall _).ge h.1,inum⟩
      refine ⟨((z.1,t),y),⟨hm,(law.2.1 hs).1⟩,Prod.ext rfl ?_⟩
      change cubeShellMap r (y,shellHeight r t) = z.2
      rw [st]
      exact law.2.2.2 hs
  have cp : IsCompactPolyhedron S := UKCollar.isCompactPolyhedron_prod
    (horn_ball_boundary (isPLBall_closedBall _)).1.isCompactPolyhedron' (L4.isCompactPolyhedron_sphere m)
  let e := PLEquiv.ofInjOn' cp ((shellBand_pl k m r).mono (subset_univ _)) inj im
  exact ⟨e,fun z => PLEquiv.ofInjOn'_apply _ _ _ _ z⟩

/-- Attach the outer shell along the base boundary. The result has product
coordinates fixing the outer edge pointwise. -/
theorem exists_shell_side (k m : ℕ) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    ∃ e : PLEquiv (Cube (k+1) ×ˢ CubeBd m)
      ((Cube (k+1) ×ˢ sphere (0 : V m) r) ∪ CubeBd (k+1) ×ˢ cubeShell m r),
      ∀ z : Cube (k+1) ×ˢ CubeBd m, z.val.1 ∈ CubeBd (k+1) → (e.toHomeomorph z).val = z.val := by
  obtain ⟨h,hh⟩ := hornChart k
  obtain ⟨p,hp⟩ := exists_product_map h (PLEquiv.refl (CubeBd m))
  obtain ⟨c,hc⟩ := exists_shellBand k m hr h1
  refine ⟨p.trans c,fun z hz => ?_⟩
  change (c.toHomeomorph (p.toHomeomorph z)).val = _
  rw [hc,hp,hh _ hz]
  change (z.val.1,cubeShellMap r (z.val.2,shellHeight r 1)) = z.val
  refine Prod.ext rfl ?_
  rw [show shellHeight r 1 = 1 by unfold shellHeight; ring]
  exact cubeShellEquiv_outer m r hr h1 ⟨z.val.2,z.2.2⟩

/-- The compact cup is a disk times a transverse sphere, relative to the entire
outer edge in the original clutching coordinates. -/
theorem exists_cup_chart (k m : ℕ) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    ∃ e : PLEquiv (Cube (k+1) ×ˢ CubeBd m) (cup k m r), ∀ z : Cube (k+1) ×ˢ CubeBd m,
      z.val.1 ∈ CubeBd (k+1) → (e.toHomeomorph z).val = north z.val := by
  obtain ⟨e,edge⟩ := exists_shell_side k m hr h1
  obtain ⟨n,hn⟩ := northEquiv _
  exact ⟨e.trans n,fun z hz => (hn (e.toHomeomorph z)).trans (congrArg north (edge z hz))⟩

end TopComb.MW.LinearFrame.LML.TubeEquator
