module

public import TopComb.MW.LML.GeneralPositionCollar
public import TopComb.MW.LML.GeneralPositionFilling
public import TopComb.MW.LML.GeneralPositionSeam

@[expose] public section

/-!
# The upper filling in the relative local model

Choose the raised disk in the parameter cube of the moving sheet. Choose the
transverse cut after that disk, reserving an open set of ambient apices whose
cones miss the closed cut. Attach the straight strip down to the seam and cone
the resulting sphere relative to both sheets and the closed cut.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML LinearFrame.Model

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
    {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

/-- The moving disk consists of a raised cap outside the closed cut and a
straight collar reaching down to the top seam. Heights are measured in the
coordinates of the final cut. -/
structure RaisedMovingCap (C : CutCoordinates D)
    (P : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))) where
  cap : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))
  height : ℝ
  above : 1 / 2 < height
  cap_ball : IsPLBallE (k + 1) cap
  cap_open : cap ⊆ D.fi '' ball 0 1
  cap_clear : ∀ p ∈ cap, p.2 ∉ C.closedCut
  cap_boundary : plBoundary (k + 1) cap = (D.u '' CubeBd (k + 1)) ×ˢ {C.map (height, 0)}
  collar_trace : cap ∩ descendingStrip (D.u '' CubeBd (k + 1)) (C.map (height, 0))
      (C.map (1 / 2, 0)) = (D.u '' CubeBd (k + 1)) ×ˢ {C.map (height, 0)}
  moving_eq : P = cap ∪ descendingStrip (D.u '' CubeBd (k + 1)) (C.map (height, 0))
      (C.map (1 / 2, 0))
  slab : ∀ r ∈ Icc (1 / 2) height, C.map (r, 0) ∈ interior D.U ∩ ball 0 1

/-- The disks and their common filling used as the spine of the upper regular
neighborhood. Their exact contact identities include the entire closed cut. -/
structure UpperSpine (Q : FixedChart T) (C : CutCoordinates D) where
  /-- The disk already prescribed on the top face of the cut. -/
  base : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))
  /-- The spanning disk in the moving sheet. -/
  moving : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))
  /-- The ball spanning the seam and the moving disk. -/
  filling : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))
  base_ball : IsPLBallE (k + 1) base
  moving_ball : IsPLBallE (k + 1) moving
  filling_ball : IsPLBallE (k + 2) filling
  base_boundary : plBoundary (k + 1) base = (D.u '' CubeBd (k + 1)) ×ˢ {C.map (1 / 2, 0)}
  moving_boundary : plBoundary (k + 1) moving = plBoundary (k + 1) base
  overlap : base ∩ moving = plBoundary (k + 1) base
  filling_boundary : plBoundary (k + 2) filling = base ∪ moving
  base_on_face : base ⊆ lowerMap Q C.toVerticalCut '' (modelBox k D.q' D.ca D.β ∩ {z | z.s = 1 / 2})
  exterior : filling ⊆ C.exterior
  cut_trace : filling ∩ Prod.snd ⁻¹' C.closedCut = base
  moving_trace : filling ∩ D.fi '' Cube ni = moving
  off : Disjoint filling D.others
  raised : RaisedMovingCap C moving

private theorem mem_strip_scaled {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {v : F} {η : ℝ}
    (hη : η ≤ 1) {p : E × F} (hp : p ∈ descendingStrip S v (η • v)) :
    p.1 ∈ S ∧ ∃ r ∈ Icc η 1, p.2 = r • v := by
  obtain ⟨hx, t, ht, he⟩ := hp
  refine ⟨hx, (1 - t) + t * η, ⟨?_, ?_⟩, he.trans ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hη)]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hη)]
  · module

/-- For every fixed-sheet chart extending the annulus, the complete upper
spine exists under the dimension range of LML. -/
theorem exists_upperSpine (Q : FixedChart T) (hcore : ∀ x ∈ CubeBd (k + 1), A (x, 1) = D.u x)
    (hm : 2 * k + 3 ≤ ni + nr - d) : ∃ C : CutCoordinates D, Nonempty (UpperSpine Q C) := by
  obtain ⟨pre⟩ := nonempty_cutCoordinates D
  let e := pre.map
  let v := e (1 / 2, 0)
  let S := D.u '' CubeBd (k + 1)
  have hOn (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : r • v ∈ interior D.U ∩ ball 0 1 := by
    rw [show r • v = e (r • (1 / 2, 0)) from (e.map_smul _ _).symm]
    apply pre.fits
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change -1 ≤ r * (1/2); linarith
    · change r * (1/2) ≤ 1/2; linarith
    · change r • (0 : Fin D.ca → ℝ) ∈ closedBall 0 3
      simp
  have hv := hOn 1 zero_le_one le_rfl
  rw [one_smul] at hv
  have hv0 : v ≠ 0 := by
    intro h
    have heq : ((1:ℝ)/2, (0 : Fin D.ca → ℝ)) = 0 := e.injective (h.trans (map_zero _).symm)
    have := congrArg Prod.fst heq
    norm_num at this
  obtain ⟨K, hK, hKb, hKi, hKo, hK0, hKt⟩ := exists_raisedMovingDisk D hm (interior_subset hv.1) hv.2 hv0
  obtain ⟨C, η, W, hη, hη', he, hW, hWne, hWV, hup, hcut, hgap⟩ :=
    exists_upperApexWindow D e (τ := 1/2) (by norm_num) hv.2 hK hK0
  let u := C.map (1/2,0)
  let R := S ×ˢ {u}
  let J := descendingStrip S v u
  let P := K ∪ J
  have heu : u = η • v := he (1/2,0)
  have hη1 : η < 1 := by linarith
  have hne : u ≠ v := by
    intro h
    have h1 : η = 1 := smul_left_injective ℝ hv0 (heu.symm.trans (h.trans (one_smul ℝ v).symm))
    linarith
  have hstrip (p) (hp : p ∈ J) : p.1 ∈ S ∧ ∃ r ∈ Icc η 1, p.2 = r • v :=
    mem_strip_scaled hη1.le (heu ▸ hp)
  have hJi : J ⊆ coreStrip S v := fun p hp => by
    obtain ⟨hx,r,hr,he'⟩ := hstrip p hp
    exact ⟨hx,r,⟨hη.le.trans hr.1, hr.2⟩,he'⟩
  have hKJ : K ∩ J = S ×ˢ {v} := by
    refine Subset.antisymm ((inter_subset_inter_right K hJi).trans hKt.subset) ?_
    rintro p ⟨hp, hv'⟩
    have hb : p ∈ S ×ˢ {v} := ⟨hp,hv'⟩
    exact ⟨plBoundary_subset _ _ (hKb.symm ▸ hb), hp, 0, ⟨le_rfl,zero_le_one⟩,
      by simpa using mem_singleton_iff.1 hv'⟩
  obtain ⟨hP,hPb⟩ := attach_straightStrip hK hKb hKJ hne
  have hPL : IsPLBallE (k+1) P := hP
  have hPR : plBoundary (k+1) P = R := hPb
  have hRP : R ⊆ P := hPR ▸ plBoundary_subset _ _
  have hKcut (p) (hp : p ∈ K) : p.2 ∉ C.closedCut := by
    obtain ⟨a,ha⟩ := hWne
    exact disjoint_left.1 (hgap _ ha) ⟨p, hp, 1, ⟨zero_le_one,le_rfl⟩, by simp⟩
  have hgt (r : ℝ) : (e.symm (r • v)).1 = r / 2 := by
    rw [map_smul, show e.symm v = (1/2,0) from e.symm_apply_apply _]
    change r * (1/2) = r/2
    ring
  have hiCut (y) (hy : y ∈ interior C.closedCut) : (e.symm y).1 < η / 2 := by
    obtain ⟨x,hx,rfl⟩ := C.interior_image ▸ hy
    have hx' := interior_cutBox D.ca ▸ hx
    rw [he x, map_smul, e.symm_apply_apply]
    change η * x.1 < η / 2
    nlinarith [mul_lt_mul_of_pos_left hx'.1.2 hη]
  have hJopen : J ⊆ D.fi '' ball 0 1 := by
    intro p hp
    obtain ⟨⟨x,hx,he'⟩,r,hr,hv'⟩ := hstrip p hp
    have hv'':= hOn r (hη.le.trans hr.1) hr.2
    have hxM := D.u_mem hx
    rcases p with ⟨p,t⟩
    change D.u x = p at he'
    change t = r • v at hv'
    subst p; subst t
    exact (mem_openSheet_iff D).2 ⟨(D.vert _ (D.M_sub hxM.1) _ (interior_subset hv''.1)).2 hxM.1,
      mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hxM.2) (mem_ball_zero_iff.1 hv''.2))⟩
  have hPopen : P ⊆ D.fi '' ball 0 1 := union_subset hKi hJopen
  have hPJCut (p) (hp : p ∈ P) (hc : p.2 ∈ C.closedCut) : p ∈ R := by
    rcases hp with hk | hj
    · exact (hKcut p hk hc).elim
    obtain ⟨hx,r,hr,hv'⟩ := hstrip p hj
    have hz := hcut _ hc
    rw [hv', hgt] at hz
    have h : r = η := by linarith [hr.1]
    exact ⟨hx, mem_singleton_iff.2 (by rw [hv', h, ← heu])⟩
  have hPE : P ⊆ C.exterior := by
    intro p hp
    refine ⟨((mem_openSheet_iff D).1 (hPopen hp)).2, ?_⟩
    rcases hp with hk | hj
    · exact fun hi => hKcut p hk (interior_subset hi)
    obtain ⟨_,r,hr,hv'⟩ := hstrip p hj
    intro hi
    have hz := hiCut _ hi
    rw [hv', hgt] at hz
    linarith [hr.1]
  have hPo : Disjoint P D.others := by
    apply disjoint_left.2
    rintro p (hk|hj) ho
    · exact disjoint_left.1 hKo hk ho
    obtain ⟨⟨x,hx,he'⟩,r,hr,hv'⟩ := hstrip p hj
    have hxM := D.u_mem hx
    have hv'':= hOn r (hη.le.trans hr.1) hr.2
    rcases p with ⟨p,t⟩
    change D.u x = p at he'
    change t = r • v at hv'
    subst p; subst t
    exact D.not_mem_others_of_slab (D.M_sub hxM.1) (interior_subset hv''.1) (disjoint_left.1 D.u_Ξ ⟨x,hx,rfl⟩) ho
  obtain ⟨B,hB,hBd,hBY,hBFace,hBE,hBu,hBo⟩ := exists_seamDisk Q C hcore
  change B ∩ D.fi '' Cube ni = R at hBY
  change B ⊆ Prod.snd ⁻¹' {u} at hBu
  have hBR : plBoundary (k+1) B = R := hBd
  have hRB : R ⊆ B := hBR ▸ plBoundary_subset _ _
  have huC : u ∈ C.closedCut := mem_image_of_mem C.map
    (show (1/2,(0 : Fin D.ca → ℝ)) ∈ cutBox D.ca from ⟨⟨by norm_num,le_rfl⟩,mem_closedBall_self (by norm_num)⟩)
  have hBC (p) (hp : p ∈ B) : p.2 ∈ C.closedCut := (mem_singleton_iff.1 (hBu hp)).symm ▸ huC
  have hi : B ∩ P = R := Subset.antisymm (fun p hp => hPJCut p hp.2 (hBC p hp.1)) (subset_inter hRB hRP)
  have hY : (B ∪ P) ∩ D.fi '' Cube ni = P := by
    apply Subset.antisymm
    · rintro p ⟨hb|hp, hy⟩
      · exact hRP (hBY ▸ (show p ∈ B ∩ D.fi '' Cube ni from ⟨hb,hy⟩))
      · exact hp
    · exact fun p hp => ⟨Or.inr hp, ((mem_openSheet_iff D).1 (hPopen hp)).1⟩
  have hC : (B ∪ P) ∩ Prod.snd ⁻¹' C.closedCut = B := by
    apply Subset.antisymm
    · rintro p ⟨hb|hp, hc⟩
      · exact hb
      · exact hRB (hPJCut p hp hc)
    · exact fun p hp => ⟨Or.inl hp, hBC p hp⟩
  obtain ⟨H, hH, hHd, hHE, hHC, hHY, hHo⟩ := exists_upperFilling D hm C e hPL hB hPR hBR hi
    (hBo.union_left hPo) hY hC (union_subset hBE hPE) hW hWne hWV hup hcut hgap (by
      rintro p (hb | hk | hj)
      · right
        change η / 2 ≤ (e.symm p.2).1
        rw [mem_singleton_iff.1 (hBu hb), heu, hgt]
      · exact Or.inl hk
      · right
        obtain ⟨_,r,hr,hv'⟩ := hstrip p hj
        change η / 2 ≤ (e.symm p.2).1
        rw [hv', hgt]
        linarith [hr.1])
  let height := (1 / 2) / η
  have hh : 1 / 2 < height := (lt_div_iff₀ hη).2 (by linarith)
  have hcoord (r : ℝ) : C.map (r, 0) = (2 * (η * r)) • v := by
    rw [he, ← e.map_smul, show (2 * (η * r)) • v = e ((2 * (η * r)) • (1/2,0))
        from (e.map_smul _ _).symm]
    congr 1
    apply Prod.ext
    · change η * r = _ * (1/2)
      ring
    · simp
  have hlevel : C.map (height, 0) = v := by
    rw [hcoord, show 2 * (η * height) = 1 by dsimp [height]; field_simp, one_smul]
  refine ⟨C, ⟨⟨B,P,H,hB,hPL,hH,hBd,hPR.trans hBR.symm,hi.trans hBR.symm,hHd,hBFace,hHE,hHC,hHY,hHo,
    K,height,hh,hK,hKi,hKcut,?_,?_,?_,?_⟩⟩⟩
  · rwa [hlevel]
  · rwa [hlevel]
  · rw [hlevel]
  · intro r hr
    rw [hcoord]
    have hr' := (le_div_iff₀ hη).1 hr.2
    have hr0 : 0 ≤ r := by linarith [hr.1]
    exact hOn _ (by positivity) (by linarith)

end TopComb.MW.LML
