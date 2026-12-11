module

public import TopComb.MW.LML.SliceChart
public import TopComb.MW.LML.UpperRecognition

@[expose] public section

/-!
# Intrinsic charts of the cut wall on the moving sheet

In the original moving-sheet parameters the seam may be bent. In a ball chart of
the slice crossed with the transverse coordinates it is given by one affine equation.
Both coordinate balls are closed, full dimensional, and centered at an interior
point. The entire marked seam in a chart lies on the zero plane.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.CutCoordinates
open Set Metric Topology TauCeti Module TopComb

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}

/-- A closed chart in the original parameters, with a linear height in its target cube. -/
structure MovingWallChart (C : CutCoordinates D) (r : ℝ) (z : Fin ni → ℝ) where
  source : Set (Fin ni → ℝ)
  radius : ℝ
  radius_pos : 0 < radius
  source_ball : IsPLBallE ni source
  source_inside : source ⊆ ball 0 1
  center_interior : z ∈ interior source
  chart : PLEquiv source (closedBall (0 : Fin ni → ℝ) radius)
  center : (chart.toHomeomorph ⟨z,interior_subset center_interior⟩ : Fin ni → ℝ) = 0
  level : (Fin ni → ℝ) →L[ℝ] ℝ
  inward : ∃ w, 0 < level w
  height : ∀ u : source, level (chart.toHomeomorph u) = (C.map.symm (D.fi u).2).1 - 1/2
  carrier : ∀ u : source, D.fi u ∈ C.carrier r ↔ 0 ≤ level (chart.toHomeomorph u)
  /-- The transverse directions of the product chart in its linear target. -/
  transverse : (Fin (d-nr) → ℝ) →L[ℝ] (Fin ni → ℝ)
  vertical : ∀ u w : source, (D.fi u).1 = (D.fi w).1 →
    (chart.toHomeomorph w : Fin ni → ℝ) - (chart.toHomeomorph u : Fin ni → ℝ) =
      transverse ((D.fi w).2 - (D.fi u).2)

variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

/-- Flatten the moving sheet along any point of its trace on the seam face. -/
theorem exists_movingWallChart (C : CutCoordinates D) (Q : FixedChart T) {r : ℝ}
    (hsub : C.seamFace Q ⊆ ball 0 r) {z : Fin ni → ℝ} (hz : z ∈ Cube ni)
    (hzface : D.fi z ∈ C.seamFace Q) : Nonempty (MovingWallChart C r z) := by
  let W := C.seamFlatWall Q hsub
  let X := Fin (ni+nr-d) → ℝ
  let V := Fin (d-nr) → ℝ
  let x := (D.fi z).1
  let v := (D.fi z).2
  obtain ⟨y, ⟨hy, hyT⟩, hyz⟩ := hzface
  change y.s = 1/2 at hyT
  have hyS : y ∈ modelSlab k D.q' D.ca D.β := ⟨hy,hyT.le⟩
  have hv' : v = C.map (SurgeryData.uPart y) := (congrArg Prod.snd hyz).symm
  have hv : v ∈ interior D.U ∩ ball 0 1 := by rw [hv']; exact C.fits (lower_mem_box hyS)
  have ht : (C.map.symm v).1 = 1/2 := by rw [hv', C.map.symm_apply_apply]; exact hyT
  have hxb : x ∈ ball 0 1 := by
    change (D.fi z).1 ∈ ball 0 1
    rw [← hyz]
    exact Q.mapsTo ⟨hy.2.2.1,hy.2.2.2.1,hy.2.2.2.2.2⟩
  have hx : x ∈ D.M := (D.vert x (ball_subset_closedBall hxb) v (interior_subset hv.1)).1
    (mem_image_of_mem D.fi hz)
  obtain ⟨B,hBM,⟨e⟩,hBn,hnBd⟩ := D.isPLInteriorPoint_of_mem_openSlice ⟨hx,hxb⟩
  have hxB := mem_of_mem_nhdsWithin hx hBn
  let b := e.toHomeomorph.symm ⟨x,hxB⟩
  have hb : (b : X) ∈ interior (unitCube (ni+nr-d)) := by
    by_contra h
    have hfr : (b : X) ∈ frontier (unitCube (ni+nr-d)) := by
      rw [frontier,(isCompact_unitCube _).isClosed.closure_eq]; exact ⟨b.2,h⟩
    have hbx : (e.toHomeomorph b : Fin nr → ℝ) = x := congrArg Subtype.val (e.toHomeomorph.apply_symm_apply ⟨x,hxB⟩)
    exact hnBd (e.plBoundary_eq.symm ▸ ⟨b,hfr,hbx.symm⟩)
  obtain ⟨g, ginv, hg, -, hgB, -, hginj, -, hge, -⟩ := UKCollar.exists_maps' e
  have hgb : g b = x := (hge b b.2).trans (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply _))
  obtain ⟨L⟩ : Nonempty ((Fin ni → ℝ) ≃L[ℝ] X × V) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      simp only [X,V,finrank_prod,finrank_fin_fun]
      have h := D.pair
      have h' := D.whitney_r
      omega)
  let a : (Fin ni → ℝ) →ᴬ[ℝ] X × V :=
    ContinuousAffineMap.const ℝ _ ((b:X),v) + L.toContinuousLinearMap.toContinuousAffineMap
  let t₁ := (ContinuousLinearMap.fst ℝ X V).toContinuousAffineMap.comp a
  let t₂ := (ContinuousLinearMap.snd ℝ X V).toContinuousAffineMap.comp a
  have ha (w : Fin ni → ℝ) : a w = ((b:X),v) + L w := rfl
  have h10 : t₁ 0 = b := by change (a 0).1 = _; rw [ha]; simp
  have h20 : t₂ 0 = v := by change (a 0).2 = _; rw [ha]; simp
  let F : (Fin ni → ℝ) → (Fin nr → ℝ) × V := fun w => (g (t₁ w),t₂ w)
  have hF0 : F 0 = D.fi z := by change (g (t₁ 0), t₂ 0) = _; rw [h10,h20,hgb]
  have hc0 : ContinuousAt F 0 := by
    have hgc := hg.continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 hb)
    have htc : ContinuousAt g (t₁ 0) := h10.symm ▸ hgc
    exact (htc.comp t₁.continuous.continuousAt).prodMk t₂.continuous.continuousAt
  have hWindow : F 0 ∈ W.window ∩ ball 0 1 := by
    rw [hF0]
    exact ⟨W.sub ⟨y,⟨hy,hyT⟩,hyz⟩,mem_ball_zero_iff.2 (by
      rw [Prod.norm_def,max_lt_iff]; exact ⟨mem_ball_zero_iff.1 hxb,mem_ball_zero_iff.1 hv.2⟩)⟩
  let O := (t₁ ⁻¹' interior (unitCube (ni+nr-d)) ∩ t₂ ⁻¹' interior D.U) ∩
    F ⁻¹' (W.window ∩ ball 0 1)
  have hO : O ∈ 𝓝 (0 : Fin ni → ℝ) := Filter.inter_mem (Filter.inter_mem
    (t₁.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (h10.symm ▸ hb)))
    (t₂.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (h20.symm ▸ hv.1))))
    (hc0.preimage_mem_nhds ((W.window_open.inter isOpen_ball).mem_nhds hWindow))
  obtain ⟨δ,hδ,hδO⟩ := Metric.mem_nhds_iff.1 hO
  let s := δ/2
  have hs : 0<s := half_pos hδ
  let K := closedBall (0 : Fin ni → ℝ) s
  have hK : K ⊆ O := (closedBall_subset_ball (half_lt_self hδ)).trans hδO
  have h1 (w) (hw : w ∈ K) : t₁ w ∈ unitCube (ni+nr-d) := interior_subset (hK hw).1.1
  have hF : TauCeti.IsPLOn F K := (hg.comp (isPLOn_continuousAffineMap t₁ K) h1).prodMk
    (isPLOn_continuousAffineMap t₂ K)
  have hiF : InjOn F K := by
    intro w hw w' hw' he
    obtain ⟨hxx,hvv⟩ := Prod.mk.inj he
    have he' : a w = a w' := Prod.ext ((hginj _ (h1 w hw)).symm.trans ((congrArg ginv hxx).trans (hginj _ (h1 w' hw')))) hvv
    rw [ha,ha] at he'
    exact L.injective (add_left_cancel he')
  let Y := D.fi '' Cube ni
  have hFY (w) (hw : w ∈ K) : F w ∈ Y := by
    have hbp := hBM (hgB (h1 w hw))
    exact (D.vert (g (t₁ w)) (D.M_sub hbp) (t₂ w) (interior_subset (hK hw).1.2)).2 hbp
  let efi := PLEquiv.ofInjOn (isCell_closedBall ni).isCompactPolyhedron D.fi_pl.isPLOn D.fi_inj
  obtain ⟨_,j,_,hj,_,hje⟩ := efi.exists_maps
  have hjfi (u : Cube ni) : j (D.fi u) = u := by
    calc
      j (D.fi u) = j (efi.toHomeomorph u) := rfl
      _ = _ := (hje (efi.toHomeomorph u)).trans (congrArg Subtype.val (efi.toHomeomorph.symm_apply_apply u))
  have hjY {u} (hu : u ∈ Y) : j u ∈ Cube ni ∧ D.fi (j u) = u := by
    obtain ⟨w,hw,rfl⟩ := hu
    rw [hjfi ⟨w,hw⟩]; exact ⟨hw,rfl⟩
  let YK := (j ∘ F) '' K
  let eK := PLEquiv.ofInjOn (isCell_closedBall_zero s).isCompactPolyhedron (hj.comp hF hFY)
    (show InjOn (j ∘ F) K from fun w hw w' hw' h => hiF hw hw'
      (((hjY (hFY _ hw)).2.symm.trans (congrArg D.fi h)).trans (hjY (hFY _ hw')).2))
  have hap (u : K) : (eK.toHomeomorph u : Fin ni → ℝ) = j (F u) := rfl
  have hK0 : (0 : Fin ni → ℝ) ∈ interior K := by
    rw [show K = _ from rfl,interior_closedBall _ hs.ne']; exact mem_ball_self hs
  have hBk := isPLBall_of_isCell (isCell_closedBall_zero (q := ni) s) ⟨_,interior_subset hK0⟩
  have hspan := (isCell_closedBall_zero (q := ni) s).1.convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨_,hK0⟩
  rw [← direction_affineSpan,hspan,AffineSubspace.direction_top,finrank_top,finrank_fin_fun] at hBk
  have hBY : IsPLBallE ni YK := hBk.of_plEquiv eK
  let w0 : K := ⟨0,interior_subset hK0⟩
  have hzw : (eK.toHomeomorph w0 : Fin ni → ℝ) = z := by
    rw [hap, show (w0 : Fin ni → ℝ) = 0 from rfl,hF0,hjfi ⟨z,hz⟩]
  have hzY : z ∈ interior YK := by
    rw [← hzw]
    by_contra h
    have hfr : (eK.toHomeomorph w0 : Fin ni → ℝ) ∈ frontier YK := ⟨subset_closure (eK.toHomeomorph w0).2,h⟩
    rw [← plBoundary_eq_frontier_of_finrank (by simp) hBY hBY.isPLManifold.1.isClosed,
      eK.image_plBoundary hBk, plBoundary_eq_frontier_of_finrank (by simp) hBk isClosed_closedBall] at hfr
    exact hfr.2 hK0
  have hfi (u : YK) : D.fi u = F (eK.toHomeomorph.symm u) := by
    let p := eK.toHomeomorph.symm u
    have h := (hap p).symm.trans (congrArg Subtype.val (eK.toHomeomorph.apply_symm_apply u))
    exact (congrArg D.fi h).symm.trans (hjY (hFY _ p.2)).2
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ (Fin D.ca → ℝ)).comp
    (C.map.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ X V).comp L.toContinuousLinearMap))
  have hheight (u : YK) : ℓ (eK.toHomeomorph.symm u) = (C.map.symm (D.fi u).2).1-1/2 := by
    rw [hfi]
    let w := (eK.toHomeomorph.symm u : Fin ni → ℝ)
    change (C.map.symm (L w).2).1 = (C.map.symm (a w).2).1-1/2
    rw [ha,Prod.snd_add,map_add,Prod.fst_add,ht]
    ring
  let N := L.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ X V)
  refine ⟨⟨YK,s,hs,hBY,?_,hzY,eK.symm,?_,ℓ,?_,hheight,?_,N,?_⟩⟩
  · rintro p ⟨w,hw,rfl⟩
    exact (D.image_mem_ball_iff (hjY (hFY _ hw)).1).1 ((hjY (hFY _ hw)).2.symm ▸ (hK hw).2.2)
  · have h : (⟨z, interior_subset hzY⟩ : YK) = eK.toHomeomorph w0 := Subtype.ext hzw.symm
    change (eK.toHomeomorph.symm ⟨z,_⟩ : Fin ni → ℝ) = 0
    rw [h,Homeomorph.symm_apply_apply]
  · let w := L.symm (0,C.map (1,0))
    refine ⟨w,?_⟩
    change 0 < (C.map.symm (L (L.symm _)).2).1
    simp
  · intro u
    have hW : D.fi u ∈ W.window := by rw [hfi u]; exact (hK (eK.toHomeomorph.symm u).2).2.1
    change D.fi u ∈ C.carrier r ↔ 0 ≤ ℓ (eK.toHomeomorph.symm u)
    rw [hheight]
    exact W.local_mem _ hW
  · intro u w he
    let u' := eK.toHomeomorph.symm u
    let w' := eK.toHomeomorph.symm w
    rw [hfi u,hfi w] at he ⊢
    change g (t₁ u') = g (t₁ w') at he
    have hfirst : t₁ u' = t₁ w' :=
      (hginj _ (h1 _ u'.2)).symm.trans ((congrArg ginv he).trans (hginj _ (h1 _ w'.2)))
    change (w' : Fin ni → ℝ) - (u' : Fin ni → ℝ) = L.symm (0, t₂ w' - t₂ u')
    apply L.injective
    rw [map_sub,L.apply_symm_apply]
    change (b : X) + (L u').1 = (b : X) + (L w').1 at hfirst
    apply Prod.ext
    · exact sub_eq_zero.2 (add_left_cancel hfirst).symm
    · change (L w').2 - (L u').2 = (v + (L w').2) - (v + (L u').2)
      abel

/-- A seam point anywhere in the chart lies on its central hyperplane. -/
theorem MovingWallChart.seam_zero {C : CutCoordinates D} {r : ℝ} {z : Fin ni → ℝ}
    (H : MovingWallChart C r z) (Q : FixedChart T) (u : H.source) (hu : D.fi u ∈ C.seamFace Q) :
    H.level (H.chart.toHomeomorph u) = 0 := by
  obtain ⟨y,⟨_,hy⟩,he⟩ := hu
  change y.s = 1/2 at hy
  rw [H.height, ← he]
  change (C.map.symm (C.map (SurgeryData.uPart y))).1 - 1/2 = 0
  rw [C.map.symm_apply_apply]
  exact sub_eq_zero.2 hy

end TopComb.MW.LinearFrame.LML.CutCoordinates
