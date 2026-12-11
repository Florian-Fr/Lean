module

public import TopComb.MW.LML.GeneralPositionWallCover

@[expose] public section

/-!
# Moving-disk expansion to an interior point

Sweep the thin collar in the located vertical prisms. The remaining cap is
wholly interior to the clipped parameter carrier, so its ordinary collapse
to a point preserves small neighborhoods there.
-/

noncomputable section

open Set Metric Geometry TauCeti Topology

namespace TopComb.MW.LML.UpperSpine

open LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
    {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
    {Q : FixedChart T} {C : CutCoordinates D}
local notation "E" => Fin nr → ℝ
local notation "V" => Fin (d-nr) → ℝ
local notation "F" => Fin ni → ℝ

private theorem parameter_interior_of_clear (S : UpperSpine Q C) {r : ℝ}
    (hball : S.filling ⊆ ball 0 r) {Z : Set (E × V)} (hZ : Z ⊆ S.moving)
    (hclear : ∀ z ∈ Z, z.2 ∉ C.closedCut) :
    D.sheetPreimage Z ⊆ interior (D.sheetPreimage (C.carrier r)) := by
  rintro u ⟨hu,hz⟩
  have hf : D.fi u ∈ S.filling := (S.moving_trace.symm ▸ hZ hz).1
  have hu' : u ∈ ball 0 1 := (D.image_mem_ball_iff hu).1 (S.exterior hf).1
  let O := ball (0 : E × V) r ∩ Prod.snd ⁻¹' C.closedCutᶜ
  have hO : IsOpen O := isOpen_ball.inter (C.isCompactPolyhedron_closedCut.isClosed.isOpen_compl.preimage continuous_snd)
  have huN : Cube ni ∈ 𝓝 u := Filter.mem_of_superset (isOpen_ball.mem_nhds hu') ball_subset_closedBall
  have hpre := (D.fi_pl.isPLOn.continuousOn.continuousAt huN).preimage_mem_nhds
    (hO.mem_nhds (show D.fi u ∈ O from ⟨hball hf,hclear _ hz⟩))
  exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Filter.inter_mem huN hpre)
    (fun _ ⟨hx,hxb,hxc⟩ => ⟨hx,C.mem_carrier_iff.2 ⟨ball_subset_closedBall hxb,
      fun h => hxc (interior_subset h)⟩⟩))

/-- The upper moving disk can be replaced, for purposes of its small
neighborhoods, by a single interior point of the same radius carrier. -/
theorem exists_movingExpansion (S : UpperSpine Q C) {r : ℝ}
    (hcut : C.closedCut ⊆ ball 0 r) (hb : C.seamFace Q ∪ S.filling ⊆ ball 0 r)
    (hc : C.seamFace Q ∪ S.filling ⊆ C.carrier r) :
    ∃ p ∈ interior (D.sheetPreimage (C.carrier r)),
      ExpansionInv (D.sheetPreimage (C.carrier r)) (D.sheetPreimage S.moving) {p} ∅ := by
  obtain ⟨j,hj,hfi,hmap⟩ := exists_sheetInverse D
  let M := D.sheetPreimage (C.carrier r)
  have hM : IsCompactPolyhedron M := D.sheetPreimage_poly (C.isCompactPolyhedron_carrier hcut)
  have hmY : S.moving ⊆ D.fi '' Cube ni := fun p hp => (S.moving_trace.symm ▸ hp).2
  have hmM : j '' S.moving ⊆ M := by
    rw [hmap _ hmY]
    exact fun u hu => ⟨hu.1,hc (Or.inr ((S.moving_trace.symm ▸ hu.2).1))⟩
  have hinj : InjOn j S.moving := fun x hx y hy he =>
    ((hfi x (hmY hx)).1.symm.trans (congrArg D.fi he)).trans (hfi y (hmY hy)).1
  obtain ⟨h,L,ha,hh,hL,hcharts⟩ := S.exists_movingPrismCharts (subset_union_left.trans hb) hj hfi
  let K := S.raised.trimmed h
  let v := C.map (h,0)
  let u := C.map (1/2,0)
  have hne : u ≠ v := fun he => ha.ne (congrArg Prod.fst (C.map.injective he))
  have hcol := S.raised.collapsesIn_trimmed L hL.1 hL.2 ha hh
  have hK : IsPLBallE (k+1) K := (S.raised.trimmed_ball_boundary ha hh).1
  have hKm : K ⊆ S.moving := hcol.collapses.subset
  have hKp := hK.isCompactPolyhedron'
  have hKI : j '' K ⊆ interior M := by
    rw [hmap _ (hKm.trans hmY)]
    exact parameter_interior_of_clear S (subset_union_right.trans hb) hKm (S.raised.trimmed_clear ha hh)
  have himPoly {X : Set (E × V)} (hX : IsCompactPolyhedron X) (hXm : X ⊆ S.moving) :
      IsCompactPolyhedron (j '' X) := hX.image (hj.mono (hXm.trans hmY))
  have steps {X : Set (E × V)} (col : CollapsesIn (StripPrism L v u) X K) :
      X ⊆ S.moving → ExpansionInv M (j '' X) (j '' K) ∅ := by
    induction col using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => ExpansionInv.refl hM isCompactPolyhedron_empty (empty_subset _)
    | @head X Y step rest ih =>
      intro hXm
      have hYX := step.elemCollapse.subset
      have hYm := hYX.trans hXm
      have hYM := (image_mono hYm).trans hmM
      have hY := himPoly ((CollapsesIn.collapses rest).isCompactPolyhedron hKp) hYm
      apply ExpansionInv.trans hM hY hYM _ (ih hYm)
      obtain ⟨B,J,_,_,hBY,hXY,s,hs,hB,hJ⟩ := step
      rw [hB] at hXY hBY
      rw [hJ] at hBY
      obtain ⟨H,G,hG⟩ := hcharts s hs
      exact expansion_strip_prism H hM (L.indep hs) (L.nonempty_of_mem_faces hs) hne
        (hinj.mono hXm) hY ((image_mono hXm).trans hmM) hXY hBY G
        (fun z hz => (hG z hz).1) (fun z hz => (hG z hz).2.1) (sub_pos.2 ha)
        (fun z hz => (hG z hz).2.2)
  obtain ⟨p,hp,hKpt⟩ := PairCollar.exists_collapses_of_isPLBall hK
  have hpt : IsCompactPolyhedron ({j p} : Set F) := by simpa using isCompactPolyhedron_convexHull_finset ({j p} : Finset F)
  have hcpt := hKpt.image_of_isPLOn isCompact_singleton (hj.mono (hKm.trans hmY)) (hinj.mono hKm)
  rw [image_singleton] at hcpt
  have hptInv := expansionInv_of_wall_kept hM hpt isCompactPolyhedron_empty (empty_subset _)
    (hKI.trans interior_subset) hcpt (fun z hz => (hz.2.2 (hKI hz.1)).elim)
  refine ⟨j p,hKI (mem_image_of_mem _ hp),?_⟩
  rw [← hmap _ hmY]
  exact ExpansionInv.trans hM (himPoly hKp hKm) (hKI.trans interior_subset) (steps hcol subset_rfl) hptInv

end TopComb.MW.LML.UpperSpine
