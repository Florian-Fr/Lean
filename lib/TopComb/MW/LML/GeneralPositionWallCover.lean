module

public import TopComb.MW.LML.GeneralPositionTriangulation
public import TopComb.MW.LML.GeneralPositionWallStep
public import TopComb.MW.LML.SheetParameters

@[expose] public section

/-!
# One chart per vertical cell on the moving sheet

Local wall coordinates preserve vertical differences. Choosing the rim
triangulation together with the collar height makes the full image of every
prism affine in one such chart.
-/

noncomputable section

open Set Metric Geometry TauCeti Topology Filter

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
    {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
    {Q : FixedChart T} {C : CutCoordinates D}
local notation "E" => Fin nr → ℝ
local notation "V" => Fin (d-nr) → ℝ
local notation "F" => Fin ni → ℝ

/-- Fixed inverse parameters for the moving sheet, including a setwise
change of variables usable for every stage of the collapse. -/
theorem exists_sheetInverse (D : SurgeryData d ni nr k) :
    ∃ j : E × V → F, TauCeti.IsPLOn j (D.fi '' Cube ni) ∧
      (∀ p ∈ D.fi '' Cube ni, D.fi (j p) = p ∧ j p ∈ Cube ni) ∧
      ∀ Z ⊆ D.fi '' Cube ni, j '' Z = D.sheetPreimage Z := by
  let e := PLEquiv.ofInjOn (isCell_closedBall ni).isCompactPolyhedron D.fi_pl.isPLOn D.fi_inj
  obtain ⟨_,j,_,hj,_,hje⟩ := e.exists_maps
  have hgf (u : Cube ni) : j (D.fi u) = u :=
    (hje (e.toHomeomorph u)).trans (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply u))
  have hi (p) (hp : p ∈ D.fi '' Cube ni) : D.fi (j p) = p ∧ j p ∈ Cube ni := by
    obtain ⟨u,hu,rfl⟩ := hp
    rw [hgf ⟨u,hu⟩]; exact ⟨rfl,hu⟩
  refine ⟨j,hj,hi,?_⟩
  intro Z hZ
  ext u
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(hi p (hZ hp)).2,show D.fi (j p) ∈ Z by rwa [(hi p (hZ hp)).1]⟩
  · exact fun ⟨hu,hp⟩ => ⟨_,hp,hgf ⟨u,hu⟩⟩

/-- For each cell of a single finite rim triangulation, a straightened
prism has a single affine chart formula and the wall height decreases
linearly to zero on its free top. -/
theorem UpperSpine.exists_movingPrismCharts (S : UpperSpine Q C) {r : ℝ}
    (hface : C.seamFace Q ⊆ ball 0 r) {j : E × V → F} (hj : TauCeti.IsPLOn j (D.fi '' Cube ni))
    (hfi : ∀ p ∈ D.fi '' Cube ni, D.fi (j p) = p ∧ j p ∈ Cube ni) :
    ∃ (h : ℝ) (L : SimplicialComplex ℝ E), 1/2<h ∧ h<S.raised.height ∧
      Triangulates L (D.u '' CubeBd (k+1)) ∧ ∀ s ∈ L.faces,
      ∃ (H : WallCoordinates (D.sheetPreimage (C.carrier r)) (fun u => (C.map.symm (D.fi u).2).1-1/2))
        (G : E × ℝ →ᵃ[ℝ] F), ∀ q ∈ cell (AffineMap.const ℝ E 0) (AffineMap.const ℝ E 1) s,
        let p := stripMap (C.map (h,0)) (C.map (1/2,0)) q
        H.chart (j p) = G q ∧ j p ∈ H.window ∧
          H.level (H.chart (j p)) = (h-1/2)*(1-q.2) := by
  let B := D.u '' CubeBd (k+1)
  let a : ℝ := 1/2
  let u := C.map (a,0)
  let ins := (ContinuousLinearMap.inl ℝ ℝ (Fin D.ca → ℝ))
  let lift : E × ℝ →ᴬ[ℝ] E × V := (ContinuousAffineMap.id ℝ E).prodMap
    ((C.map.toContinuousLinearMap.comp ins).toContinuousAffineMap)
  let Etop : E →ᴬ[ℝ] E × V := (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E u)
  have hB : IsCompactPolyhedron B := (L4.isCompactPolyhedron_sphere (k+1)).image D.u_pl.isPLOn
  have hprod (y : E) (hy : y ∈ B) (t : ℝ) (ht : t ∈ Icc a S.raised.height) :
      (y,C.map (t,0)) ∈ D.fi '' Cube ni := by
    have hmov : (y,C.map (t,0)) ∈ S.moving := S.raised.moving_eq ▸
      Or.inr ((mem_axisStrip S.raised.above).2 ⟨hy,t,ht,rfl⟩)
    exact (S.moving_trace.symm ▸ hmov).2
  have htopi (x) (hx : x ∈ B) : Etop x ∈ D.fi '' Cube ni :=
    hprod x hx a ⟨le_rfl,S.raised.above.le⟩
  have htop (x : B) : (x.val,u) ∈ C.seamFace Q := S.base_on_face (plBoundary_subset _ _
    (S.base_boundary.symm ▸ (show (x.val,u) ∈ B ×ˢ {u} from ⟨x.2,rfl⟩)))
  let W (x : B) := (C.exists_movingWallChart Q hface (hfi _ (htopi x x.2)).2
    ((hfi _ (htopi x x.2)).1.symm ▸ htop x)).some
  have hgl (x : B) := (W x).exists_wallCoordinates
  choose H hz hsource hag using hgl
  let f (x : B) (y : E) := (H x).chart (j (Etop y))
  have hf (x : B) : IsPiecewiseAffineOn (f x) B :=
    (((H x).forward_pl.comp (hj.comp (isPLOn_continuousAffineMap Etop B) htopi)
      (mapsTo_univ _ _)).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hB.isCompact)
  let U (x : B) (y : E) (t : ℝ) := j (lift (y,t)) ∈ (H x).window
  have hloc (x : B) : ∃ δ>0, ∀ y ∈ B, dist y x ≤ δ → ∀ t ∈ Icc a S.raised.height,
      t-a ≤ δ → U x y t := by
    let Z := B ×ˢ Icc a S.raised.height
    have hc : ContinuousOn (j ∘ lift) Z := hj.continuousOn.comp lift.continuous.continuousOn
      (fun q hq => hprod q.1 hq.1 q.2 hq.2)
    have hx : (x.val,a) ∈ Z := ⟨x.2,le_rfl,S.raised.above.le⟩
    have hxW : (j ∘ lift) (x.val,a) ∈ (H x).window := hz x
    obtain ⟨O,hO,hxo,hOW⟩ := mem_nhdsWithin.1
      ((hc _ hx).preimage_mem_nhdsWithin ((H x).window_open.mem_nhds hxW))
    obtain ⟨δ,hδ,hbox⟩ := Metric.isOpen_iff.1 hO _ hxo
    refine ⟨δ/2,half_pos hδ,fun y hy hxy t ht hts => hOW ⟨hbox ?_,hy,ht⟩⟩
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 ht.1)]
    exact ⟨hxy.trans_lt (half_lt_self hδ),hts.trans_lt (half_lt_self hδ)⟩
  obtain ⟨h,L,ha,hb,hL,hall⟩ := exists_uniform_rim_triangulation hB S.raised.above hf hloc
  refine ⟨h,L,ha,hb,hL,?_⟩
  intro s hs
  obtain ⟨x,Btop,hBtop,hW⟩ := hall s hs
  let v := C.map (h,0)
  let φ : E × ℝ →ᵃ[ℝ] E × V := stripMap v u
  let va := (LinearMap.snd ℝ E V).toAffineMap.comp φ - AffineMap.const ℝ (E × ℝ) u
  let G := Btop.toAffineMap.comp (LinearMap.fst ℝ E ℝ).toAffineMap + (W x).transverse.toLinearMap.toAffineMap.comp va
  refine ⟨H x,G,?_⟩
  intro q hq
  let t := h + q.2 * (a-h)
  have hha : a < h := ha
  have ht : t ∈ Icc a h := by
    have ht0 : 0 ≤ q.2 := hq.2.1
    have ht1 : q.2 ≤ 1 := hq.2.2
    refine ⟨?_,?_⟩
    · dsimp [t]; nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hha.le)]
    · dsimp [t]; nlinarith [mul_nonneg ht0 (sub_nonneg.2 hha.le)]
  have hp : φ q = lift (q.1,t) := stripMap_axis C a h q
  have hyB : q.1 ∈ B := hL.2 ▸ L.convexHull_subset_space hs hq.1
  have hpY := hprod q.1 hyB t ⟨ht.1,ht.2.trans hb.le⟩
  have hJ : D.fi (j (φ q)) = φ q := by rw [hp]; exact (hfi _ hpY).1
  have h0 : D.fi (j (Etop q.1)) = Etop q.1 := (hfi _ (htopi _ hyB)).1
  have hw : j (φ q) ∈ (H x).window := hp ▸ hW _ hq.1 _ ht
  have hw0 : j (Etop q.1) ∈ (H x).window := hW _ hq.1 _ ⟨le_rfl,ha.le⟩
  have hv := (W x).vertical ⟨_,hsource x hw0⟩ ⟨_,hsource x hw⟩
    (show (D.fi (j (Etop q.1))).1 = (D.fi (j (φ q))).1 by rw [hJ,h0]; rfl)
  change ((W x).chart.toHomeomorph ⟨_,_⟩ : F) - ((W x).chart.toHomeomorph ⟨_,_⟩ : F) =
    (W x).transverse ((D.fi (j (φ q))).2 - (D.fi (j (Etop q.1))).2) at hv
  rw [← hag x _ hw _,← hag x _ hw0 _,hJ,h0] at hv
  refine ⟨?_,hw,?_⟩
  · change (H x).chart (j (φ q)) = Btop q.1 + (W x).transverse ((φ q).2-u)
    rw [← hBtop hq.1]
    change (H x).chart (j (φ q)) = (H x).chart (j (Etop q.1)) + _
    exact (sub_eq_iff_eq_add.1 hv).trans (add_comm _ _)
  · rw [(H x).local_level _ hw]
    rw [hJ]
    exact stripMap_wallHeight C h q

end TopComb.MW.LML
