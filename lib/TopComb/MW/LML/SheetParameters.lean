module

public import TopComb.MW.LML.UpperSpineNeighborhood
public import TopComb.MW.LML.MovingWall

@[expose] public section

/-!
# Pulling the common upper neighborhood into moving-sheet coordinates

The clipped carrier, the marked ribbon and the spanning disk can all be pulled
back to the original parameter cube. The same neighborhood function pulls back
as well. Its sublevels map exactly onto the trace used by the ambient construction.
-/

noncomputable section

open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.SurgeryData

variable {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
local notation "V" => (Fin nr → ℝ) × (Fin (d-nr) → ℝ)

/-- The preimage in the parameter cube, on which the moving sheet is embedded. -/
def sheetPreimage (X : Set V) : Set (Fin ni → ℝ) := Cube ni ∩ D.fi ⁻¹' X

theorem sheetPreimage_poly {X : Set V} (hX : IsCompactPolyhedron X) :
    IsCompactPolyhedron (D.sheetPreimage X) :=
  (isCell_closedBall ni).isCompactPolyhedron.inter_preimage D.fi_pl.isPLOn hX

theorem image_sheetPreimage (X : Set V) : D.fi '' D.sheetPreimage X = X ∩ D.fi '' Cube ni := by
  ext y
  constructor
  · rintro ⟨u,⟨hu,hX⟩,rfl⟩
    exact ⟨hX,⟨u,hu,rfl⟩⟩
  · rintro ⟨hy,u,hu,rfl⟩
    exact ⟨u,⟨hu,hy⟩,rfl⟩

/-- A collapse in the moving sheet pulls back to a collapse in the parameter cube. -/
theorem sheetPreimage_collapse {X Y : Set V} (h : Collapses X Y) (hY : IsCompact Y)
    (hX : X ⊆ D.fi '' Cube ni) : Collapses (D.sheetPreimage X) (D.sheetPreimage Y) := by
  let e := PLEquiv.ofInjOn (isCell_closedBall ni).isCompactPolyhedron D.fi_pl.isPLOn D.fi_inj
  obtain ⟨_,g,_,hg,_,hge⟩ := e.exists_maps
  have hgf (u : Cube ni) : g (D.fi u) = u :=
    (hge (e.toHomeomorph u)).trans (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply u))
  have hf (v) (hv : v ∈ D.fi '' Cube ni) : D.fi (g v) = v := by
    obtain ⟨u,hu,rfl⟩ := hv
    rw [hgf ⟨u,hu⟩]
  have him (Z : Set V) (hZ : Z ⊆ D.fi '' Cube ni) : g '' Z = D.sheetPreimage Z := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨w,hw,he⟩ := hZ hv
      rw [← he,hgf ⟨w,hw⟩]
      exact ⟨hw,show D.fi w ∈ Z from he.symm ▸ hv⟩
    · rintro ⟨hu,hz⟩
      exact ⟨D.fi u,hz,hgf ⟨u,hu⟩⟩
  have hc := h.image_of_isPLOn hY (hg.mono hX) (show InjOn g X from fun x hx y hy he =>
    ((hf x (hX hx)).symm.trans (congrArg D.fi he)).trans (hf y (hX hy)))
  rwa [him X hX,him Y (h.subset.trans hX)] at hc

/-- Pull back a neighborhood function, including its exact marked zero set. -/
theorem sheetPreimage_nbhdFn {X Z : Set V} {ψ : V → ℝ} (hψ : IsNbhdFn X Z ψ) :
    IsNbhdFn (D.sheetPreimage X) (D.sheetPreimage Z) (ψ ∘ D.fi) :=
  ⟨hψ.1.comp (D.fi_pl.isPLOn.mono inter_subset_left) (fun _ hx => hx.2),
    fun _ hu => hψ.2.1 _ hu.2, fun _ hu => (hψ.2.2 _ hu.2).trans (and_iff_right hu.1).symm⟩

/-- The full sublevel on parameters and the physical trace are PL homeomorphic. -/
theorem sheetPreimage_sublevel {X : Set V} {ψ : V → ℝ} (hX : IsCompactPolyhedron X)
    (hψ : TauCeti.IsPLOn ψ X) (h0 : ∀ x ∈ X, 0 ≤ ψ x) (ε : ℝ) :
    Nonempty (PLEquiv {u ∈ D.sheetPreimage X | (ψ ∘ D.fi) u ≤ ε}
      ({x ∈ X | ψ x ≤ ε} ∩ D.fi '' Cube ni)) := by
  let Z := {x ∈ X | ψ x ≤ ε}
  have hpoly := D.sheetPreimage_poly (isCompactPolyhedron_sublevel hX hψ h0 ε)
  have hs : {u ∈ D.sheetPreimage X | (ψ ∘ D.fi) u ≤ ε} = D.sheetPreimage Z := by
    ext u
    exact ⟨fun ⟨⟨hu,hx⟩,hε⟩ => ⟨hu,hx,hε⟩, fun ⟨hu,hx,hε⟩ => ⟨⟨hu,hx⟩,hε⟩⟩
  rw [hs]
  exact ⟨PLEquiv.ofInjOn' hpoly (D.fi_pl.isPLOn.mono inter_subset_left)
    (D.fi_inj.mono inter_subset_left) (D.image_sheetPreimage Z)⟩

end TopComb.MW.LinearFrame.SurgeryData

namespace TopComb.MW.LML.UpperSpine

open LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
variable {C : CutCoordinates D} {Q : FixedChart T} (S : UpperSpine Q C)

/-- The marked ribbon collapses in the parameter cube onto the boundary of the spanning disk. -/
theorem parameterRibbon_collapses (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    Collapses (D.sheetPreimage (C.seamFace Q))
      (D.sheetPreimage (plBoundary (k+1) S.moving)) := by
  have hc := C.seamTrace_collapses Q hend
  rw [← S.base_boundary,← S.moving_boundary] at hc
  have hX : (C.seamFace Q ∩ D.fi '' Cube ni) ⊆ D.fi '' Cube ni := inter_subset_right
  have hb := S.moving_ball.isPLSphere_plBoundary.isCompact
  have hp := D.sheetPreimage_collapse hc hb hX
  have he : D.sheetPreimage (C.seamFace Q ∩ D.fi '' Cube ni) = D.sheetPreimage (C.seamFace Q) := by
    ext u
    exact ⟨fun ⟨hu,hF,_⟩ => ⟨hu,hF⟩,fun ⟨hu,hF⟩ => ⟨hu,hF,mem_image_of_mem D.fi hu⟩⟩
  rwa [he] at hp

/-- The pulled-back zero set is precisely the union of the ribbon and the marked disk. -/
theorem parameterSpine_eq : D.sheetPreimage (C.seamFace Q ∪ S.filling) =
    D.sheetPreimage (C.seamFace Q) ∪ D.sheetPreimage S.moving := by
  ext u
  constructor
  · rintro ⟨hu,hF|hH⟩
    · exact Or.inl ⟨hu,hF⟩
    · exact Or.inr ⟨hu,S.moving_trace ▸ ⟨hH,mem_image_of_mem D.fi hu⟩⟩
  · rintro (⟨hu,hF⟩|⟨hu,hP⟩)
    · exact ⟨hu,Or.inl hF⟩
    · exact ⟨hu,Or.inr ((S.moving_trace.symm ▸ hP).1)⟩

theorem parameterRibbon_inter_moving : D.sheetPreimage S.moving ∩ D.sheetPreimage (C.seamFace Q) ⊆
    D.sheetPreimage (plBoundary (k+1) S.moving) := by
  intro u h
  exact ⟨h.1.1,S.moving_boundary.symm ▸ S.face_inter_moving.subset ⟨h.2.2,h.1.2⟩⟩

/-- The raised cap lies strictly inside the clipped parameter carrier. -/
theorem parameterCap_interior {r : ℝ} (hball : S.filling ⊆ ball 0 r) :
    D.sheetPreimage S.raised.cap ⊆ interior (D.sheetPreimage (C.carrier r)) := by
  rintro u ⟨hu,hcap⟩
  obtain ⟨w,hw,he⟩ := S.raised.cap_open hcap
  have he' := D.fi_inj (ball_subset_closedBall hw) hu he
  have huOpen : u ∈ ball 0 1 := he' ▸ hw
  have hmove : D.fi u ∈ S.moving := S.raised.moving_eq ▸ Or.inl hcap
  have hfill : D.fi u ∈ S.filling := (S.moving_trace.symm ▸ hmove).1
  let O := ball (0 : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) r ∩ Prod.snd ⁻¹' C.closedCutᶜ
  have hO : IsOpen O := isOpen_ball.inter (C.isCompactPolyhedron_closedCut.isClosed.isOpen_compl.preimage continuous_snd)
  have hfx : D.fi u ∈ O := ⟨hball hfill,S.raised.cap_clear _ hcap⟩
  have huN : Cube ni ∈ 𝓝 u := Filter.mem_of_superset (isOpen_ball.mem_nhds huOpen) ball_subset_closedBall
  have hpre := (D.fi_pl.isPLOn.continuousOn.continuousAt huN).preimage_mem_nhds (hO.mem_nhds hfx)
  apply mem_interior_iff_mem_nhds.2
  refine Filter.mem_of_superset (Filter.inter_mem huN hpre) ?_
  exact fun _ ⟨hx,hxb,hxc⟩ => ⟨hx,C.mem_carrier_iff.2 ⟨ball_subset_closedBall hxb,
    fun h => hxc (interior_subset h)⟩⟩

end TopComb.MW.LML.UpperSpine
