module

public import TopComb.MW.LML.AssemblyPair
public import TopComb.MW.LML.UpperWall
public import TopComb.MW.LML.SheetParameters

@[expose] public section

/-!
# Simultaneous recognition of the ambient upper ball and its moving-sheet trace

The ribbon collapses in the cut wall with the moving disk attached. A compatible
collapse of that disk to an interior point then identifies all sufficiently small
trace neighborhoods as balls. Using the same positive level for this conclusion
and for the ambient filling gives the proper pair on the actual moving sheet.
-/

noncomputable section

open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML.CutCoordinates.CommonNeighborhood

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {C : CutCoordinates D}
variable {Z : Set ((Fin nr → ℝ) × (Fin (d-nr) → ℝ))}

/-- The common compact neighborhood meets every ambient condition of the
upper-chart gluing interface. -/
def toUpperRegion (B : C.CommonNeighborhood Z D.othersᶜ) : UpperRegion C.toVerticalCut where
  carrier := B.upper
  in_ball := fun _ hp => (B.upper_subset_exterior hp).1
  outside := fun _ hp => (B.upper_subset_exterior hp).2
  off := disjoint_left.2 fun _ hp => (B.sublevel_sub hp).2

variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A} {Q : FixedChart T}

/-- The full prescribed lower face lies in the intrinsic boundary of the
ambient upper ball. -/
theorem seam_subset_boundary (B : C.CommonNeighborhood Z D.othersᶜ) (hZ : C.seamFace Q ⊆ Z)
    (hN : IsPLBallE d B.upper) :
    lowerMap Q C.toVerticalCut '' upperFace k D.q' D.ca D.β ⊆ plBoundary d B.toUpperRegion.carrier := by
  have hf : Module.finrank ℝ ((Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = d := by
    rw [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fin_fun]
    have := D.whitney_r
    omega
  change _ ⊆ plBoundary d B.upper
  rw [plBoundary_eq_frontier_of_finrank hf hN B.upper_poly.isClosed, ← model_face_eq (D:=D)]
  intro p hp
  have hface : p ∈ C.seamFace Q := hp
  have hfib := ((C.seamFace_eq_prod Q) ▸ hface).2
  exact B.spine_cut_frontier (hZ hface) (C.seamFiber_subset_cut hfib)

end TopComb.MW.LinearFrame.LML.CutCoordinates.CommonNeighborhood

namespace TopComb.MW.LML.UpperSpine

open LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
variable {C : CutCoordinates D} {Q : FixedChart T} (S : UpperSpine Q C)

/-- The located ribbon collapse preserves neighborhoods in the clipped
moving-sheet parameters with the whole spanning disk attached. -/
theorem expansion_parameterRibbon (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) {r : ℝ}
    (hcut : C.closedCut ⊆ ball 0 r) (hb : (C.seamFace Q ∪ S.filling) ⊆ ball 0 r) (hc : (C.seamFace Q ∪ S.filling) ⊆ C.carrier r) :
    ExpansionInv (D.sheetPreimage (C.carrier r)) (D.sheetPreimage (C.seamFace Q ∪ S.filling)) (D.sheetPreimage S.moving) ∅ := by
  let R := D.sheetPreimage (C.seamFace Q)
  let F := D.sheetPreimage (plBoundary (k+1) S.moving)
  let K := D.sheetPreimage S.moving
  let height := fun u : Fin ni → ℝ => (C.map.symm (D.fi u).2).1-1/2
  have hF : IsCompactPolyhedron F := by
    apply D.sheetPreimage_poly
    rw [S.moving_boundary, ← S.face_inter_moving]
    exact (C.seamFace_ball Q).isCompactPolyhedron'.inter S.moving_ball.isCompactPolyhedron'
  have hFK : F ⊆ K := fun _ hu => ⟨hu.1,plBoundary_subset (k+1) S.moving hu.2⟩
  have hZ : R ∪ K = D.sheetPreimage (C.seamFace Q ∪ S.filling) := S.parameterSpine_eq.symm
  have hsub : R ∪ K ⊆ D.sheetPreimage (C.carrier r) := by
    rw [hZ]
    exact fun _ hu => ⟨hu.1,hc hu.2⟩
  have hcharts (u) (hu : u ∈ R) := C.exists_movingWallChart Q (subset_union_left.trans hb) hu.1 hu.2
  have hzero (u) (hu : u ∈ R) : height u = 0 := by
    obtain ⟨W⟩ := hcharts u hu
    let w : W.source := ⟨u,interior_subset W.center_interior⟩
    exact (W.height w).symm.trans (W.seam_zero Q w hu.2)
  have hloc (u) (hu : u ∈ R) : ∃ H : WallCoordinates (D.sheetPreimage (C.carrier r)) height, u ∈ H.window := by
    obtain ⟨W⟩ := hcharts u hu
    obtain ⟨H,hw,_⟩ := W.exists_wallCoordinates
    exact ⟨H,hw⟩
  have he := expansionInv_of_local_wall (D.sheetPreimage_poly (C.isCompactPolyhedron_carrier hcut))
    hF (D.sheetPreimage_poly S.moving_ball.isCompactPolyhedron') isCompactPolyhedron_empty
    (empty_subset _) hsub (S.parameterRibbon_collapses hend) S.parameterRibbon_inter_moving hzero hloc
  rw [hZ,union_eq_right.2 hFK] at he
  exact he

/-- A boundary-compatible expansion of the marked moving disk to an interior
point recognizes every sufficiently small trace sublevel. -/
theorem eventually_trace_ball (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) {r : ℝ}
    (hcut : C.closedCut ⊆ ball 0 r) (hb : (C.seamFace Q ∪ S.filling) ⊆ ball 0 r) (hc : (C.seamFace Q ∪ S.filling) ⊆ C.carrier r)
    {p : Fin ni → ℝ} (hp : p ∈ interior (D.sheetPreimage (C.carrier r)))
    (he : ExpansionInv (D.sheetPreimage (C.carrier r)) (D.sheetPreimage S.moving) {p} ∅)
    {ψ} (hψ : IsNbhdFn (C.carrier r) (C.seamFace Q ∪ S.filling) ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBallE ni ({x ∈ C.carrier r | ψ x ≤ ε} ∩ D.fi '' Cube ni) := by
  have hM := C.isCompactPolyhedron_carrier hcut
  have hK : D.sheetPreimage S.moving ⊆ D.sheetPreimage (C.carrier r) := fun _ hu =>
    ⟨hu.1,hc (Or.inr ((S.moving_trace.symm ▸ hu.2).1))⟩
  have hexp := ExpansionInv.trans (D.sheetPreimage_poly hM) (D.sheetPreimage_poly S.moving_ball.isCompactPolyhedron')
    hK (S.expansion_parameterRibbon hend hcut hb hc) he
  filter_upwards [eventually_ball_of_expansion_to_interior_point hp hexp (D.sheetPreimage_nbhdFn hψ)] with ε hball
  obtain ⟨e⟩ := D.sheetPreimage_sublevel hM hψ.1 hψ.2.1 ε
  exact hball.of_plEquiv e

/-- Choose one compatible upper neighborhood whose ambient member and
moving-sheet trace are both balls, using the moving expansion on each carrier. -/
theorem exists_both_balls_of_movingExpansion (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (hmove : ∀ r : ℝ, 0 < r → r < 1 → C.closedCut ⊆ ball 0 r → (C.seamFace Q ∪ S.filling) ⊆ ball 0 r → (C.seamFace Q ∪ S.filling) ⊆ C.carrier r →
      ∃ p ∈ interior (D.sheetPreimage (C.carrier r)),
        ExpansionInv (D.sheetPreimage (C.carrier r)) (D.sheetPreimage S.moving) {p} ∅) :
    ∃ B : C.CommonNeighborhood (C.seamFace Q ∪ S.filling) D.othersᶜ, IsPLBallE d B.upper ∧ IsPLBallE ni B.trace := by
  have hF := (C.seamFace_ball Q).isCompactPolyhedron'
  have hwall : S.filling ∩ Prod.snd ⁻¹' C.closedCut ⊆ C.seamFace Q := S.cut_trace.subset.trans S.base_on_face
  have hcol := S.collapses_union_face hF.isClosed
  refine C.exists_commonNeighborhood_with (hF.union S.filling_ball.isCompactPolyhedron')
    (union_subset (C.seamFace_subset_exterior Q) S.exterior) D.others_cpt.isClosed.isOpen_compl
    (union_subset (disjoint_left.1 (C.seamFace_off Q)) (disjoint_left.1 S.off))
    (fun r ψ ε => IsPLBallE d {x ∈ C.carrier r | ψ x ≤ ε} ∧
      IsPLBallE ni ({x ∈ C.carrier r | ψ x ≤ ε} ∩ D.fi '' Cube ni)) ?_
  intro r hr0 hr1 hcut hb hc ψ hψ
  obtain ⟨p,hp,he⟩ := hmove r hr0 hr1 hcut hb hc
  exact (C.eventually_seam_ball Q hwall hcol hcut hb hc hψ).and (S.eventually_trace_ball hend hcut hb hc hp he hψ)

end TopComb.MW.LML.UpperSpine
