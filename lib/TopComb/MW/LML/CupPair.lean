module

public import TopComb.MW.LML.Cup
public import TopComb.MW.LML.AssemblyData
public import TopComb.Unknot.LMLBallPair
public import TopComb.Unknot.ColumnPair

@[expose] public section

/-!
# The marked ball pair of the upper surgery model

The upper rectangle contains the modeled moving sheet as a proper PL ball. Its marked face
is the entire face at height `1/2`. The cup parametrization restricts to a proper chart of
the sheet in the complementary face, as required by fixed-boundary unknotting.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Module Model SwapModel TopComb.UKCollar

variable {k q ca β : ℕ}

/-- The spatial coordinates at a single height of the box. -/
abbrev UpperBasePt (k q ca β : ℕ) :=
  (Fin (k + 1) → ℝ) × (Fin q → ℝ) × (Fin ca → ℝ) × (Fin β → ℝ)

/-- The spatial box of the marked face. -/
def upperBase (k q ca β : ℕ) : Set (UpperBasePt k q ca β) :=
  closedBall 0 2 ×ˢ (closedBall 0 2 ×ˢ (closedBall 0 2 ×ˢ closedBall 0 1))

/-- The closed upper ambient rectangle. -/
def upperAmbient (k q ca β : ℕ) : Set (Pt k q ca β) :=
  Icc (1 / 2) 4 ×ˢ upperBase k q ca β

/-- The bottom face of the upper rectangle, where the two charts are glued. -/
def upperFace (k q ca β : ℕ) : Set (Pt k q ca β) :=
  {(1 / 2 : ℝ)} ×ˢ upperBase k q ca β

theorem upperAmbient_eq_upperBox {d ni nr : ℕ} (D : SurgeryData d ni nr k) :
    upperAmbient k D.q' D.ca D.β = upperBox D := by
  ext z
  change ((1 / 2 ≤ z.s ∧ z.s ≤ 4) ∧ z.2 ∈ upperBase _ _ _ _) ↔ _
  simp only [upperBox, modelBox, upperBase, mem_inter_iff, Set.mem_ofPred_eq, mem_prod,
    mem_closedBall_zero_iff, Pt.s, Pt.x, Pt.y, Pt.a, Pt.b]
  grind

theorem isCell_upperBase : IsConvexCell (upperBase k q ca β) :=
  isCell_prod (isCell_closedBall_zero 2) (isCell_prod (isCell_closedBall_zero 2)
    (isCell_prod (isCell_closedBall_zero 2) (isCell_closedBall_zero 1)))

theorem isCell_upperAmbient : IsConvexCell (upperAmbient k q ca β) :=
  isCell_prod ⟨isConvexPolyhedron_Icc_real _ _, isCompact_Icc⟩ isCell_upperBase

private theorem interior_upperBase : interior (upperBase k q ca β) =
    ball 0 2 ×ˢ (ball 0 2 ×ˢ (ball 0 2 ×ˢ ball 0 1)) := by
  rw [upperBase, interior_prod_eq, interior_prod_eq, interior_prod_eq,
    interior_closedBall _ two_ne_zero, interior_closedBall _ two_ne_zero,
    interior_closedBall _ two_ne_zero, interior_closedBall _ one_ne_zero]

private theorem zero_mem_interior_upperBase : (0 : UpperBasePt k q ca β) ∈ interior (upperBase k q ca β) := by
  rw [interior_upperBase]
  exact ⟨mem_ball_self two_pos, mem_ball_self two_pos, mem_ball_self two_pos, mem_ball_self one_pos⟩

/-- A full-dimensional compact convex cell is a PL ball of the ambient dimension. -/
theorem ball_fullCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsConvexCell S) (hI : (interior S).Nonempty)
    {m : ℕ} (hm : finrank ℝ E = m) : IsPLBallE m S := by
  have hspan := (hS.1.convex.interior_nonempty_iff_affineSpan_eq_top).1 hI
  have H := isPLBall_of_isCell hS (hI.mono interior_subset)
  rwa [← direction_affineSpan, hspan, AffineSubspace.direction_top, finrank_top, hm] at H

theorem upperBase_ball : IsPLBallE (k + q + ca + β + 1) (upperBase k q ca β) :=
  ball_fullCell isCell_upperBase ⟨_, zero_mem_interior_upperBase⟩ (by simp [UpperBasePt, finrank_prod]; omega)

theorem upperAmbient_ball : IsPLBallE (k + q + ca + β + 2) (upperAmbient k q ca β) := by
  refine ball_fullCell isCell_upperAmbient ⟨(1, 0), ?_⟩ (by simp [Pt, finrank_prod]; omega)
  rw [upperAmbient, interior_prod_eq, interior_Icc]
  exact ⟨⟨by norm_num, by norm_num⟩, zero_mem_interior_upperBase⟩

/-- Insertion of the marked height is a PL equivalence onto the face. -/
def upperFaceEquiv : PLEquiv (upperBase k q ca β) (upperFace k q ca β) := by
  refine PLEquiv.ofInjOn' isCell_upperBase.isCompactPolyhedron
    ((TauCeti.IsPLOn.prodMk (isPLOn_const' (1 / 2 : ℝ) _) (isPLOn_continuousAffineMap
      (ContinuousLinearMap.id ℝ (UpperBasePt k q ca β)).toContinuousAffineMap _)) :
      TauCeti.IsPLOn (fun u => ((1 / 2 : ℝ), u)) _) (fun _ _ _ _ h => congrArg Prod.snd h) ?_
  ext z
  exact ⟨fun ⟨u, hu, he⟩ => he ▸ ⟨rfl, hu⟩,
    fun ⟨hs, hu⟩ => ⟨z.2, hu, Prod.ext (mem_singleton_iff.1 hs).symm rfl⟩⟩

theorem upperFaceEquiv_apply (u : upperBase k q ca β) :
    (upperFaceEquiv.toHomeomorph u : Pt k q ca β) = (1 / 2, (u : UpperBasePt k q ca β)) :=
  PLEquiv.ofInjOn'_apply _ _ _ _ _

theorem upperAmbient_face_sub :
    upperFace k q ca β ⊆ plBoundary (k + q + ca + β + 2) (upperAmbient k q ca β) := by
  rintro z ⟨hs, hu⟩
  have he : z.1 = 1 / 2 := hs
  rw [plBoundary_eq_frontier_of_finrank (by simp [Pt, finrank_prod]; omega)
    upperAmbient_ball isCell_upperAmbient.2.isClosed, frontier, isCell_upperAmbient.2.isClosed.closure_eq]
  refine ⟨⟨⟨he.ge, by rw [he]; norm_num⟩, hu⟩, ?_⟩
  rw [upperAmbient, interior_prod_eq, interior_Icc]
  exact fun h => (not_lt_of_ge he.le) h.1.1

theorem upperMoving_sub_ambient {z : Pt k q ca β} (hz : z ∈ upperMoving k q ca β) :
    z ∈ upperAmbient k q ca β := by
  obtain ⟨⟨⟨_, hs, hx, hy, ha, hb⟩, hlow⟩, _⟩ := hz
  exact ⟨⟨hlow, hs⟩, mem_closedBall_zero_iff.2 hx, mem_closedBall_zero_iff.2 hy,
    mem_closedBall_zero_iff.2 ha, mem_closedBall_zero_iff.2 hb⟩

private theorem upperMoving_bounds {z : Pt k q ca β} (hz : z ∈ upperMoving k q ca β) :
    ‖z.x‖ ≤ 1 ∧ z.s ≤ 2 ∧ z.w ≤ 2 ∧ z.b = 0 := by
  obtain ⟨hcup, hw, hb⟩ := upperMoving_iff.1 hz
  rcases hcup with ⟨hx, hs⟩ | ⟨hx, r, hr, hs⟩
  · exact ⟨hx, hs.le, hw, hb⟩
  · change z.s = 2 - 1 * r at hs
    exact ⟨hx.le, by linarith [hr.1], hw, hb⟩

private theorem upperMoving_interiorBase {z : Pt k q ca β} (hz : z ∈ upperMoving k q ca β) :
    z.2 ∈ interior (upperBase k q ca β) ↔ z.w < 2 := by
  obtain ⟨hx, _, _, hb⟩ := upperMoving_bounds hz
  have hxi : ‖z.x‖ < 2 := by linarith
  have hbi : ‖z.b‖ < 1 := by rw [hb, norm_zero]; exact one_pos
  rw [interior_upperBase]
  change (z.x ∈ ball 0 2 ∧ z.y ∈ ball 0 2 ∧ z.a ∈ ball 0 2 ∧ z.b ∈ ball 0 1) ↔ _
  simp only [mem_ball_zero_iff, hxi, hbi, true_and, and_true, Pt.w, max_lt_iff]

theorem upperMoving_ambientBoundary_iff {z : Pt k q ca β} (hz : z ∈ upperMoving k q ca β) :
    z ∈ plBoundary (k + q + ca + β + 2) (upperAmbient k q ca β) ↔ z.s = 1 / 2 ∨ z.w = 2 := by
  have hm := upperMoving_sub_ambient hz
  obtain ⟨_, hs, hw, _⟩ := upperMoving_bounds hz
  have hlow : 1 / 2 ≤ z.s := hm.1.1
  have htop : z.s < 4 := by linarith
  rw [plBoundary_eq_frontier_of_finrank (by simp [Pt, finrank_prod]; omega)
    upperAmbient_ball isCell_upperAmbient.2.isClosed, frontier, isCell_upperAmbient.2.isClosed.closure_eq,
    mem_sdiff, and_iff_right hm, upperAmbient, interior_prod_eq, interior_Icc]
  change (¬ ((1 / 2 < z.s ∧ z.s < 4) ∧ _)) ↔ _
  rw [and_iff_left htop, upperMoving_interiorBase hz]
  grind

theorem upperMoving_face_iff {z : Pt k q ca β} (hz : z ∈ upperMoving k q ca β) :
    z ∈ upperFace k q ca β ↔ z.s = 1 / 2 :=
  ⟨fun h => h.1, fun hs => ⟨hs, (upperMoving_sub_ambient hz).2⟩⟩

theorem upperMoving_faceBoundary_iff {z : Pt k q ca β} (hz : z ∈ upperMoving k q ca β) :
    z ∈ plBoundary (k + q + ca + β + 1) (upperFace k q ca β) ↔ z.s = 1 / 2 ∧ z.w = 2 := by
  have hm := (upperMoving_sub_ambient hz).2
  have hw := (upperMoving_bounds hz).2.2.1
  by_cases hs : z.s = 1 / 2
  · have he : ((1 / 2 : ℝ), z.2) = z := Prod.ext hs.symm rfl
    have H := upperFaceEquiv.image_plBoundary upperBase_ball ⟨z.2, hm⟩
    rw [upperFaceEquiv_apply, he] at H
    rw [H, plBoundary_eq_frontier_of_finrank (by simp [UpperBasePt, finrank_prod]; omega)
      upperBase_ball isCell_upperBase.2.isClosed, frontier, isCell_upperBase.2.isClosed.closure_eq,
      mem_sdiff, and_iff_right hm, upperMoving_interiorBase hz, and_iff_right hs, not_lt]
    exact ⟨le_antisymm hw, fun h => h.ge⟩
  · exact ⟨fun h => (hs ((upperMoving_face_iff hz).1 (plBoundary_subset _ _ h))).elim,
      fun h => (hs h.1).elim⟩

/-- The part of the product chart lying on the marked face. -/
abbrev diskRim (k p : ℕ) : Set ((Fin (k + 1) → ℝ) × (Fin p → ℝ)) :=
  CubeBd (k + 1) ×ˢ Cube p

theorem diskRim_subset {k p : ℕ} : diskRim k p ⊆ Cube (k + 1) ×ˢ Cube p :=
  Set.prod_mono_left sphere_subset_closedBall

theorem cupProduct_ball : IsPLBallE (k + 1 + (q + ca)) (Cube (k + 1) ×ˢ Cube (q + ca)) := by
  refine ball_fullCell (isCell_prod (isCell_closedBall_zero 1) (isCell_closedBall_zero 1))
    ⟨(0, 0), ?_⟩ (by simp [finrank_prod])
  rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero]
  exact ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩

theorem cupProduct_boundary_iff {p : Wsp k q ca} (hp : p ∈ Cube (k + 1) ×ˢ Cube (q + ca)) :
    p ∈ plBoundary (k + 1 + (q + ca)) (Cube (k + 1) ×ˢ Cube (q + ca)) ↔
      p.1 ∈ CubeBd (k + 1) ∨ p.2 ∈ CubeBd (q + ca) := by
  have hc := (isCell_prod (isCell_closedBall_zero 1) (isCell_closedBall_zero 1) :
    IsConvexCell (Cube (k + 1) ×ˢ Cube (q + ca))).2.isClosed
  rw [plBoundary_eq_frontier_of_finrank (by simp [finrank_prod]) cupProduct_ball hc, frontier,
    hc.closure_eq, mem_sdiff, and_iff_right hp, interior_prod_eq, Cube, Cube,
    interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero]
  change (¬ (p.1 ∈ ball 0 1 ∧ p.2 ∈ ball 0 1)) ↔ _
  simp only [mem_ball_zero_iff, CubeBd, mem_sphere_zero_iff_norm]
  have h₁ := mem_closedBall_zero_iff.1 hp.1
  have h₂ := mem_closedBall_zero_iff.1 hp.2
  grind

theorem upperCupEquiv_apply (p : Cube (k + 1) ×ˢ Cube (q + ca)) :
    ((upperCupEquiv (β := β)).toHomeomorph p : Pt k q ca β) = upperCupMap (p : Wsp k q ca) :=
  PLEquiv.ofInjOn'_apply _ _ _ _ _

theorem upperMoving_proper : IsProperBallPair (k + q + ca + β + 2) (k + 1 + (q + ca))
    (upperAmbient k q ca β) (upperMoving k q ca β) := by
  refine ⟨⟨upperAmbient_ball, cupProduct_ball.of_plEquiv upperCupEquiv, fun _ => upperMoving_sub_ambient⟩, ?_⟩
  ext z
  by_cases hz : z ∈ upperMoving k q ca β
  · rw [mem_inter_iff, and_iff_right hz]
    obtain ⟨p, hp, rfl⟩ := image_upperCupMap.symm ▸ hz
    have H := (upperCupEquiv (k := k) (q := q) (ca := ca) (β := β)).image_plBoundary cupProduct_ball ⟨p, hp⟩
    rw [upperCupEquiv_apply, cupProduct_boundary_iff hp] at H
    rw [H, upperMoving_ambientBoundary_iff hz, upperCupMap_seam_iff p hp.1, upperCupMap_side_iff]
  · exact ⟨fun h => (hz h.1).elim, fun h => (hz (plBoundary_subset _ _ h)).elim⟩

/-- The source marked ball pair, with ambient, face and sheet given in the actual surgery coordinates. -/
def upperPair (k q ca β : ℕ) : TopComb.MW.LML.BallWithFace (k + q + ca + β) (k + 1 + (q + ca)) (Pt k q ca β) where
  ambient := upperAmbient k q ca β
  sheet := upperMoving k q ca β
  face := upperFace k q ca β
  proper := upperMoving_proper
  face_ball := upperBase_ball.of_plEquiv upperFaceEquiv
  face_sub := upperAmbient_face_sub

theorem upperMoving_outside_iff {z : Pt k q ca β} (hz : z ∈ upperMoving k q ca β) :
    z ∈ (upperPair k q ca β).outside ↔ z.w = 2 := by
  let D := upperPair k q ca β
  constructor
  · intro h
    have hb := D.outside_sub h
    rcases (upperMoving_ambientBoundary_iff hz).1 hb with hs | hw
    · exact ((upperMoving_faceBoundary_iff hz).1
        ((D.mem_outside_of_mem_boundary hb).1 h ((upperMoving_face_iff hz).2 hs))).2
    · exact hw
  · intro hw
    refine (D.mem_outside_of_mem_boundary ((upperMoving_ambientBoundary_iff hz).2 (Or.inr hw))).2 ?_
    exact fun hf => (upperMoving_faceBoundary_iff hz).2 ⟨(upperMoving_face_iff hz).1 hf, hw⟩

theorem upperCup_mapsOutside : (upperCupEquiv (k := k) (q := q) (ca := ca) (β := β)).MapsPair
    (Cube (k + 1) ×ˢ CubeBd (q + ca)) ((upperPair k q ca β).sheet ∩ (upperPair k q ca β).outside) := by
  intro p
  have hm := (upperCupEquiv (β := β)).toHomeomorph p |>.property
  have hsheet : ((upperCupEquiv (β := β)).toHomeomorph p : Pt k q ca β) ∈ (upperPair k q ca β).sheet := hm
  rw [mem_inter_iff, and_iff_right hsheet, upperMoving_outside_iff hm, upperCupEquiv_apply,
    upperCupMap_side_iff]
  exact (and_iff_right p.2.1).symm

/-- The complementary product on the non-bottom faces of the upper ambient ball. -/
def upperOutsideEquiv : PLEquiv (Cube (k + 1) ×ˢ CubeBd (q + ca))
    ((upperPair k q ca β).sheet ∩ (upperPair k q ca β).outside) :=
  upperCupEquiv.restrictPair (Set.prod_mono_right sphere_subset_closedBall) inter_subset_left upperCup_mapsOutside

theorem upperOutsideEquiv_apply (z : Cube (k + 1) ×ˢ CubeBd (q + ca)) :
    ((upperOutsideEquiv (β := β)).toHomeomorph z : Pt k q ca β) = upperCupMap (z : Wsp k q ca) :=
  (PLEquiv.restrictPair_apply _ _ _ _ z).trans (upperCupEquiv_apply _)

/-- Properness in the complementary ambient face. Its boundary consists of the angular rim. -/
theorem upperOutsideEquiv_proper (z : Cube (k + 1) ×ˢ CubeBd (q + ca)) :
    ((upperOutsideEquiv (β := β)).toHomeomorph z : Pt k q ca β) ∈
      plBoundary (k + q + ca + β + 1) (upperPair k q ca β).outside ↔ z.val.1 ∈ CubeBd (k + 1) := by
  have hm := (upperOutsideEquiv (β := β)).toHomeomorph z |>.property
  rw [(upperPair k q ca β).outside_facts.2.1]
  change _ ∈ plBoundary _ (upperFace k q ca β) ↔ _
  rw [upperMoving_faceBoundary_iff hm.1,
    upperOutsideEquiv_apply, upperCupMap_seam_iff z.val z.property.1, upperCupMap_side_iff]
  exact and_iff_left z.property.2

end TopComb.MW.LinearFrame.LML
