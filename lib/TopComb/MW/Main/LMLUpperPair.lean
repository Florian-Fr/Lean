module

public import TopComb.MW.LML.MovingFraming
public import TopComb.Unknot.LMLHudson
public import TopComb.MW.Main.Unknotting

@[expose] public section

/-!
# Extending a prescribed moving-disk parametrization to the upper box

The lower chart gives the map of the marked face and identifies its moving-sheet trace.
After fixed-boundary unknotting on the complementary face, Zeeman's ball theorem extends
the face and sheet maps to the ambient upper ball. The relative block-bundle construction
therefore only needs to produce a disk-times-disk chart with the prescribed rim values.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel TopComb.MW.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A} {C : VerticalCut D}

/-- The complementary face of this surgery lies in Hudson's source-connectivity and
codimension range. -/
theorem fixedBoundaryProductAt_surgery (D : SurgeryData d ni nr k) (h : FixedBoundaryProductStmt) :
    FixedBoundaryProductAt k (D.q' + D.ca) (d - 1) := by
  have := (upperPair_dimensions D).1
  have hca : k + 2 ≤ D.ca := by
    have := D.whitney_r
    have := D.k_le
    dsimp [SurgeryData.ca]
    omega
  have hβ : k + 2 ≤ D.β := by
    have := D.whitney_i
    have := D.k_le
    dsimp [SurgeryData.β]
    omega
  exact h k (D.q' + D.ca) (d - 1) (by omega) (by omega) (by omega)

/-- Given a proper target neighborhood and a sheet map agreeing with the lower chart on
the seam, extend it to the map of pairs required by the model assembly. -/
theorem UpperRegion.extension_of_markedPair_at (N : UpperRegion C) (Q : FixedChart T)
    (hudson : FixedBoundaryProductAt k (D.q' + D.ca) (d - 1))
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (g : PLEquiv (upperMoving k D.q' D.ca D.β) (N.carrier ∩ D.fi '' Cube ni))
    (agree : ∀ z (_hf : z ∈ upperFace k D.q' D.ca D.β) (hs : z ∈ upperMoving k D.q' D.ca D.β),
      (g.toHomeomorph ⟨z, hs⟩ : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = lowerMap Q C z) :
    Nonempty (N.Extension Q) := by
  let S := upperPair k D.q' D.ca D.β
  let f := fixedSeamEquiv Q C
  obtain ⟨hd, hni⟩ := upperPair_dimensions D
  let B : BallWithFace (k + D.q' + D.ca + D.β) (k + 1 + (D.q' + D.ca))
      ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) :=
    { ambient := N.carrier
      sheet := N.carrier ∩ D.fi '' Cube ni
      face := lowerMap Q C '' upperFace k D.q' D.ca D.β
      proper := by rw [hd, hni]; exact proper
      face_ball := S.face_ball.of_plEquiv f
      face_sub := by rw [hd]; exact face_sub }
  have hβ : k + 2 ≤ D.β := by
    have := D.whitney_i
    have := D.k_le
    dsimp [SurgeryData.β]
    omega
  obtain ⟨Φ, hΦface, hΦsheet⟩ :=
    S.extend_of_fixedBoundaryProductAt B (k := k) (p := D.q' + D.ca) (by omega) (by omega)
      (unknotBallStmt_all' _) ((show k + D.q' + D.ca + D.β + 1 = d - 1 by omega) ▸ hudson)
    f g (sheet_maps_seam Q g agree)
    (fun z hf hs => (fixedSeamEquiv_apply Q C ⟨z, hf⟩).trans (agree z hf hs).symm)
    upperOutsideEquiv upperOutsideEquiv_proper
  have hbox : S.ambient = upperBox D := upperAmbient_eq_upperBox D
  refine ⟨⟨Φ.cast hbox rfl,
    (mapsPair_of_extends Φ g S.proper.1.2.2 hΦsheet).cast hbox rfl, ?_⟩⟩
  intro z hz hs
  have hp : z ∈ upperBox D := ⟨hz, hs.ge⟩
  have ha : z ∈ upperAmbient k D.q' D.ca D.β := (upperAmbient_eq_upperBox D).symm ▸ hp
  have hf : z ∈ S.face := ⟨hs, ha.2⟩
  exact (PLEquiv.cast_apply _ _ _ _).trans ((hΦface z hf).trans (fixedSeamEquiv_apply Q C _))

/-- Only the disk chart and its specified rim values are needed from the relative framing.
The complementary-product map, its properness, the map of the bottom face, and the remaining
pointwise agreements are supplied by the model. -/
theorem UpperRegion.extension_of_framedDisk_at (N : UpperRegion C) (Q : FixedChart T)
    (hudson : FixedBoundaryProductAt k (D.q' + D.ca) (d - 1))
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (G : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (N.carrier ∩ D.fi '' Cube ni))
    (rim : ∀ p, p.val.1 ∈ CubeBd (k + 1) →
      (G.toHomeomorph p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) =
        lowerMap Q C (toPt (1 / 2) p.val.1 ((2 : ℝ) • p.val.2))) :
    Nonempty (N.Extension Q) := by
  let e := upperCupEquiv (k := k) (q := D.q') (ca := D.ca) (β := D.β)
  apply N.extension_of_markedPair_at Q hudson proper face_sub (e.symm.trans G)
  intro z hf hs
  let p := e.toHomeomorph.symm ⟨z, hs⟩
  have hep : upperCupMap (β := D.β) p.val = z :=
    (upperCupEquiv_apply p).symm.trans (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply ⟨z, hs⟩))
  have hbd : p.val.1 ∈ CubeBd (k + 1) := (upperCupMap_seam_iff p.val p.2.1).1
    ((congrArg Pt.s hep).trans (show z.s = 1 / 2 from hf.1))
  change (G.toHomeomorph p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = lowerMap Q C z
  rw [rim p hbd, ← hep, upperCupMap_rim hbd]

/-- The extension criterion in the actual surgery coordinates, starting with an unframed disk
trivialization whose boundary blocks occupy the prescribed ribbon. -/
theorem UpperRegion.extension_of_transition_at (N : UpperRegion C) (Q : FixedChart T)
    (hudson : FixedBoundaryProductAt k (D.q' + D.ca) (d - 1))
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (G₀ : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (N.carrier ∩ D.fi '' Cube ni))
    (trace : G₀.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q C))
    (lift : let sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni :=
        fun _ h => ⟨plBoundary_subset _ _ (face_sub h.1), h.2⟩
      RimExtends (rimTransition G₀ (seamRibbonEquiv Q C) sub trace)) :
    Nonempty (N.Extension Q) := by
  have sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni := fun _ h => ⟨plBoundary_subset _ _ (face_sub h.1), h.2⟩
  obtain ⟨G, hg⟩ := (framed_iff_transition_extends G₀ (seamRibbonEquiv Q C) sub trace).2 lift
  refine N.extension_of_framedDisk_at Q hudson proper face_sub G fun p hp => ?_
  let x : diskRim k (D.q' + D.ca) := ⟨p.val, hp, p.property.2⟩
  exact (hg x).trans (seamRibbonEquiv_apply Q C x)

/-- Apply marked-pair extension using Hudson's full range theorem. -/
theorem UpperRegion.extension_of_markedPair (N : UpperRegion C) (Q : FixedChart T)
    (hudson : FixedBoundaryProductStmt)
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (g : PLEquiv (upperMoving k D.q' D.ca D.β) (N.carrier ∩ D.fi '' Cube ni))
    (agree : ∀ z (_hf : z ∈ upperFace k D.q' D.ca D.β) (hs : z ∈ upperMoving k D.q' D.ca D.β),
      (g.toHomeomorph ⟨z, hs⟩ : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = lowerMap Q C z) :
    Nonempty (N.Extension Q) :=
  N.extension_of_markedPair_at Q (fixedBoundaryProductAt_surgery D hudson) proper face_sub g agree

/-- Apply the framed disk extension using Hudson's full range theorem. -/
theorem UpperRegion.extension_of_framedDisk (N : UpperRegion C) (Q : FixedChart T)
    (hudson : FixedBoundaryProductStmt)
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (G : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (N.carrier ∩ D.fi '' Cube ni))
    (rim : ∀ p, p.val.1 ∈ CubeBd (k + 1) →
      (G.toHomeomorph p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) =
        lowerMap Q C (toPt (1 / 2) p.val.1 ((2 : ℝ) • p.val.2))) :
    Nonempty (N.Extension Q) :=
  N.extension_of_framedDisk_at Q (fixedBoundaryProductAt_surgery D hudson) proper face_sub G rim

/-- Apply the rim transition criterion using Hudson's full range theorem. -/
theorem UpperRegion.extension_of_transition (N : UpperRegion C) (Q : FixedChart T)
    (hudson : FixedBoundaryProductStmt)
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (G₀ : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (N.carrier ∩ D.fi '' Cube ni))
    (trace : G₀.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q C))
    (lift : let sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni :=
        fun _ h => ⟨plBoundary_subset _ _ (face_sub h.1), h.2⟩
      RimExtends (rimTransition G₀ (seamRibbonEquiv Q C) sub trace)) :
    Nonempty (N.Extension Q) :=
  N.extension_of_transition_at Q (fixedBoundaryProductAt_surgery D hudson) proper face_sub G₀ trace lift

end TopComb.MW.LinearFrame.LML
