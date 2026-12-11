module

public import TopComb.MW.Main.LMLUpperPair
public import TopComb.MW.Main.LMLFixedChart
public import TopComb.MW.LML.BlockFraming

@[expose] public section

/-!
# The relative framing in the upper-model construction

The target face depends on the image of the fixed chart. A change in the framing preserves
that face and the entire moving ribbon. In the coordinates of the initial disk trivialization,
the new transition is its composition with the same change stabilized in the vertical variables.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel TopComb.MW.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A} {C : VerticalCut D}

/-- The marked face is the whole height-`1/2` slice of the original surgery box. -/
theorem upperFace_eq_seam (D : SurgeryData d ni nr k) :
    upperFace k D.q' D.ca D.β = modelBox k D.q' D.ca D.β ∩ {z | z.s = 1 / 2} := by
  ext z
  constructor
  · exact fun hz => ⟨(upperFace_sub_slab D hz).1, hz.1⟩
  · rintro ⟨hm, hs⟩
    have he : z.s = 1 / 2 := hs
    have ha : z ∈ upperAmbient k D.q' D.ca D.β :=
      (upperAmbient_eq_upperBox D).symm ▸ (show z ∈ upperBox D from ⟨hm, he.ge⟩)
    exact ⟨he, ha.2⟩

/-- The full target seam is the product of the horizontal image and the fixed-height
vertical face. In particular its image only depends on the image of the horizontal box. -/
theorem image_lowerMap_upperFace (Q : FixedChart T) (C : VerticalCut D) :
    lowerMap Q C '' upperFace k D.q' D.ca D.β =
      (Q.map '' qBox k D.q' D.β) ×ˢ (C.ψ '' ({(1 / 2 : ℝ)} ×ˢ closedBall 0 2)) := by
  ext y
  constructor
  · rintro ⟨z, ⟨hs, hx, hy, ha, hb⟩, rfl⟩
    exact ⟨⟨(z.x, z.y, z.b), ⟨mem_closedBall_zero_iff.1 hx, mem_closedBall_zero_iff.1 hy,
      mem_closedBall_zero_iff.1 hb⟩, rfl⟩, ⟨(z.s, z.a), ⟨hs, ha⟩, rfl⟩⟩
  · rintro ⟨⟨p, ⟨hx, hy, hb⟩, he⟩, ⟨v, ⟨hs, ha⟩, hv⟩⟩
    exact ⟨(v.1, p.1, p.2.1, v.2, p.2.2), ⟨hs, mem_closedBall_zero_iff.2 hx,
      mem_closedBall_zero_iff.2 hy, ha, mem_closedBall_zero_iff.2 hb⟩, Prod.ext he hv⟩

/-- Compute both transitions in the same initial disk chart. This equality preserves the
actual boundary values, including movement of the base off the zero section. -/
theorem rimTransition_changed {N : UpperRegion C} (Q : FixedChart T)
    (b : RibbonChange k D.q') (hb : b.FixesRay) (Q' : FixedChart (T.reparametrize b hb))
    (G₀ : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (N.carrier ∩ D.fi '' Cube ni))
    (sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni)
    (sub' : seamTrace Q' C ⊆ N.carrier ∩ D.fi '' Cube ni)
    (trace : G₀.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q C))
    (trace' : G₀.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q' C))
    (x : diskRim k (D.q' + D.ca)) :
    (rimTransition G₀ (seamRibbonEquiv Q' C) sub' trace').toHomeomorph x =
      (rimTransition G₀ (seamRibbonEquiv Q C) sub trace).toHomeomorph ((b.onDiskRim D.ca).toHomeomorph x) := by
  apply Subtype.ext
  have h := (rimTransition_apply G₀ (seamRibbonEquiv Q' C) sub' trace' x).trans
    ((seamRibbonEquiv_reparametrize Q C b hb Q' x).trans
      (rimTransition_apply G₀ (seamRibbonEquiv Q C) sub trace ((b.onDiskRim D.ca).toHomeomorph x)).symm)
  exact congrArg (fun u : Cube (k + 1) ×ˢ Cube (D.q' + D.ca) => (u : Wsp k D.q' D.ca))
    (G₀.toHomeomorph.injective (Subtype.ext h))

/-- Record the exact annular reparametrization used to cancel the given upper
transition. The final fixed chart can therefore realize just this block change. -/
theorem exists_upperConstruction_with_change (Q : FixedChart T) (C : VerticalCut D) (N : UpperRegion C)
    (hudson : FixedBoundaryProductAt k (D.q' + D.ca) (d - 1))
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (G₀ : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (N.carrier ∩ D.fi '' Cube ni))
    (trace : G₀.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q C))
    (c : RayCoordinates D.q') (a : RibbonChange k (D.q' - 1))
    (zero : ∀ x ∈ CubeBd (k+1), a.map (x, 0) = (x, 0))
    (kill : let sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni :=
        fun _ h => ⟨plBoundary_subset _ _ (face_sub h.1), h.2⟩
      RimExtends (((c.change a).onDiskRim D.ca).trans (rimTransition G₀ (seamRibbonEquiv Q C) sub trace))) :
    ∃ U : UpperConstruction Q, U.adjusted = T.reparametrize (c.change a) (c.change_fixesRay a zero) := by
  let b := c.change a
  have hb : b.FixesRay := c.change_fixesRay a zero
  refine ⟨⟨C, N, T.reparametrize b hb, T.reparametrize_image b hb, T.reparametrize_boundary b hb, ?_⟩, rfl⟩
  intro Q' hbox
  have hface : lowerMap Q' C '' upperFace k D.q' D.ca D.β = lowerMap Q C '' upperFace k D.q' D.ca D.β := by
    rw [image_lowerMap_upperFace, image_lowerMap_upperFace, hbox]
  have heq : seamTrace Q' C = seamTrace Q C := congrArg (· ∩ D.fi '' Cube ni) hface
  have hface' : lowerMap Q' C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier := hface ▸ face_sub
  have tr' : G₀.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q' C) := heq ▸ trace
  have sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni :=
    fun _ h => ⟨plBoundary_subset _ _ (face_sub h.1), h.2⟩
  have sub' : seamTrace Q' C ⊆ N.carrier ∩ D.fi '' Cube ni :=
    fun _ h => ⟨plBoundary_subset _ _ (hface' h.1), h.2⟩
  apply N.extension_of_transition_at Q' hudson proper hface' G₀ tr'
  exact rimExtends_of_agrees_on_corner kill fun x _ => rimTransition_changed Q b hb Q' G₀ sub sub' trace tr' x

/-- Supply a geometric target neighborhood, its initial disk trivialization, and a rank-
`q′−1` framing change that cancels its transition. This constructs the entire upper input
for the public LML assembly, before choosing the final lower chart. -/
theorem upperConstruction_of_relativeFraming_at (Q : FixedChart T) (C : VerticalCut D) (N : UpperRegion C)
    (hudson : FixedBoundaryProductAt k (D.q' + D.ca) (d - 1))
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (G₀ : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (N.carrier ∩ D.fi '' Cube ni))
    (trace : G₀.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q C))
    (c : RayCoordinates D.q') (a : RibbonChange k (D.q' - 1))
    (zero : ∀ x ∈ CubeBd (k+1), a.map (x, 0) = (x, 0))
    (kill : let sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni :=
        fun _ h => ⟨plBoundary_subset _ _ (face_sub h.1), h.2⟩
      RimExtends (((c.change a).onDiskRim D.ca).trans (rimTransition G₀ (seamRibbonEquiv Q C) sub trace))) :
    Nonempty (UpperConstruction Q) := by
  obtain ⟨U,_⟩ := exists_upperConstruction_with_change Q C N hudson proper face_sub G₀ trace c a zero kill
  exact ⟨U⟩

/-- Construct the upper input from a canceled transition using Hudson's full range theorem. -/
theorem upperConstruction_of_relativeFraming (Q : FixedChart T) (C : VerticalCut D) (N : UpperRegion C)
    (hudson : FixedBoundaryProductStmt)
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (G₀ : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (N.carrier ∩ D.fi '' Cube ni))
    (trace : G₀.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q C))
    (c : RayCoordinates D.q') (a : RibbonChange k (D.q' - 1))
    (zero : ∀ x ∈ CubeBd (k+1), a.map (x, 0) = (x, 0))
    (kill : let sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni :=
        fun _ h => ⟨plBoundary_subset _ _ (face_sub h.1), h.2⟩
      RimExtends (((c.change a).onDiskRim D.ca).trans (rimTransition G₀ (seamRibbonEquiv Q C) sub trace))) :
    Nonempty (UpperConstruction Q) :=
  upperConstruction_of_relativeFraming_at Q C N (fixedBoundaryProductAt_surgery D hudson)
    proper face_sub G₀ trace c a zero kill

/-- Relative block stability provides the required correction as soon as the initial disk
trivialization respects the prescribed boundary block structure. The rank inequality
comes directly from the hypothesis of LML. -/
theorem upperConstruction_of_blockStability (Q : FixedChart T) (C : VerticalCut D) (N : UpperRegion C)
    (hdim : 2 * k + 3 ≤ ni + nr - d)
    (hudson : FixedBoundaryProductStmt) (stability : BlockRimStabilityStmt)
    (proper : IsProperBallPair d ni N.carrier (N.carrier ∩ D.fi '' Cube ni))
    (face_sub : lowerMap Q C '' upperFace k D.q' D.ca D.β ⊆ plBoundary d N.carrier)
    (G₀ : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (N.carrier ∩ D.fi '' Cube ni))
    (trace : G₀.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q C))
    (blocks : let sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni :=
        fun _ h => ⟨plBoundary_subset _ _ (face_sub h.1), h.2⟩
      IsBlockRim (rimTransition G₀ (seamRibbonEquiv Q C) sub trace)) :
    Nonempty (UpperConstruction Q) := by
  have hq : k + 2 ≤ D.q' - 1 := by dsimp [SurgeryData.q']; omega
  let c := RayCoordinates.of_pos D.q' (by omega)
  have sub : seamTrace Q C ⊆ N.carrier ∩ D.fi '' Cube ni :=
    fun _ h => ⟨plBoundary_subset _ _ (face_sub h.1), h.2⟩
  let δ : BlockRim k (D.q' + D.ca) := ⟨rimTransition G₀ (seamRibbonEquiv Q C) sub trace, blocks⟩
  obtain ⟨a, ha⟩ := stability k D.q' D.ca hq c δ
  exact upperConstruction_of_relativeFraming Q C N hudson proper face_sub G₀ trace c
    a.radiusChange a.radiusChange_zero ha

/-- A proper upper neighborhood equipped with the initial disk trivialization of its moving
sheet. The two restrictions give the same boundary blocks. The framing itself may still
have nontrivial transition. -/
structure UnframedUpperNeighborhood (Q : FixedChart T) where
  cut : VerticalCut D
  region : UpperRegion cut
  proper : IsProperBallPair d ni region.carrier (region.carrier ∩ D.fi '' Cube ni)
  face : lowerMap Q cut '' upperFace k D.q' D.ca D.β ⊆ plBoundary d region.carrier
  disk : PLEquiv (Cube (k + 1) ×ˢ Cube (D.q' + D.ca)) (region.carrier ∩ D.fi '' Cube ni)
  trace : disk.MapsPair (diskRim k (D.q' + D.ca)) (seamTrace Q cut)
  blocks : let sub : seamTrace Q cut ⊆ region.carrier ∩ D.fi '' Cube ni :=
      fun _ h => ⟨plBoundary_subset _ _ (face h.1), h.2⟩
    IsBlockRim (rimTransition disk (seamRibbonEquiv Q cut) sub trace)

end TopComb.MW.LinearFrame.LML
