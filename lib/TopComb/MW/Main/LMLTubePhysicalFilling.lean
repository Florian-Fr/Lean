module

public import TopComb.MW.Main.LMLTubeBeltCapGerm
public import TopComb.MW.Main.LMLTubeStableSigns
public import TopComb.MW.LML.TubeEquatorGermFilling
public import TopComb.MW.LML.TubeStableWallCoordinatesMargin

@[expose] public section

/-! # Filling the physical equatorial transition in its original normal rank

The two globalized hemisphere gauges agree with the actual chart transition
near the displaced wall. Comparing this equality on a uniform normal disk
identifies their action with repeated stabilization of the compact clutching
map. Restriction to the cap and cancellation preserve the whole inward
longitudinal half-diameter, including its parametrization.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "Param" => fun k p : ℕ => (V (k+1) × ℝ) × V p

namespace TubeWall.CompactRepresentative

variable {j p r : ℕ} {t : ℝ} {S T : Set (Param (j+1) p)} {g : PLEquiv S T}

/-- On the old wall coordinates, stabilizing the compact representative
applies the physical change and retains every auxiliary coordinate. -/
theorem stable_agrees (F : CompactRepresentative t g) (z : diskRim j ((p+1)+r)) (hz : ‖z.val.2‖ ≤ F.radius) :
    ∃ h : TubeWall.embed t (rimPrefix r z).val ∈ S,
      TubeStableWall.embed p r t ((stabilizeMany F.map r).toHomeomorph z).val =
        TubeStableWall.localPoint (g.toHomeomorph ⟨TubeWall.embed t (rimPrefix r z).val,h⟩).val (splitR (p+1) r z.val.2) := by
  have hn : ‖(rimPrefix r z).val.2‖ ≤ ‖z.val.2‖ := by
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm z.val.2 (i.castAdd r)
  have hd : (rimPrefix r z).val ∈ TubeEquator.normalDisk (CubeBd (j+1)) (p+1) F.radius :=
    ⟨z.2.1,mem_closedBall_zero_iff.2 (hn.trans hz)⟩
  refine ⟨F.in_source hd,?_⟩
  exact (TubeStableWall.embed_stabilizeMany (k:=j) (p:=p) (r:=r) F.map t z).trans
    (congrArg (fun u => TubeStableWall.localPoint u (splitR (p+1) r z.val.2)) (F.agrees ⟨_,hd⟩))

/-- A sphere change realizing the physical comparison at every wall center
agrees with the stabilized compact representative on one positive radius. -/
theorem exists_stableSphereAgreement (F : CompactRepresentative t g) (ht : t ∈ Ioo (-1) 1)
    (G : PLEquiv (beltSphere (j+1) (p+r)) (beltSphere (j+1) (p+r)))
    (realizes : ∀ (x : V (j+1)) (hx : x ∈ CubeBd (j+1)), TubeStableWall.RealizesChangeAt g G
      (beltZero (p+r) ⟨Fin.snoc x t,(snoc_angular_rim ht).2 hx⟩)) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : diskRim j ((p+1)+r), ‖z.val.2‖ ≤ η →
      ∃ h : TubeStableWall.embed p r t z.val ∈ beltSphere (j+1) (p+r),
        (G.toHomeomorph ⟨TubeStableWall.embed p r t z.val,h⟩).val =
          TubeStableWall.embed p r t ((stabilizeMany F.map r).toHomeomorph z).val := by
  let U : Set (BeltParam (j+1) (p+r)) := {y | ∃ (hy : y ∈ beltSphere (j+1) (p+r))
    (hs : TubeStableWall.physicalPart p r y ∈ S), (G.toHomeomorph ⟨y,hy⟩).val =
      TubeStableWall.localPoint (g.toHomeomorph ⟨_,hs⟩).val (splitR p r y.2)}
  have near (x : V (j+1)) (hx : x ∈ CubeBd (j+1)) :
      U ∈ 𝓝[beltSphere (j+1) (p+r)] (((Fin.snoc x t : V ((j+1)+1)),0),0) := by
    let c := beltZero (p+r) ⟨Fin.snoc x t,(snoc_angular_rim ht).2 hx⟩
    apply (eventually_nhds_subtype_iff _ c (fun y => y ∈ U)).1
    exact (realizes x hx).mono fun y ⟨hs,eq⟩ => ⟨y.2,hs,eq⟩
  obtain ⟨a,ha,_,uniform⟩ := TubeStableWall.exists_uniform_sphereWall near
  refine ⟨min a F.radius,lt_min ha F.positive,fun z hz => ?_⟩
  obtain ⟨hs,eq⟩ := F.stable_agrees z (hz.trans (min_le_right _ _))
  obtain ⟨hG,hy,ge⟩ := uniform t ht (by simpa only [sub_self,abs_zero] using ha.le)
    z.val.1 z.2.1 z.val.2 (hz.trans (min_le_left _ _))
  have old : TubeStableWall.physicalPart p r (TubeStableWall.embed p r t z.val) = TubeWall.embed t (rimPrefix r z).val := by
    rw [TubeStableWall.embed_localPoint,TubeStableWall.physicalPart_localPoint]
    rfl
  have aux : splitR p r (TubeStableWall.embed p r t z.val).2 = splitR (p+1) r z.val.2 := splitR_append _ _
  have atOld := congrArg (fun u : S => (g.toHomeomorph u).val) (show (⟨_,hy⟩ : S) = ⟨_,hs⟩ from Subtype.ext old)
  exact ⟨hG,ge.trans ((congrArg₂ TubeStableWall.localPoint atOld aux).trans eq.symm)⟩

/-- A central-sphere-fixed stable comparison that realizes the physical
overlap and its two angular sides gives an exact marked filling in the
unaugmented normal coordinates. -/
theorem exists_filling (F : CompactRepresentative t g) (ht : t ∈ Ioo (-1) 1) (dim : j+3 ≤ p+1) (codim : 4 ≤ p+1)
    (G : PLEquiv (beltSphere (j+1) (p+r)) (beltSphere (j+1) (p+r)))
    (fix : ∀ x : beltCenter (j+1) (p+r), (G.toHomeomorph ⟨x.val,beltCenter_subset _ _ x.2⟩).val=x.val)
    (sides : BeltWallSides G t)
    (realizes : ∀ (x : V (j+1)) (hx : x ∈ CubeBd (j+1)), TubeStableWall.RealizesChangeAt g G
      (beltZero (p+r) ⟨Fin.snoc x t,(snoc_angular_rim ht).2 hx⟩)) :
    ∃ H : PLEquiv (Cube (j+1) ×ˢ Cube (p+1)) (Cube (j+1) ×ˢ Cube (p+1)),
      (∀ z : TubeWall.window (j+1) p, (H.toHomeomorph ⟨z.val,sphere_subset_closedBall z.2.1,z.2.2⟩).val =
        (F.map.toHomeomorph z).val) ∧
      ∀ z : Cube (j+1) ×ˢ Cube (p+1), z.val.2 ∈ poleRay (northPole p) → H.toHomeomorph z=z := by
  obtain ⟨C⟩ := BeltCapChart.nonempty (j+1) p r ht
  obtain ⟨A,hA⟩ := C.exists_markedCapGerm G fix sides
  obtain ⟨σ,hσ,margin⟩ := A.margin
  obtain ⟨η,hη,agrees⟩ := F.exists_stableSphereAgreement ht G realizes
  have hp : northPole p ∈ CubeBd (p+1) := mem_sphere_iff_exists.2
    ⟨mem_closedBall_iff_abs.1 (snoc_mem_cube.2 ⟨mem_closedBall_self zero_le_one,by norm_num⟩),
      Fin.last _,by rw [northPole,Fin.snoc_last,abs_one]⟩
  apply TubeEquator.exists_markedFilling_of_diskGerm dim codim F.map ⟨northPole p,hp⟩ F.fixes
    A.source_poly A.source_sub A.target_sub A.change hσ margin A.zero A.wall hη
  intro z hz h
  let u : A.source := ⟨z.val,h⟩
  let v := A.change.toHomeomorph u
  have wall : v.val.1 ∈ CubeBd (j+1) := ((A.wall u).2 z.2).1
  obtain ⟨hs,eq⟩ := agrees z hz
  have same : C.sphereMap ⟨u.val,A.source_sub u.2⟩ = ⟨TubeStableWall.embed p r t z.val,hs⟩ :=
    Subtype.ext (C.edge _ z.2.1)
  have ev := ((C.edge ⟨v.val,A.target_sub v.2⟩ wall).symm.trans (hA u)).trans
    ((congrArg (fun y => (G.toHomeomorph y).val) same).trans eq)
  simpa only [TubeStableWall.project_embed] using congrArg (TubeStableWall.project p r) ev

end TubeWall.CompactRepresentative

/-- The global comparison of the two actual hemisphere gauges kills the
original compact clutching obstruction at precisely the chosen physical wall. -/
theorem PhysicalWall.rimExtends_of_stableSphere {j p r n : ℕ} {t : ℝ}
    {J : V ((j+1)+1) × ℝ → V n} {M : Set (V n)} {H K : Set (V ((j+1)+1))}
    {P : NormalBallPatch (j+1) p (rimFootprint J H) (J '' continuedBase (j+1)) M}
    {Q : NormalBallPatch (j+1) p (rimFootprint J K) (J '' continuedBase (j+1)) M}
    {hJ : IsPiecewiseAffineOn J (continuedBase (j+1))} {hi : InjOn J (continuedBase (j+1))}
    (W : PhysicalWall P Q hJ hi t) (F : TubeWall.CompactRepresentative t W.change)
    (dim : j+3 ≤ p+1) (codim : 4 ≤ p+1)
    (G : PLEquiv (beltSphere (j+1) (p+r)) (beltSphere (j+1) (p+r)))
    (fix : ∀ x : beltCenter (j+1) (p+r), (G.toHomeomorph ⟨x.val,beltCenter_subset _ _ x.2⟩).val=x.val)
    (realizes : ∀ (x : CubeBd ((j+1)+1)), angularHeight (j+1) x.val=t →
      TubeStableWall.RealizesChangeAt W.change G (beltZero (p+r) x)) : RimExtends F.map := by
  obtain ⟨A,edge,_⟩ := F.exists_filling W.inside dim codim G fix (W.beltWallSides G realizes)
    (fun x hx => realizes ⟨Fin.snoc x t,(snoc_angular_rim W.inside).2 hx⟩
      (show (Fin.snoc x t : V ((j+1)+1)) (Fin.last (j+1)) = t from Fin.snoc_last ..))
  exact ⟨A,edge⟩

end TopComb.MW.LinearFrame.LML
