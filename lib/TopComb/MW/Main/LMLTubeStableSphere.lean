module

public import TopComb.MW.Main.LMLTubeGlobalTransition
public import TopComb.MW.Main.LMLTubeBeltRealizes
public import TopComb.MW.LML.TubeStableWallCoordinatesExternal

@[expose] public section

/-! # A stable sphere realizing the physical annular transition at every wall point -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- The two prescribed local products give a global stabilized sphere map fixing
the complete central sphere. Its germ along the displaced angular wall is the
actual physical change, with each auxiliary graph coordinate carried unchanged. -/
theorem PhysicalWall.exists_stable_sphere {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
    {J : (V (k+1)) × ℝ → V nr} {H K : Set (V (k+1))} {t : ℝ}
    {P : NormalBallPatch k (D.q'-1) (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1)}
    {Q : NormalBallPatch k (D.q'-1) (rimFootprint J K) (J '' continuedBase k) (D.M ∩ ball 0 1)}
    {hJ : IsPiecewiseAffineOn J (continuedBase k)} {hi : InjOn J (continuedBase k)}
    (W : PhysicalWall P Q hJ hi t) (dim : 2*k+3 ≤ ni+nr-d) (hm : MapsTo J (continuedBase k) (D.M ∩ ball 0 1))
    (nearP : ∀ x ∈ (angularRibbonCut k W.inside).main, P.paramBase ∈ 𝓝[continuedBase k] (x,1))
    (nearQ : ∀ x ∈ (angularRibbonCut k W.inside).cap, Q.paramBase ∈ 𝓝[continuedBase k] (x,1)) :
    ∃ F : PLEquiv (beltSphere k ((D.q'-1)+((d-nr)+(k+2)))) (beltSphere k ((D.q'-1)+((d-nr)+(k+2)))),
      (∀ z : beltCenter k ((D.q'-1)+((d-nr)+(k+2))),
        (F.toHomeomorph ⟨z.val,beltCenter_subset _ _ z.2⟩).val = z.val) ∧
      ∀ x : CubeBd (k+1), angularHeight k x.val=t →
        TubeStableWall.RealizesChangeAt W.change F (beltZero ((D.q'-1)+((d-nr)+(k+2))) x) := by
  obtain ⟨G⟩ := nonempty_continuedStableChart D hJ hi hm
  have rank : 3 ≤ (D.q'-1)+((d-nr)+(k+2)) := by
    dsimp [SurgeryData.q']
    omega
  obtain ⟨F,fix,near⟩ := W.exists_global_lift G nearP nearQ rank
    (TubeStableWall.source (D.q'-1) (d-nr) k) (TubeStableWall.globalNormalCoordinates D dim)
  exact ⟨F,fix,fun x hx => TubeStableWall.realizesChangeAt_of_localCoordinates W.change F x
    (near x.val ((mem_angularRibbon_wall W.inside).2 ⟨x.2,hx⟩))⟩

end TopComb.MW.LinearFrame.LML
