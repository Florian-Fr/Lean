module

public import TopComb.MW.LML.TubeHemisphereGluePhysical
public import TopComb.MW.LML.TubeEquatorCancellation
public import TopComb.MW.Main.LMLTubeCompactWall

@[expose] public section

/-!
# The original tube from a filled compact representative of the physical transition

All corrections and chart domains here come from the chosen physical normal patches.
Vanishing after any finite number of stabilizations gives the unstabilized tube,
with its original terminal parametrization and exact annular intersection.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {d ni nr j : ℕ} {D : SurgeryData d ni nr (j+1)} {t : ℝ}
  {A J : (V ((j+1)+1)) × ℝ → V nr} {H K : Set (V ((j+1)+1))}
  {P : NormalBallPatch (j+1) (D.q'-1) (rimFootprint J H) (J '' continuedBase (j+1)) (D.M ∩ ball 0 1)}
  {Q : NormalBallPatch (j+1) (D.q'-1) (rimFootprint J K) (J '' continuedBase (j+1)) (D.M ∩ ball 0 1)}
  {hJ : IsPiecewiseAffineOn J (continuedBase (j+1))} {hi : InjOn J (continuedBase (j+1))}

/-- A genuine filling of a bounded representative of the actual angular transition
suffices. The representative need agree with the physical map only on its own
positive-radius disk. -/
theorem PhysicalWall.extendedTube_of_filling (w : PhysicalWall P Q hJ hi t) (F : TubeWall.CompactRepresentative t w.change)
    (left : EqOn J A (CubeBd ((j+1)+1) ×ˢ Icc 0 1)) (hu : ∀ x ∈ CubeBd ((j+1)+1), A (x,1)=D.u x)
    (hdim : 2*(j+1)+3 ≤ ni+nr-d)
    (main : ∀ x ∈ (angularRibbonCut (j+1) w.inside).main, P.paramBase ×ˢ Cube (D.q'-1) ∈
      𝓝[hemisphereParameters (angularRibbonCut (j+1) w.inside).main (D.q'-1)] ((x,1),0))
    (cap : ∀ x ∈ (angularRibbonCut (j+1) w.inside).cap, Q.paramBase ×ˢ Cube (D.q'-1) ∈
      𝓝[hemisphereParameters (angularRibbonCut (j+1) w.inside).cap (D.q'-1)] ((x,1),0))
    (fill : RimExtends F.map) : Nonempty (ExtendedTube D A) := by
  let p := D.q'-1
  have dim : j+3 ≤ p+1 := by dsimp [p,SurgeryData.q']; omega
  have co : 4 ≤ p+1 := by dsimp [p,SurgeryData.q']; omega
  obtain ⟨a,wall,axis⟩ := angularRibbonCut_capAction_of_filling w.inside fill dim co F.fixes
  apply w.extendedTube_of_matchingCap left hu (by dsimp [SurgeryData.q']; omega) main cap a axis F.positive
  intro z hz small hc
  let v := TubeWall.project z.val
  have hv := TubeWall.project_mem w.inside hz
  let u : TubeEquator.normalDisk (CubeBd (j+1)) (p+1) F.radius := ⟨v,hv.1,mem_closedBall_zero_iff.2 small⟩
  let uv : TubeWall.window (j+1) p := ⟨v,hv⟩
  have ez : TubeWall.embed t u.val = z.val := TubeWall.embed_project hz.2
  obtain ⟨inc,edge⟩ := wall uv
  have src : (⟨TubeWall.embed t u.val,F.in_source u.2⟩ : overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient))=z := Subtype.ext ez
  have cap' : (⟨TubeWall.embed t uv.val,inc⟩ : hemisphereParameters (angularRibbonCut (j+1) w.inside).cap p)=⟨z.val,hc⟩ := Subtype.ext ez
  have rep := F.agrees u
  rw [src] at rep
  rw [cap'] at edge
  exact rep.symm.trans edge.symm

/-- Actual hemisphere patches admit a positive shift together with a single compact
representative. Any finite stabilization that extends gives the desired marked tube. -/
theorem eventually_physicalRim_suffices (ht : t ∈ Ioo (-1) 1)
    (P : NormalBallPatch (j+1) (D.q'-1) (rimFootprint J (angularRibbonCut (j+1) ht).main) (J '' continuedBase (j+1)) (D.M ∩ ball 0 1))
    (Q : NormalBallPatch (j+1) (D.q'-1) (rimFootprint J (angularRibbonCut (j+1) ht).cap) (J '' continuedBase (j+1)) (D.M ∩ ball 0 1))
    (hJ : IsPiecewiseAffineOn J (continuedBase (j+1))) (hi : InjOn J (continuedBase (j+1)))
    (left : EqOn J A (CubeBd ((j+1)+1) ×ˢ Icc 0 1)) (hu : ∀ x ∈ CubeBd ((j+1)+1), A (x,1)=D.u x)
    (hdim : 2*(j+1)+3 ≤ ni+nr-d) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ w : PhysicalWall P Q hJ hi (t+ε), ∃ F : TubeWall.CompactRepresentative (t+ε) w.change,
      ∀ r : ℕ, RimExtends (LML.stabilizeMany F.map r) → Nonempty (ExtendedTube D A) := by
  filter_upwards [eventually_physicalWall ht P Q hJ hi,eventually_shiftedPatchDomains ht P Q hJ hi] with ε hw near
  obtain ⟨w⟩ := hw
  obtain ⟨F⟩ := w.wall.nonempty_compactRepresentative
  obtain ⟨main,cap⟩ := near w.inside
  refine ⟨w,F,fun r stable => w.extendedTube_of_filling F left hu hdim main cap ?_⟩
  apply RimExtends.of_stabilizeMany (by dsimp [SurgeryData.q']; omega) (by dsimp [SurgeryData.q']; omega) _ r stable
  intro x
  exact F.fixes _ ⟨0,le_rfl,(zero_smul _ _).symm⟩

end TopComb.MW.LinearFrame.LML
