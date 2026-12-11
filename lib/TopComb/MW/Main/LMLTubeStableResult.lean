module

public import TopComb.MW.Main.LMLTubePhysicalFilling
public import TopComb.MW.Main.LMLTubeMarkedWall
public import TopComb.MW.LML.TubeHemisphereGlueResult

@[expose] public section

/-! # The prescribed annular tube from a globalized stable sphere comparison -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Topology TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {d ni nr j r : ℕ} {D : SurgeryData d ni nr (j+1)} {t : ℝ}
  {A J : V ((j+1)+1) × ℝ → V nr} {H K : Set (V ((j+1)+1))}
  {P : NormalBallPatch (j+1) (D.q'-1) (rimFootprint J H) (J '' continuedBase (j+1)) (D.M ∩ ball 0 1)}
  {Q : NormalBallPatch (j+1) (D.q'-1) (rimFootprint J K) (J '' continuedBase (j+1)) (D.M ∩ ball 0 1)}
  {hJ : IsPiecewiseAffineOn J (continuedBase (j+1))} {hi : InjOn J (continuedBase (j+1))}

/-- A physical stable sphere change of coordinates on the shifted wall gives
the original-rank annular product, with the required earlier-time zero section. -/
theorem PhysicalWall.extendedTube_of_stableSphere (W : PhysicalWall P Q hJ hi t)
    (F : TubeWall.CompactRepresentative t W.change)
    (left : EqOn J A (CubeBd ((j+1)+1) ×ˢ Icc 0 1)) (hu : ∀ x ∈ CubeBd ((j+1)+1), A (x,1)=D.u x)
    (hdim : 2*(j+1)+3 ≤ ni+nr-d)
    (main : ∀ x ∈ (angularRibbonCut (j+1) W.inside).main, P.paramBase ∈ 𝓝[continuedBase (j+1)] (x,1))
    (cap : ∀ x ∈ (angularRibbonCut (j+1) W.inside).cap, Q.paramBase ∈ 𝓝[continuedBase (j+1)] (x,1))
    (G : PLEquiv (beltSphere (j+1) ((D.q'-1)+r)) (beltSphere (j+1) ((D.q'-1)+r)))
    (fix : ∀ x : beltCenter (j+1) ((D.q'-1)+r), (G.toHomeomorph ⟨x.val,beltCenter_subset _ _ x.2⟩).val=x.val)
    (realizes : ∀ x : CubeBd ((j+1)+1), angularHeight (j+1) x.val=t →
      TubeStableWall.RealizesChangeAt W.change G (beltZero ((D.q'-1)+r) x)) : Nonempty (ExtendedTube D A) := by
  let B := angularRibbonCut (j+1) W.inside
  have neighborhood {H : Set (V ((j+1)+1))} {T : Set (V ((j+1)+1) × ℝ)}
      (inc : H ⊆ CubeBd ((j+1)+1)) {x : V ((j+1)+1)} (h : T ∈ 𝓝[continuedBase (j+1)] (x,1)) :
      T ×ˢ Cube (D.q'-1) ∈ 𝓝[hemisphereParameters H (D.q'-1)] ((x,1),0) :=
    nhdsWithin_prod (nhdsWithin_mono _ (Set.prod_mono_left (t:=Icc (0:ℝ) 2) inc) h) self_mem_nhdsWithin
  apply W.extendedTube_of_filling F left hu hdim
    (fun x hx => neighborhood B.main_sub (main x hx)) (fun x hx => neighborhood B.cap_sub (cap x hx))
  exact W.rimExtends_of_stableSphere F (by dsimp [SurgeryData.q']; omega) (by dsimp [SurgeryData.q']; omega) G fix realizes

end TopComb.MW.LinearFrame.LML
