module

public import TopComb.MW.Main.LMLTubeCompactWall
public import TopComb.MW.Main.LMLTubeBeltCap
public import TopComb.MW.LML.TubeStableWallCoordinates

@[expose] public section

/-! # Transporting the two physical angular sides through stable coordinates -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "Param" => fun k p : ℕ => (V (k+1) × ℝ) × V p

variable {k p r n : ℕ}

namespace TubeStableWall

/-- Undo the time translation and discard all added normal coordinates. -/
def physicalPart (p r : ℕ) (z : BeltParam k (p+r)) : Param k p := ((z.1.1,z.1.2+1),splitL p r z.2)

theorem physicalPart_continuous (k p r : ℕ) : Continuous (physicalPart (k:=k) p r) :=
  ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add continuous_const)).prodMk
    ((splitL p r).continuous.comp continuous_snd)

theorem physicalPart_localPoint (z : Param k p) (a : V r) : physicalPart p r (localPoint z a)=z := by
  obtain ⟨⟨x,s⟩,w⟩ := z
  simp [physicalPart,localPoint,splitL_append]

theorem rebuild_localPoint (z : BeltParam k (p+r)) : localPoint (physicalPart p r z) (splitR p r z.2)=z := by
  obtain ⟨⟨x,s⟩,w⟩ := z
  simp [physicalPart,localPoint,append_split]

/-- On a full open germ of the stable sphere, the change of coordinates agrees
with the physical change on its own parameters and fixes every added coordinate. -/
def RealizesChangeAt {S T : Set (Param k p)} (g : PLEquiv S T)
    (G : PLEquiv (beltSphere k (p+r)) (beltSphere k (p+r))) (c : beltSphere k (p+r)) : Prop :=
  ∀ᶠ y : beltSphere k (p+r) in 𝓝 c, ∃ h : physicalPart p r y.val∈S,
    (G.toHomeomorph y).val = localPoint (g.toHomeomorph ⟨physicalPart p r y.val,h⟩).val (splitR p r y.val.2)

end TubeStableWall

/-- Weak and strict inequalities on the signed physical wall pull back through a
full-dimensional stabilized comparison, including where it moves angular parameters. -/
theorem PhysicalWall.stableSidesAt {J : V (k+1) × ℝ → V n} {M : Set (V n)} {H K : Set (V (k+1))} {t : ℝ}
    {P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M} {Q : NormalBallPatch k p (rimFootprint J K) (J '' continuedBase k) M}
    {hJ : IsPiecewiseAffineOn J (continuedBase k)} {hi : InjOn J (continuedBase k)}
    (W : PhysicalWall P Q hJ hi t) (G : PLEquiv (beltSphere k (p+r)) (beltSphere k (p+r)))
    (c : beltSphere k (p+r)) (zero : c.val.2=0) (realizes : TubeStableWall.RealizesChangeAt W.change G c) :
    ∀ᶠ y : beltSphere k (p+r) in 𝓝 c,
      (angularHeight k y.val.1.1 ≤ t ↔ angularHeight k (G.toHomeomorph y).val.1.1 ≤ t) ∧
      (angularHeight k y.val.1.1 < t ↔ angularHeight k (G.toHomeomorph y).val.1.1 < t) := by
  let S := overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient)
  let pull (y : beltSphere k (p+r)) := TubeStableWall.physicalPart p r y.val
  have inside : ∀ᶠ y in 𝓝 c, pull y ∈ S := realizes.mono (fun _ h => h.choose)
  have cz : (pull c).2=0 := by change splitL p r c.val.2=0;rw [zero,map_zero]
  let x : S := ⟨pull c,inside.self_of_nhds⟩
  have tr : Tendsto pull (𝓝 c) (𝓝[S] (pull c)) := tendsto_nhdsWithin_iff.2
    ⟨((TubeStableWall.physicalPart_continuous k p r).comp continuous_subtype_val).continuousAt,inside⟩
  obtain ⟨a,_,_,_,rep,_⟩ := W.change.exists_maps
  have side : ∀ᶠ z in 𝓝[S] x.val,
      (angularHeight k z.1.1 ≤ t ↔ angularHeight k (a z).1.1 ≤ t) ∧
      (angularHeight k z.1.1 < t ↔ angularHeight k (a z).1.1 < t) := by
    apply (eventually_nhds_subtype_iff S x _).1
    filter_upwards [W.sides x cz] with z hz
    rwa [rep z]
  filter_upwards [tr side,realizes] with y hy gy
  obtain ⟨h,eq⟩ := gy
  rw [eq]
  change (_ ↔ angularHeight k (W.change.toHomeomorph ⟨pull y,h⟩).val.1.1 ≤ t) ∧
    (_ ↔ angularHeight k (W.change.toHomeomorph ⟨pull y,h⟩).val.1.1 < t)
  rw [← rep ⟨pull y,h⟩]
  exact hy

/-- The global sphere map inherits the marked angular wall required by the cap
extraction on a full germ at each of its central wall points. -/
theorem PhysicalWall.beltWallSides {J : V (k+1) × ℝ → V n} {M : Set (V n)} {H K : Set (V (k+1))} {t : ℝ}
    {P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M} {Q : NormalBallPatch k p (rimFootprint J K) (J '' continuedBase k) M}
    {hJ : IsPiecewiseAffineOn J (continuedBase k)} {hi : InjOn J (continuedBase k)}
    (W : PhysicalWall P Q hJ hi t) (G : PLEquiv (beltSphere k (p+r)) (beltSphere k (p+r)))
    (realizes : ∀ x : CubeBd (k+1), angularHeight k x.val=t →
      TubeStableWall.RealizesChangeAt W.change G (beltZero (p+r) x)) : BeltWallSides G t :=
  fun x hx he => W.stableSidesAt G (beltZero (p+r) ⟨x,hx⟩) rfl (realizes ⟨x,hx⟩ he)

end TopComb.MW.LinearFrame.LML
