module

public import TopComb.MW.Main.LMLTubeCompactWall
public import TopComb.MW.Main.LMLTubeShiftedCoverage

@[expose] public section

/-! # Normal patches and a compact marked transition for the surgery annulus -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p n : ℕ} {J : V (k+1) × ℝ → V n} {M : Set (V n)} {t : ℝ}

/-- The same shifted wall works for the bounded physical transition and both
hemisphere-globalization problems. The two charts retain neighborhoods of the
whole new disks after the shift. -/
theorem eventually_markedWall (ht : t∈Ioo (-1) 1)
    (P : NormalBallPatch k p (rimFootprint J (angularRibbonCut k ht).main) (J '' continuedBase k) M)
    (Q : NormalBallPatch k p (rimFootprint J (angularRibbonCut k ht).cap) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ W : PhysicalWall P Q hJ hi (t+ε),
      Nonempty (TubeWall.CompactRepresentative (t+ε) W.change) ∧
      (∀ x ∈ (angularRibbonCut k W.inside).main, P.paramBase ∈ 𝓝[continuedBase k] (x,1)) ∧
      (∀ x ∈ (angularRibbonCut k W.inside).cap, Q.paramBase ∈ 𝓝[continuedBase k] (x,1)) := by
  filter_upwards [eventually_physicalWall ht P Q hJ hi,eventually_angularPatchCoverage ht P Q hJ] with ε wall cover
  obtain ⟨W⟩ := wall
  exact ⟨W,W.wall.nonempty_compactRepresentative,cover W.inside⟩

/-- Positive-core surgery data produce the actual pair of local charts, a
compatible shifted cut, and a compact representative in the original rank. -/
theorem SurgeryData.exists_markedWall {d ni nr : ℕ} (D : SurgeryData d ni nr k)
    {J : V (k+1) × ℝ → V nr} (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    (hm : MapsTo J (continuedBase k) (D.M ∩ ball 0 1)) (hk : 0<k) (hd : 2*k+3≤ni+nr-d)
    {t : ℝ} (ht : t∈Ioo (-1) 1) :
    ∃ (P : NormalBallPatch k (D.q'-1) (rimFootprint J (angularRibbonCut k ht).main) (J '' continuedBase k) (D.M ∩ ball 0 1))
      (Q : NormalBallPatch k (D.q'-1) (rimFootprint J (angularRibbonCut k ht).cap) (J '' continuedBase k) (D.M ∩ ball 0 1))
      (ε : ℝ) (_ : 0<ε) (W : PhysicalWall P Q hJ hi (t+ε)),
      Nonempty (TubeWall.CompactRepresentative (t+ε) W.change) ∧
      (∀ x ∈ (angularRibbonCut k W.inside).main, P.paramBase ∈ 𝓝[continuedBase k] (x,1)) ∧
      (∀ x ∈ (angularRibbonCut k W.inside).cap, Q.paramBase ∈ 𝓝[continuedBase k] (x,1)) := by
  obtain ⟨P,Q,_⟩ := (angularRibbonCut k ht).exists_normal_patches D hJ hi hm hk hd
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,he,wall⟩ := (pos.and (eventually_markedWall ht P Q hJ hi)).exists
  exact ⟨P,Q,ε,he,wall⟩

end TopComb.MW.LinearFrame.LML
