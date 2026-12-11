module

public import TopComb.MW.Main.LMLTubePhysicalWall

@[expose] public section

/-! # Coverage of the shifted angular disks by the original normal patches -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p n : ℕ} {J : V (k+1) × ℝ → V n} {M : Set (V n)} {t : ℝ}

/-- The two original patches already contain relative neighborhoods of every
point of the two new angular disks, simultaneously for all small positive shifts.
This choice precedes any subsequent correction or globalization of the charts. -/
theorem eventually_angularPatchCoverage (ht : t∈Ioo (-1) 1)
    (P : NormalBallPatch k p (rimFootprint J (angularRibbonCut k ht).main) (J '' continuedBase k) M)
    (Q : NormalBallPatch k p (rimFootprint J (angularRibbonCut k ht).cap) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ hs : t+ε ∈ Ioo (-1) 1,
      (∀ x ∈ (angularRibbonCut k hs).main, P.paramBase ∈ 𝓝[continuedBase k] (x,1)) ∧
      (∀ x ∈ (angularRibbonCut k hs).cap, Q.paramBase ∈ 𝓝[continuedBase k] (x,1)) := by
  let B := angularRibbonCut k ht
  obtain ⟨δ,hδ,near⟩ := Q.exists_rim_margin hJ B.cap_ball.isCompactPolyhedron'.isCompact B.cap_sub
  have margin : cthickening δ (B.cap ×ˢ ({1}:Set ℝ)) ∩ continuedBase k ⊆ Q.paramBase :=
    fun z hz => ⟨hz.2,near z hz.2 hz.1⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have inc : t≤t+ε := le_add_of_nonneg_right hε.1.le
  intro hs
  refine ⟨fun x hx => P.paramBase_around hJ B.main_sub (angularRibbonCut_main_mono ht hs inc hx),fun x hx => ?_⟩
  obtain ⟨y,hy,d⟩ := angularRibbonCut_cap_displacement ht hs inc hx
  have dxy : dist (x,(1:ℝ)) (y,1) ≤ ε := by simpa [Prod.dist_eq] using d
  have hm := relative_margin_after_shift (H:=B.cap ×ˢ ({1}:Set ℝ)) hε.2 (z:=(x,(1:ℝ))) ⟨(y,1),⟨hy,rfl⟩,dxy⟩ margin
  rw [cthickening_singleton _ (sub_nonneg.2 hε.2.le)] at hm
  exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (sub_pos.2 hε.2))) self_mem_nhdsWithin) hm

end TopComb.MW.LinearFrame.LML
