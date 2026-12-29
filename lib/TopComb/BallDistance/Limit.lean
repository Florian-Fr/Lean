module

public import TopComb.BallDistance.Cover

/-! # The limit for fixed target dimension in arXiv:2609.09652

A finite net supplies covering centers for every sufficiently large
dimension. Compactness of the target is enough for this argument.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open Metric Set GromovHausdorff Rips Filter Topology

theorem eventual_cover (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {r : ℝ} (hr : 0 < r) : ∀ᶠ m : ℕ in atTop, ∃ c : Fin m → Y, IsClosedCover dist r c := by
  classical
  obtain ⟨s,_,hf,h⟩ := finite_cover_balls_of_compact (X := Y) isCompact_univ hr
  let := hf.fintype
  filter_upwards [eventually_ge_atTop (Fintype.card s)] with m hm
  obtain ⟨i⟩ : Nonempty (s ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let g : Fin m → Y := Function.extend i (fun z : s => z.val) (fun _ => Classical.arbitrary Y)
  refine ⟨g,fun y => ?_⟩
  obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp (h (mem_univ y))
  refine ⟨i ⟨x,hx⟩,?_⟩
  unfold g
  rw [i.injective.extend_apply]
  exact (mem_ball.mp hd).le

theorem cover_tendsto_zero (n : ℕ) :
    Tendsto (fun m => coveringRadius (dist : Ball n → Ball n → ℝ) m) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventual_cover (Ball n) (half_pos hε)] with m hm
  have hn : 0 ≤ coveringRadius (dist : Ball n → Ball n → ℝ) m :=
    Real.sInf_nonneg (fun _ h => h.1)
  have hu : coveringRadius (dist : Ball n → Ball n → ℝ) m ≤ ε / 2 :=
    csInf_le ⟨0,fun _ h => h.1⟩ ⟨(half_pos hε).le,hm⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  linarith

theorem le_one (m n : ℕ) : ghDist (Ball m) (Ball n) ≤ 1 := by
  have h := distance_le_one (Space m) (Space n)
  rw [correspondenceEGHDist_eq_ofReal_ghDist,← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at h
  exact h

/-- The limiting distance in the abstract of arXiv:2609.09652. -/
theorem tendsto_one (n : ℕ) :
    Tendsto (fun m => ghDist (Ball m) (Ball n)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (cover_tendsto_zero n)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun m => le_one m n)
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact covering_bound m n hm

end TopComb.BallDistance
