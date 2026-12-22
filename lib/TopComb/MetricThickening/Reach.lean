module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Nearest points below the reach

A subset of Euclidean space has reach at least `τ` if points at distance strictly
less than `τ` from the set have a unique nearest point in it. The projection onto
such a set is continuous throughout this open tube.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace TopComb

variable {d : ℕ}

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

/-- Every point in the open `τ`-neighborhood of `X` has a unique nearest point in `X`. -/
def HasReachAtLeast (X : Set (E d)) (τ : ℝ) : Prop :=
  ∀ y ∈ thickening τ X, ∃! p : E d, p ∈ X ∧ ∀ x ∈ X, dist y p ≤ dist y x

namespace HasReachAtLeast

variable {X : Set (E d)} {τ : ℝ} (h : HasReachAtLeast X τ) {x y : E d}

/-- Nearest-point projection on the open tube, extended by the identity elsewhere. -/
def proj (h : HasReachAtLeast X τ) (y : E d) : E d := by
  classical
  exact if hy : y ∈ thickening τ X then (h y hy).exists.choose else y

private theorem proj_spec (hy : y ∈ thickening τ X) :
    h.proj y ∈ X ∧ ∀ x ∈ X, dist y (h.proj y) ≤ dist y x := by
  rw [proj, dite_eq_left hy]
  exact (h y hy).exists.choose_spec

theorem proj_mem (hy : y ∈ thickening τ X) : h.proj y ∈ X := (h.proj_spec hy).1

theorem proj_dist_le (hy : y ∈ thickening τ X) (hx : x ∈ X) :
    dist y (h.proj y) ≤ dist y x :=
  (h.proj_spec hy).2 x hx

theorem proj_dist_lt (hy : y ∈ thickening τ X) : dist y (h.proj y) < τ := by
  obtain ⟨p, hp, hpy⟩ := mem_thickening_iff.mp hy
  exact (h.proj_dist_le hy hp).trans_lt hpy

theorem proj_eq_of_min (hy : y ∈ thickening τ X) (hx : x ∈ X)
    (hmin : ∀ z ∈ X, dist y x ≤ dist y z) : h.proj y = x :=
  (h y hy).unique (h.proj_spec hy) ⟨hx, hmin⟩

theorem proj_eq_self (hτ : 0 < τ) (hx : x ∈ X) : h.proj x = x :=
  h.proj_eq_of_min (mem_thickening_iff.mpr ⟨x, hx, by simpa⟩) hx
    fun _ _ ↦ by simp

include h in
theorem isClosed (hτ : 0 < τ) : IsClosed X := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  have ht : y ∈ thickening τ X := mem_thickening_iff.mpr (Metric.mem_closure_iff.mp hy τ hτ)
  have heq : y = h.proj y := by
    by_contra hn
    obtain ⟨x, hx, hlt⟩ := Metric.mem_closure_iff.mp hy _ (dist_pos.mpr hn)
    exact (h.proj_dist_le ht hx).not_gt hlt
  exact heq.symm ▸ h.proj_mem ht

/-- Outside an `ε`-ball about the nearest point, the distance to `y` has a positive gap. -/
private theorem proj_gap (hy : y ∈ thickening τ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ X, dist y x < dist y (h.proj y) + δ → dist x (h.proj y) < ε := by
  let p := h.proj y
  let K := (X ∩ closedBall y (dist y p + 1)) ∩ {z | ε ≤ dist z p}
  have hc : IsCompact K := ((isCompact_closedBall _ _).inter_left
    (h.isClosed (dist_nonneg.trans_lt (h.proj_dist_lt hy)))).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hg : ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ K, dist y p + δ ≤ dist y x := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, le_rfl, by simp [he]⟩
    obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
      (f := fun z ↦ dist y z)
    have hlt : dist y p < dist y z := by
      refine (h.proj_dist_le hy hz.1.1).lt_of_ne fun heq ↦ ?_
      have hpz : p = z := h.proj_eq_of_min hy hz.1.1
        fun w hw ↦ heq ▸ h.proj_dist_le hy hw
      have hh : ε ≤ dist z p := hz.2
      rw [hpz, dist_self] at hh
      exact hε.not_ge hh
    refine ⟨min 1 (dist y z - dist y p), lt_min one_pos (sub_pos.mpr hlt), min_le_left _ _, ?_⟩
    intro x hx
    exact le_trans (by linarith [min_le_right (1 : ℝ) (dist y z - dist y p)]) (hm hx)
  obtain ⟨δ, hδ, hδ', hgap⟩ := hg
  refine ⟨δ, hδ, fun x hx hlt ↦ ?_⟩
  by_contra! hbad
  have hm : x ∈ closedBall y (dist y p + 1) := by
    rw [mem_closedBall, dist_comm]
    exact hlt.le.trans (by gcongr)
  exact hlt.not_ge (hgap x ⟨⟨hx, hm⟩, hbad⟩)

theorem continuousOn_proj : ContinuousOn h.proj (thickening τ X) := by
  intro y hy
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hg⟩ := h.proj_gap hy hε
  refine ⟨δ / 2, half_pos hδ, fun z hz hd ↦ hg _ (h.proj_mem hz) ?_⟩
  linarith [dist_triangle y z (h.proj z), h.proj_dist_le hz (h.proj_mem hy),
    dist_triangle z y (h.proj y), dist_comm y z]

end HasReachAtLeast

end TopComb
