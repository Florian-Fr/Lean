module

public import TopComb.GraphDistortion.Six

/-! # Optimality of the circle constant -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric Real

variable {u t x a : ℝ}

theorem exists_zone (hx : x ∈ Icc 0 (6*u)) :
    ∃ a, Zone u t x a := by
  simp only [Zone,mem_Icc] at *
  by_cases h : x ≤ t
  · exact ⟨_, .inl ⟨hx.1,h,rfl⟩⟩
  by_cases h₁ : x ≤ 3*u-t
  · exact ⟨_, .inr (.inl ⟨le_of_not_ge h,h₁,rfl⟩)⟩
  by_cases h₂ : x ≤ 3*u
  · exact ⟨_, .inr (.inr (.inl ⟨le_of_not_ge h₁,h₂,rfl⟩))⟩
  by_cases h₃ : x ≤ 3*u+t
  · exact ⟨_, .inr (.inr (.inr (.inl ⟨le_of_not_ge h₂,h₃,rfl⟩)))⟩
  rcases le_total x (6*u-t) with h₄ | h₄
  · exact ⟨_, .inr (.inr (.inr (.inr (.inl ⟨le_of_not_ge h₃,h₄,rfl⟩))))⟩
  exact ⟨_, .inr (.inr (.inr (.inr (.inr ⟨h₄,hx.2,rfl⟩))))⟩

/-- The six sample points. -/
def six (u t : ℝ) : Set Loop := {y | ∃ x a, Zone u t x a ∧ (a : Loop) = y}

theorem six_finite (u t : ℝ) : (six u t).Finite := by
  let S : Set ℝ := {3*u/2,u/2+t,5*u/2,9*u/2,11*u/2-t,7*u/2}
  refine (show S.Finite by unfold S; simp).image (fun a : ℝ => (a : Loop)) |>.subset ?_
  rintro _ ⟨x,a,h,rfl⟩
  refine ⟨a,?_,rfl⟩
  simp only [S, mem_insert_iff,mem_singleton_iff]
  unfold Zone at h
  tauto

theorem six_cover (ht : u/2 < t) (ht' : t < u) (hx : x ∈ Icc 0 (6*u)) :
    ∃ a : ℝ, (a : Loop) ∈ six u t ∧ |x-a| ≤ u/2+t := by
  by_cases h : x ≤ 2*u
  · exact ⟨u/2+t, ⟨t,_,Or.inr (.inl ⟨le_rfl,by linarith,rfl⟩),rfl⟩,
      abs_le.mpr (by constructor <;> linarith [hx.1])⟩
  by_cases h₁ : x ≤ 3*u
  · exact ⟨5*u/2, ⟨3*u,_,Or.inr (.inr (.inl ⟨by linarith,le_rfl,rfl⟩)),rfl⟩,
      abs_le.mpr (by constructor <;> linarith)⟩
  by_cases h₂ : x ≤ 4*u
  · exact ⟨7*u/2, ⟨6*u,_,Or.inr (.inr (.inr (.inr (.inr ⟨by linarith,le_rfl,rfl⟩)))),rfl⟩,
      abs_le.mpr (by constructor <;> linarith)⟩
  exact ⟨11*u/2-t, ⟨6*u-t,_,Or.inr (.inr (.inr (.inr (.inl ⟨by linarith,le_rfl,rfl⟩)))),rfl⟩,
    abs_le.mpr (by constructor <;> linarith [hx.2])⟩

theorem six_gap (hu : 6*u = 2*π) (ht : u/2 < t) (ht' : t < u) :
    gap (six u t) = ENNReal.ofReal (u/2+t) := by
  apply le_antisymm
  · apply gap_le
    intro z
    obtain ⟨x,hx,rfl⟩ := arc_coordinate z 0
    obtain ⟨a,ha,hd⟩ := six_cover ht ht' (show x ∈ Icc 0 (6*u) from
      ⟨hx.1,by linarith [hx.2]⟩)
    refine ⟨a,ha,?_⟩
    rw [arc_dist (by linarith)]
    exact (min_le_left _ _).trans hd
  · apply le_trans _ (infEDist_le_hausdorffEDist_of_mem (mem_univ (0 : Loop)))
    apply le_infEDist.mpr
    rintro _ ⟨x,a,hz,rfl⟩
    have hb := (zone_bound ht ht' hz).2
    rw [edist_dist,dist_comm,← AddCircle.coe_zero (2*π),
      arc_dist_of_le (by linarith [hb.1]) (by linarith [hb.2])]
    exact ENNReal.ofReal_le_ofReal (le_min (by linarith [hb.1]) (by linarith [hb.2]))

theorem six_match (hu : 6*u = 2*π) (ht : u/2 < t) (ht' : t < u) :
    Nonempty (Match (six u t) (2*u)) := by
  refine ⟨⟨fun z w => ∃ x a, Zone u t x a ∧ (x : Loop) = z ∧ (a : Loop) = w,
    fun z => ?_,?_,?_,?_⟩⟩
  · obtain ⟨x,hx,rfl⟩ := arc_coordinate z 0
    obtain ⟨a,ha⟩ := exists_zone (t := t) (show x ∈ Icc 0 (6*u) from
      ⟨hx.1,by linarith [hx.2]⟩)
    exact ⟨a,x,a,ha,rfl,rfl⟩
  · rintro _ ⟨x,a,hz,rfl⟩
    exact ⟨x,x,a,hz,rfl,rfl⟩
  · rintro _ _ ⟨x,a,hz,rfl,rfl⟩
    exact ⟨x,a,hz,rfl⟩
  · rintro _ _ _ _ ⟨x,a,hx,rfl,rfl⟩ ⟨y,b,hy,rfl,rfl⟩
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := zone_bound ht ht' hx
    obtain ⟨⟨h₅,h₆⟩,⟨h₇,h₈⟩⟩ := zone_bound ht ht' hy
    rw [arc_dist (abs_le.mpr (by constructor <;> linarith)),
      arc_dist (abs_le.mpr (by constructor <;> linarith)), ← hu]
    exact zone_dist ht ht' hx hy

/-- **Theorem 5.2.** Every excess in the stated range is attained with
Gromov–Hausdorff distance exactly `π/3`. -/
theorem circle_optimal {ε : ℝ} (h : 0 < ε) (he : ε < π/6) :
    ∃ S : Set Loop, S.Nonempty ∧ IsCompact S ∧ gap S = ENNReal.ofReal (π/3+ε) ∧
      correspondenceEGHDist Loop S = ENNReal.ofReal (π/3) ∧
      correspondenceEGHDist Loop S < gap S := by
  let u := π/3
  let t := u/2+ε
  have hu : 6*u = 2*π := by unfold u; ring
  have ht : u/2 < t := by unfold t; linarith
  have ht' : t < u := by unfold t u; linarith
  have hg := six_gap hu ht ht'
  rw [show u/2+t = π/3+ε by unfold t u; ring] at hg
  obtain ⟨R⟩ := six_match hu ht ht'
  have hl : ENNReal.ofReal (π/3) < gap (six u t) := by
    rw [hg,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  refine ⟨_,?_,(six_finite _ _).isCompact,hg,le_antisymm R.upper ?_,R.upper.trans_lt hl⟩
  · obtain ⟨y,hy⟩ := R.left 0
    exact ⟨y,R.mem hy⟩
  · simpa [min_eq_right hl.le] using circle_lower (six u t)

end TopComb.GraphDistortion
