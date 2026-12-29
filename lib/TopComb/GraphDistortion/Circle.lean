module

public import TopComb.GraphDistortion.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The circle bound by ordering antipodal images -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric Real

/-- The circle of circumference `2π` with intrinsic distance. -/
abbrev Loop := AddCircle (2 * π)

theorem arc_coordinate (x : Loop) (a : ℝ) : ∃ t ∈ Ico a (a+2*π), (t : Loop) = x := by
  have : Fact (0 < 2*π) := ⟨by positivity⟩
  exact ⟨_, (AddCircle.equivIco _ a x).property, AddCircle.coe_equivIco⟩

theorem arc_dist_of_le {x y : ℝ} (hx : y ≤ x) (hd : x-y ≤ 2*π) :
    dist (x : Loop) (y : Loop) = min (x-y) (2*π-(x-y)) := by
  have hp : 0 < 2*π := by positivity
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  rcases le_total (x-y) (2*π-(x-y)) with h | h
  · rw [min_eq_left h, (AddCircle.norm_coe_eq_abs_iff _ hp.ne').mpr,
      abs_of_nonneg (sub_nonneg.mpr hx)]
    rw [abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith
  · have he : ((x-y : ℝ) : Loop) = ((x-y-2*π : ℝ) : Loop) := by
      rw [AddCircle.coe_sub _ _ (2*π), AddCircle.coe_period, sub_zero]
    rw [min_eq_right h, he, (AddCircle.norm_coe_eq_abs_iff _ hp.ne').mpr,
      abs_of_nonpos (sub_nonpos.mpr hd)]
    · ring
    rw [abs_of_pos hp, abs_of_nonpos (sub_nonpos.mpr hd)]
    linarith

theorem arc_dist {x y : ℝ} (h : |x-y| ≤ 2*π) :
    dist (x : Loop) (y : Loop) = min |x-y| (2*π-|x-y|) := by
  rcases le_total y x with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at h ⊢
    exact arc_dist_of_le he h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he)] at h ⊢
  rw [dist_comm, arc_dist_of_le he h]

theorem antipodal_dist (x : Loop) : dist x (x+π) = π := by
  rw [add_comm,dist_add_self_right,(AddCircle.norm_coe_eq_abs_iff _ (by positivity)).mpr,
    abs_of_pos pi_pos]
  rw [abs_of_pos pi_pos,abs_of_pos (by positivity : 0 < 2*π)]
  linarith

theorem antipodal_twice (x : Loop) : x+(π : ℝ)+π = x := by
  rw [add_assoc,← AddCircle.coe_add,← two_mul,AddCircle.coe_period,add_zero]

theorem order_impossible {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (a : Loop → ℝ)
    (hclose : ∀ x y, dist x y < η → |a x - a y| < 2*r)
    (hfar : ∀ x y, dist x y < η → r < |a x - a (y+π)|) : False := by
  let P := {x : Loop | a x < a (x+π)}
  have h₀ (x : Loop) : a x ≠ a (x+π) := by
    intro he
    have := hfar x x (by simpa using hη)
    rw [he,sub_self,abs_zero] at this
    linarith
  have flip (x : Loop) : x+π ∈ P ↔ x ∉ P := by
    simp only [P,mem_ofPred_eq,antipodal_twice,not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (h₀ x).symm)
  have step (x y : Loop) (hx : x ∈ P) (hy : dist x y < η) : y ∈ P := by
    change a x < a (x+π) at hx
    change a y < a (y+π)
    have h₁ := abs_lt.mp (hclose x y hy)
    have h₂ := abs_lt.mp (hclose (x+π) (y+π) (by rwa [dist_add_right]))
    have h₃ := hfar x x (by simpa using hη)
    have h₄ := hfar y y (by simpa using hη)
    have h₅ := hfar x y hy
    by_contra! hn
    rw [abs_of_nonpos (by linarith : a x - a (x+π) ≤ 0)] at h₃
    rw [abs_of_nonneg (by linarith : 0 ≤ a y - a (y+π))] at h₄
    rcases lt_abs.mp h₅ with h | h <;> linarith
  have hc : IsClopen P := by
    constructor
    · refine isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun x hx => ⟨η,hη,fun y hy => ?_⟩)
      exact fun h => hx (step y x h hy)
    · refine Metric.isOpen_iff.mpr fun x hx => ⟨η,hη,fun y hy => step x y hx ?_⟩
      rw [dist_comm]
      exact hy
  have hn : P.Nonempty := by
    by_cases hz : 0 ∈ P
    · exact ⟨0,hz⟩
    exact ⟨_,(flip 0).mpr hz⟩
  simpa [hc.eq_univ hn] using flip 0

/-- **Theorem 5.1.** Cutting the target circle at a hole leaves the images
in a single real interval. The order of antipodal images is locally constant. -/
theorem circle_lower (S : Set Loop) :
    min (gap S) (ENNReal.ofReal (π/3)) ≤ correspondenceEGHDist Loop S := by
  by_contra! h
  obtain ⟨r,hr,hg,hu⟩ := between h
  obtain ⟨hh,hu⟩ := lt_min_iff.mp hu
  have hπ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hu
  obtain ⟨δ,hδ,hd,⟨R⟩⟩ := match_of_lt hg
  obtain ⟨f,hf,ha⟩ := R.select
  obtain ⟨z,hz⟩ := hole hh
  choose a hb he using fun x => arc_coordinate (f x-z) 0
  have heq (x y) : dist (f x) (f y) = min |a x-a y| (2*π-|a x-a y|) := by
    rw [← dist_sub_right _ _ z,← he x,← he y]
    exact arc_dist (abs_le.mpr (by
      have := hb x; have := hb y; simp only [mem_Ico] at *; constructor <;> linarith))
  have hbd (x) : r < a x ∧ a x < 2*π-r := by
    have hx := hz _ (hf x)
    have hx' := hb x
    rw [dist_comm,← dist_sub_right _ _ z,← he x,sub_self,
      ← AddCircle.coe_zero (2*π),arc_dist_of_le hx'.1 (by linarith [hx'.2]),sub_zero] at hx
    exact ⟨(lt_min_iff.mp hx).1, by linarith [(lt_min_iff.mp hx).2]⟩
  let η := min (2*r-δ) (π-r-δ)
  apply order_impossible hr (show 0 < η from lt_min (by linarith) (by linarith)) a
  · intro x y hxy
    have hs := abs_le.mp (ha x y)
    rw [heq] at hs
    have hm := (lt_min_iff.mp hxy).1
    have hb' : |a x-a y| < 2*π-2*r := abs_lt.mpr (by
      constructor <;> linarith [hbd x,hbd y])
    rcases min_choice |a x-a y| (2*π-|a x-a y|) with H | H <;> linarith
  · intro x y hxy
    have hs := abs_le.mp (ha x (y+π))
    have ht := dist_triangle x (y+π) (x+π)
    rw [antipodal_dist,dist_add_right,dist_comm y] at ht
    rw [heq] at hs
    linarith [min_le_left |a x-a (y+π)| (2*π-|a x-a (y+π)|),(lt_min_iff.mp hxy).2]

end TopComb.GraphDistortion
