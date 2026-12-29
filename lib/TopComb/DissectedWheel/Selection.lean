module

public import TopComb.DissectedWheel.Bounds

/-!
# Selection of two outer masses and one inner mass

The KKM argument of arXiv:2612.18899 is applied independently on
each side of a common, sufficiently long diagonal.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.NestedPartitions TopComb.WheelPartitions
open scoped Topology

namespace TopComb.DissectedWheel

theorem choose_three (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (hf : Continuous f)
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hs : ∀ x ∈ positive (Fin 3), ∑ i, f x i = ∑ i, a i)
    (hb : ∀ i x, x ∈ simplex (Fin 3) → x i = 0 → f x i < a i) :
    ∃ x ∈ positive (Fin 3), f x = a := by
  let M := ∑ i, a i
  have hm : 0 < M := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have h : Continuous fun x i => f x i / M :=
    continuous_pi fun i => ((continuous_apply i).comp hf).div_const _
  obtain ⟨x, hx, e⟩ := prescribe _ h.continuousOn
    (fun x hx => by rw [← Finset.sum_div, hs x hx]; exact div_self hm.ne')
    (fun i => a i / M) ⟨fun i => div_pos (ha i) hm,
      by rw [← Finset.sum_div]; exact div_self hm.ne'⟩ (by
        intro i x hx hi
        have hlt := div_lt_div_of_pos_right (hb i x hx hi) hm
        exact ((continuous_pi_iff.mp h i).continuousWithinAt).eventually (gt_mem_nhds hlt))
  exact ⟨x, hx, funext fun i => (div_left_inj₀ hm.ne').mp (congrFun e i)⟩

variable {μ : Measure Plane} [IsFiniteMeasure μ] {t d w B b u v : ℝ}

/-- Targets on one side of the horizontal cut, in the order
triangle, exterior at the right endpoint, exterior at the left. -/
def Realizes (μ : Measure Plane) (t d w b u v : ℝ) : Prop :=
  ∃ a h : ℝ, 0 < h ∧ |a * h| < w ∧ μ.real (core t d w a h) = b ∧
    μ.real (outer t d w a h 1) = u ∧ μ.real (outer t d w a h (-1)) = v

/-- Every sufficiently long base works for a given half-plane and target triple. -/
theorem realize_half (hμ : μ ≪ volume) (hd : d ≠ 0) (hb : Bounds μ t d B)
    (hB : 0 < B) (pb : 0 < b) (pu : 0 < u) (pv : 0 < v)
    (ht : μ.real (half t d) = b + u + v) :
    ∃ L : ℝ, 0 < L ∧ ∀ w ≥ L, Realizes μ t d w b u v := by
  obtain ⟨A, hA, ha⟩ := small_angles hμ hd hb hB (lt_min pu pv)
  refine ⟨10 * (1+A) * B, by positivity, fun w hw => ?_⟩
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  let H := fun x : Fin 3 → ℝ => 4 * B * x 0
  let f := fun x => ![μ.real (core t d w (slope A x) (H x)),
    μ.real (outer t d w (slope A x) (H x) 1), μ.real (outer t d w (slope A x) (H x) (-1))]
  have ca : Continuous (slope A) := by unfold slope; fun_prop
  have ch : Continuous H := by unfold H; fun_prop
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_core hμ hd hw' t ca ch
    · exact continuous_outer hμ hd hw' one_ne_zero t ca ch
    · exact continuous_outer hμ hd hw' (neg_ne_zero.mpr one_ne_zero) t ca ch
  have hp (x : Fin 3 → ℝ) (hx : x ∈ positive (Fin 3)) : 0 < H x :=
    mul_pos (by positivity) (hx.1 _)
  have mass (x : Fin 3 → ℝ) (hx : x ∈ positive (Fin 3)) :
      ∑ i, f x i = ∑ i, ![b,u,v] i := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact (sum_mass hμ hd hw' t (slope A x) (hp x hx).le).trans ht
  have zero (x : Fin 3 → ℝ) (hx : 1/2 ≤ x 0) (s : ℝ) (hs : |s| = 1) :
      μ.real (outer t d w (slope A x) (H x) s) = 0 :=
    wide hb hB hA hw (slope_bound hA x) (by unfold H; nlinarith) hs
  have face (i : Fin 3) (x : Fin 3 → ℝ) (hx : x ∈ simplex (Fin 3)) (he : x i = 0) :
      f x i < ![b,u,v] i := by
    have hs := hx.2
    rw [Fin.sum_univ_three] at hs
    fin_cases i
    · change x 0 = 0 at he
      change μ.real (core t d w (slope A x) (4 * B * x 0)) < b
      rwa [he, mul_zero, flat hμ hd hw']
    · change x 1 = 0 at he
      change μ.real (outer t d w (slope A x) (H x) 1) < u
      by_cases hz : 1/2 ≤ x 0
      · rwa [zero _ hz 1 abs_one]
      have e : 1 * slope A x = A := by
        rw [slope, min_eq_left (by linarith : 1 ≤ 2 * (x 2 - x 1)), max_eq_right (by norm_num)]
        ring
      exact (ha _ _ e abs_one w _).trans_le (min_le_left _ _)
    · change x 2 = 0 at he
      change μ.real (outer t d w (slope A x) (H x) (-1)) < v
      by_cases hz : 1/2 ≤ x 0
      · rwa [zero _ hz (-1) (by norm_num)]
      have e : -1 * slope A x = A := by
        unfold slope
        rw [max_eq_left (le_trans (min_le_right _ _) (by linarith : 2 * (x 2 - x 1) ≤ -1))]
        ring
      exact (ha _ _ e (by norm_num) w _).trans_le (min_le_right _ _)
  obtain ⟨x, hx, h⟩ := choose_three f cf ![b,u,v]
    (by intro i; fin_cases i; exact pb; exact pu; exact pv) mass face
  refine ⟨slope A x, H x, hp x hx, ?_, congrFun h 0, congrFun h 1, congrFun h 2⟩
  have he : x 0 ≤ 1 := coord_le_one (show x ∈ simplex _ from
    ⟨fun i => (hx.1 i).le, hx.2⟩) 0
  rw [abs_mul, abs_of_pos (hp x hx)]
  have hh : H x ≤ 4 * B := by unfold H; nlinarith
  apply lt_of_le_of_lt (mul_le_mul (slope_bound hA x) hh (hp x hx).le hA.le)
  nlinarith [mul_pos hA hB]

end TopComb.DissectedWheel
