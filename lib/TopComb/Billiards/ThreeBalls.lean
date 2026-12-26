module

public import TopComb.Billiards.Concatenation
public import TopComb.Billiards.ElasticCollision

/-!
# Three balls that collide four times

`exists_isTrajectoryOn_three_balls`: three balls of equal masses and equal radii in a Euclidean
space of dimension at least two can have four collisions. The example is explicit. The centers move
in a plane, and the center of mass is at rest. For the radius `1 / 2` and the collision times `0`,
`1`, `2`, `27` all coordinates are rational. The balls `0 1`, `0 2`, `0 1`, `1 2` collide in this
order.

The question is from D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 9.4.6.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace TopComb.Billiards

namespace ThreeBalls

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Three points in the plane of `e` and `f` with center of mass `0`. The differences of the points
`1` and `0` and of the points `2` and `0` have the coordinates `(z 0, z 1)` and `(z 2, z 3)`. -/
noncomputable def conf (e f : V) (z : Fin 4 → ℝ) : Fin 3 → V :=
  ![(-(z 0 + z 2) / 3) • e + (-(z 1 + z 3) / 3) • f,
    ((2 * z 0 - z 2) / 3) • e + ((2 * z 1 - z 3) / 3) • f,
    ((2 * z 2 - z 0) / 3) • e + ((2 * z 3 - z 1) / 3) • f]

/-- The positions at the time `0` for the five straight parts of the motion, extended to all
times. -/
noncomputable def pos : ℕ → Fin 4 → ℝ
  | 0 => ![-4 / 5, 3 / 5, 11 / 10, -27 / 260]
  | 1 => ![-4 / 5, 3 / 5, 11 / 10, -27 / 260]
  | 2 => ![-9 / 10, 3 / 5, 9 / 10, -27 / 260]
  | 3 => ![-219 / 250, 71 / 125, 114 / 125, -779 / 6500]
  | _ => ![-816 / 1625, 113 / 1625, 1749 / 3250, 2461 / 6500]

/-- The velocities for the five straight parts of the motion. -/
noncomputable def vel : ℕ → Fin 4 → ℝ
  | 0 => ![41 / 500, 19 / 250, -21 / 250, 597 / 6500]
  | 1 => ![1 / 20, 1 / 10, -1 / 10, 27 / 260]
  | 2 => ![3 / 20, 1 / 10, 1 / 10, 27 / 260]
  | 3 => ![69 / 500, 29 / 250, 47 / 500, 727 / 6500]
  | _ => ![807 / 6500, 437 / 3250, 701 / 6500, 607 / 6500]

/-- The collision times. -/
noncomputable def time : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 27

/-- The motion. -/
noncomputable def motion (s : ℝ) : Fin 4 → ℝ :=
  if s ≤ 0 then pos 0 + s • vel 0 else if s ≤ 1 then pos 1 + s • vel 1 else
    if s ≤ 2 then pos 2 + s • vel 2 else if s ≤ 27 then pos 3 + s • vel 3 else pos 4 + s • vel 4

theorem conf_add_smul (e f : V) (z w : Fin 4 → ℝ) (s : ℝ) :
    conf e f (z + s • w) = conf e f z + s • conf e f w := by
  ext i
  fin_cases i <;> simp [conf] <;> module

section Plane

variable {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0)

include he hf hef

theorem inner_plane (a b c d : ℝ) : ⟪a • e + b • f, c • e + d • f⟫ = a * c + b * d := by
  have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm, hef]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, hef, hfe,
    real_inner_self_eq_norm_sq, he, hf]
  ring

theorem norm_sq_plane (a b : ℝ) : ‖a • e + b • f‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane he hf hef]
  ring

theorem sum_norm_sq_conf (z : Fin 4 → ℝ) : ∑ i, ‖conf e f z i‖ ^ 2 =
    2 / 3 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 - z 0 * z 2 - z 1 * z 3) := by
  simp only [Fin.sum_univ_three, conf, Matrix.cons_val, norm_sq_plane he hf hef]
  ring

omit he hf hef in
theorem conf_zero_sub_one (z : Fin 4 → ℝ) :
    conf e f z 0 - conf e f z 1 = (-z 0) • e + (-z 1) • f := by
  simp only [conf, Matrix.cons_val]
  module

omit he hf hef in
theorem conf_zero_sub_two (z : Fin 4 → ℝ) :
    conf e f z 0 - conf e f z 2 = (-z 2) • e + (-z 3) • f := by
  simp only [conf, Matrix.cons_val]
  module

omit he hf hef in
theorem conf_one_sub_two (z : Fin 4 → ℝ) :
    conf e f z 1 - conf e f z 2 = (z 0 - z 2) • e + (z 1 - z 3) • f := by
  simp only [conf, Matrix.cons_val]
  module

theorem isElasticCollision_zero_one {μ : ℝ} (hμ : 0 < μ) {z w w' : Fin 4 → ℝ} {c : ℝ}
    (hz : z 0 ^ 2 + z 1 ^ 2 = 1) (hc : w 0 * z 0 + w 1 * z 1 = c) (hc0 : c < 0)
    (h0 : w' 0 = w 0 - 2 * c * z 0) (h1 : w' 1 = w 1 - 2 * c * z 1) (h2 : w' 2 = w 2 - c * z 0)
    (h3 : w' 3 = w 3 - c * z 1) :
    IsElasticCollision (fun _ ↦ μ) (fun _ ↦ 1 / 2) 0 1 (conf e f z) (conf e f w) (conf e f w') := by
  have e1 : ⟪conf e f w 0 - conf e f w 1, conf e f z 0 - conf e f z 1⟫ = c := by
    rw [conf_zero_sub_one, conf_zero_sub_one, inner_plane he hf hef, ← hc]
    ring
  have e2 : 2 * μ / (μ + μ) * (c / (1 / 2 + 1 / 2) ^ 2) = c := by field_simp; norm_num
  refine ⟨?_, e1 ▸ hc0, ?_, ?_, fun k hk0 hk1 ↦ ?_⟩
  · rw [dist_eq_norm, conf_zero_sub_one, ← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero,
      norm_sq_plane he hf hef]
    linarith
  · rw [e1, e2, conf_zero_sub_one]
    simp only [conf, Matrix.cons_val, h0, h1, h2, h3]
    module
  · rw [e1, e2, conf_zero_sub_one]
    simp only [conf, Matrix.cons_val, h0, h1, h2, h3]
    module
  · obtain rfl : k = 2 := by omega
    simp only [conf, Matrix.cons_val, h0, h1, h2, h3]
    module

theorem isElasticCollision_zero_two {μ : ℝ} (hμ : 0 < μ) {z w w' : Fin 4 → ℝ} {c : ℝ}
    (hz : z 2 ^ 2 + z 3 ^ 2 = 1) (hc : w 2 * z 2 + w 3 * z 3 = c) (hc0 : c < 0)
    (h0 : w' 0 = w 0 - c * z 2) (h1 : w' 1 = w 1 - c * z 3) (h2 : w' 2 = w 2 - 2 * c * z 2)
    (h3 : w' 3 = w 3 - 2 * c * z 3) :
    IsElasticCollision (fun _ ↦ μ) (fun _ ↦ 1 / 2) 0 2 (conf e f z) (conf e f w) (conf e f w') := by
  have e1 : ⟪conf e f w 0 - conf e f w 2, conf e f z 0 - conf e f z 2⟫ = c := by
    rw [conf_zero_sub_two, conf_zero_sub_two, inner_plane he hf hef, ← hc]
    ring
  have e2 : 2 * μ / (μ + μ) * (c / (1 / 2 + 1 / 2) ^ 2) = c := by field_simp; norm_num
  refine ⟨?_, e1 ▸ hc0, ?_, ?_, fun k hk0 hk1 ↦ ?_⟩
  · rw [dist_eq_norm, conf_zero_sub_two, ← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero,
      norm_sq_plane he hf hef]
    linarith
  · rw [e1, e2, conf_zero_sub_two]
    simp only [conf, Matrix.cons_val, h0, h1, h2, h3]
    module
  · rw [e1, e2, conf_zero_sub_two]
    simp only [conf, Matrix.cons_val, h0, h1, h2, h3]
    module
  · obtain rfl : k = 1 := by omega
    simp only [conf, Matrix.cons_val, h0, h1, h2, h3]
    module

theorem isElasticCollision_one_two {μ : ℝ} (hμ : 0 < μ) {z w w' : Fin 4 → ℝ} {c : ℝ}
    (hz : (z 0 - z 2) ^ 2 + (z 1 - z 3) ^ 2 = 1)
    (hc : (w 0 - w 2) * (z 0 - z 2) + (w 1 - w 3) * (z 1 - z 3) = c) (hc0 : c < 0)
    (h0 : w' 0 = w 0 - c * (z 0 - z 2)) (h1 : w' 1 = w 1 - c * (z 1 - z 3))
    (h2 : w' 2 = w 2 + c * (z 0 - z 2)) (h3 : w' 3 = w 3 + c * (z 1 - z 3)) :
    IsElasticCollision (fun _ ↦ μ) (fun _ ↦ 1 / 2) 1 2 (conf e f z) (conf e f w) (conf e f w') := by
  have e1 : ⟪conf e f w 1 - conf e f w 2, conf e f z 1 - conf e f z 2⟫ = c := by
    rw [conf_one_sub_two, conf_one_sub_two, inner_plane he hf hef, ← hc]
  have e2 : 2 * μ / (μ + μ) * (c / (1 / 2 + 1 / 2) ^ 2) = c := by field_simp; norm_num
  refine ⟨?_, e1 ▸ hc0, ?_, ?_, fun k hk0 hk1 ↦ ?_⟩
  · rw [dist_eq_norm, conf_one_sub_two, ← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero,
      norm_sq_plane he hf hef]
    linarith
  · rw [e1, e2, conf_one_sub_two]
    simp only [conf, Matrix.cons_val, h0, h1, h2, h3]
    module
  · rw [e1, e2, conf_one_sub_two]
    simp only [conf, Matrix.cons_val, h0, h1, h2, h3]
    module
  · obtain rfl : k = 0 := by omega
    simp only [conf, Matrix.cons_val, h0, h1, h2, h3]
    module

end Plane

theorem time_lt_time {i j : ℕ} (hij : i < j) (hj : j < 4) : time i < time j := by
  interval_cases j <;> interval_cases i <;> norm_num [time]

/-- The motion is straight between the collision times. -/
theorem motion_eq {k : ℕ} (hk : k ≤ 4) {s : ℝ} (h1 : ∀ j < k, time j ≤ s)
    (h2 : ∀ j, k ≤ j → j < 4 → s ≤ time j) : motion s = pos k + s • vel k := by
  have b0 : pos 0 + (0 : ℝ) • vel 0 = pos 1 + (0 : ℝ) • vel 1 := by
    ext i; fin_cases i <;> norm_num [pos, vel]
  have b1 : pos 1 + (1 : ℝ) • vel 1 = pos 2 + (1 : ℝ) • vel 2 := by
    ext i; fin_cases i <;> norm_num [pos, vel]
  have b2 : pos 2 + (2 : ℝ) • vel 2 = pos 3 + (2 : ℝ) • vel 3 := by
    ext i; fin_cases i <;> norm_num [pos, vel]
  have b3 : pos 3 + (27 : ℝ) • vel 3 = pos 4 + (27 : ℝ) • vel 4 := by
    ext i; fin_cases i <;> norm_num [pos, vel]
  unfold motion
  interval_cases k
  · have h := h2 0 le_rfl (by norm_num)
    simp only [time] at h
    simp [h]
  · have h := h1 0 (by norm_num)
    have h' := h2 1 le_rfl (by norm_num)
    simp only [time] at h h'
    split_ifs with c0
    · obtain rfl := le_antisymm c0 h
      exact b0
    · rfl
  · have h := h1 1 (by norm_num)
    have h' := h2 2 le_rfl (by norm_num)
    simp only [time] at h h'
    split_ifs with c0 c1
    · linarith
    · obtain rfl := le_antisymm c1 h
      exact b1
    · rfl
  · have h := h1 2 (by norm_num)
    have h' := h2 3 le_rfl (by norm_num)
    simp only [time] at h h'
    split_ifs with c0 c1 c2
    · linarith
    · linarith
    · obtain rfl := le_antisymm c2 h
      exact b2
    · rfl
  · have h := h1 3 (by norm_num)
    simp only [time] at h
    split_ifs with c0 c1 c2 c3
    · linarith
    · linarith
    · linarith
    · obtain rfl := le_antisymm c3 h
      exact b3
    · rfl

/-- The balls do not overlap. -/
theorem one_le_motion (s : ℝ) : 1 ≤ motion s 0 ^ 2 + motion s 1 ^ 2 ∧
    1 ≤ motion s 2 ^ 2 + motion s 3 ^ 2 ∧
    1 ≤ (motion s 0 - motion s 2) ^ 2 + (motion s 1 - motion s 3) ^ 2 := by
  unfold motion
  split_ifs with c0 c1 c2 c3 <;>
    simp only [pos, vel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  · refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg s]
  · push Not at c0
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg s]
  · push Not at c0 c1
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.2 c1.le) (sub_nonneg.2 c1.le)]
  · push Not at c0 c1 c2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.2 c2.le) (sub_nonneg.2 c2.le),
      mul_nonneg (sub_nonneg.2 c2.le) (sub_nonneg.2 c3), sq_nonneg (s - 27)]
  · push Not at c0 c1 c2 c3
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.2 c3.le) (sub_nonneg.2 c3.le)]

/-- The four collisions. -/
theorem exists_isElasticCollision {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) {μ : ℝ}
    (hμ : 0 < μ) {k : ℕ} (hk : k < 4) : ∃ i j : Fin 3, i < j ∧
      IsElasticCollision (fun _ ↦ μ) (fun _ ↦ 1 / 2) i j (conf e f (pos k + time k • vel k))
        (conf e f (vel k)) (conf e f (vel (k + 1))) := by
  interval_cases k
  · refine ⟨0, 1, by decide, isElasticCollision_zero_one he hf hef hμ (c := -1 / 50) ?_ ?_ ?_ ?_ ?_
      ?_ ?_⟩ <;> norm_num [pos, vel, time]
  · refine ⟨0, 2, by decide, isElasticCollision_zero_two he hf hef hμ (c := -1 / 10) ?_ ?_ ?_ ?_ ?_
      ?_ ?_⟩ <;> norm_num [pos, vel, time]
  · refine ⟨0, 1, by decide, isElasticCollision_zero_one he hf hef hμ (c := -1 / 100) ?_ ?_ ?_ ?_ ?_
      ?_ ?_⟩ <;> norm_num [pos, vel, time]
  · refine ⟨1, 2, by decide, isElasticCollision_one_two he hf hef hμ
      (c := (69 / 500 - 47 / 500) * (57 / 20 - 69 / 20) + (29 / 250 - 727 / 6500) *
        (37 / 10 - 29 / 10)) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num [pos, vel, time]

end ThreeBalls

open ThreeBalls

/-- **Three balls can collide four times.** Let `V` be a Euclidean space with two orthogonal unit
vectors. For all `μ` and `ρ` there is a motion of three balls with masses `μ` and radii `ρ` in `V`,
in infinite time, that has exactly four collisions. -/
theorem exists_isTrajectoryOn_three_balls {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) {μ ρ : ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ) : ∃ a : ℝ → Fin 3 → V,
      IsTrajectoryOn (ballWall V (fun _ ↦ μ) fun _ ↦ ρ) (fun t ↦ configPoint (fun _ ↦ μ) (a t))
        univ ∧
      (collisionTimes (fun t ↦ configPoint (fun _ ↦ μ) (a t)) univ).encard = 4 := by
  have hm : ∀ _ : Fin 3, 0 < μ := fun _ ↦ hμ
  have hr : ∀ _ : Fin 3, 0 < ρ := fun _ ↦ hρ
  -- the units of length and time
  set l := (√(μ * (943 / 50700)))⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hl2 : l ^ 2 = (μ * (943 / 50700))⁻¹ := by rw [hl, inv_pow, Real.sq_sqrt (by positivity)]
  have hc : 0 < 2 * ρ := by positivity
  set q := l / (2 * ρ) with hq
  have hq0 : 0 < q := by positivity
  have hqt (k : ℕ) : q * (time k / q) = time k := by field_simp
  have hmt (k : ℕ) (hk : k < 4) : motion (time k) = pos k + time k • vel k := by
    refine motion_eq hk.le (fun j hj ↦ (time_lt_time hj hk).le) fun j h1 h2 ↦ ?_
    rcases h1.eq_or_lt with rfl | h1
    · exact le_rfl
    · exact (time_lt_time h1 h2).le
  have hlt (i j : ℕ) (hij : i < j) (hj : j < 4) : time i / q < time j / q :=
    div_lt_div_of_pos_right (time_lt_time hij hj) hq0
  set a : ℝ → Fin 3 → V := fun t ↦ (2 * ρ) • conf e f (motion (q * t)) with ha
  have key : IsTrajectoryOn (ballWall V (fun _ ↦ μ) fun _ ↦ ρ)
      (fun t ↦ configPoint (fun _ ↦ μ) (a t)) univ ∧
      collisionTimes (fun t ↦ configPoint (fun _ ↦ μ) (a t)) univ =
        (fun k ↦ time k / q) '' Iio 4 := by
    refine isTrajectoryOn_univ_of_breaks
      (p := fun k ↦ configPoint (fun _ ↦ μ) ((2 * ρ) • conf e f (pos k)))
      (u := fun k ↦ configPoint (fun _ ↦ μ) (l • conf e f (vel k))) hlt ?_ ?_ ?_ ?_
    · rw [norm_configPoint_eq_one_iff hm]
      simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
      rw [sum_norm_sq_conf he hf hef, hl2]
      simp only [vel, Matrix.cons_val]
      field_simp
      norm_num
    · intro k hk s h3 h4
      rw [ha]
      dsimp only
      rw [motion_eq hk (fun j hj ↦ (div_le_iff₀' hq0).1 (h3 j hj))
        fun j h5 h6 ↦ (le_div_iff₀' hq0).1 (h4 j h5 h6), configPoint_add_smul, conf_add_smul,
        smul_add, smul_smul, smul_smul]
      have h5 : 2 * ρ * (q * s) = s * l := by
        rw [hq]
        field_simp
      rw [h5]
    · intro k hk
      obtain ⟨i, j, hij, h⟩ := exists_isElasticCollision he hf hef hμ hk
      refine ⟨⟨(i, j), hij⟩, (reflectsAt_ballWall_iff hm hr _).2 ?_⟩
      have h3 := h.smul hc hl0
      have h4 : 2 * ρ * (1 / 2) = ρ := by ring
      rw [h4] at h3
      have h5 : a (time k / q) = (2 * ρ) • conf e f (pos k + time k • vel k) := by
        rw [ha]
        dsimp only
        rw [hqt, hmt k hk]
      rw [h5]
      exact h3
    · intro t
      refine (mem_table_ballWall_iff hm hr).2 fun i j hij ↦ ?_
      have h3 : 1 ≤ dist (conf e f (motion (q * t)) i) (conf e f (motion (q * t)) j) := by
        obtain ⟨g1, g2, g3⟩ := one_le_motion (q * t)
        rw [dist_eq_norm, ← one_le_sq_iff₀ (norm_nonneg _)]
        have : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rwa [conf_zero_sub_one, norm_sq_plane he hf hef, neg_sq, neg_sq]
        · rwa [conf_zero_sub_two, norm_sq_plane he hf hef, neg_sq, neg_sq]
        · rwa [conf_one_sub_two, norm_sq_plane he hf hef]
      rw [ha]
      dsimp only
      rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg hc.le]
      nlinarith
  obtain ⟨h1, h2⟩ := key
  refine ⟨_, h1, ?_⟩
  rw [h2, InjOn.encard_image]
  · rw [← Finset.coe_Iio, encard_coe_eq_coe_finsetCard, Nat.card_Iio]
    rfl
  · intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hlt i j h hj).ne
    · exact h
    · exact absurd hij (hlt j i h hi).ne'

end TopComb.Billiards
