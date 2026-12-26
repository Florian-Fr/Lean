module

public import TopComb.LengthStructures.Overview
public import TopComb.MetricGluing.CommonSubset
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import MetricGeometry.Chapter2.Section3IntrinsicExamples
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chapter 2, Section 3: a metric on the plane whose intrinsic metric is that of a bouquet of rays

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 2.3.11, p. 37.

The plane is replaced by any real inner product space `E`.
-/

@[expose] public section

open Set Filter TauCeti TopComb.LengthStructures TopComb.MetricGluing InnerProductGeometry
open scoped Topology ENNReal NNReal

namespace MetricGeometry

private theorem sqrt_add_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The space `E` with the metric `| |V| - |W| | + min (|V|, |W|) √∠(V, W)` of Exercise 2.3.11. -/
@[ext]
structure AngleSpace (E : Type*) where
  /-- The vector. -/
  vec : E

namespace AngleSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sqrt_angle_le_two (V W : E) : √(angle V W) ≤ 2 := by
  rw [Real.sqrt_le_left zero_le_two]
  linarith [angle_le_pi V W, Real.pi_le_four]

/-- The triangle inequality for the lengths `a`, `b`, `c` and the roots `x`, `y`, `z` of the angles.
-/
theorem triangle_aux {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz2 : z ≤ 2) (hz : z ≤ x + y) :
    |a - c| + min a c * z ≤ |a - b| + min a b * x + (|b - c| + min b c * y) := by
  rcases le_total (min a c) b with h | h
  · have h1 : min a c ≤ min a b := le_min (min_le_left _ _) h
    have h2 : min a c ≤ min b c := le_min h (min_le_right _ _)
    have h3 : 0 ≤ min a c := le_min ha hc
    have h4 := mul_le_mul_of_nonneg_left hz h3
    have h5 := mul_le_mul_of_nonneg_right h1 hx
    have h6 := mul_le_mul_of_nonneg_right h2 hy
    linarith [abs_sub_le a b c]
  · obtain ⟨h1, h2⟩ := le_min_iff.1 h
    rw [min_eq_right h1, min_eq_left h2, abs_of_nonneg (sub_nonneg.2 h1), abs_sub_comm b c,
      abs_of_nonneg (sub_nonneg.2 h2)]
    have h3 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hz2)
    have h4 := mul_le_mul_of_nonneg_left hz hb
    have h5 : |a - c| = a + c - 2 * min a c := by
      rcases le_total a c with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
        ring
    nlinarith

noncomputable instance : MetricSpace (AngleSpace E) where
  dist V W := |‖V.vec‖ - ‖W.vec‖| + min ‖V.vec‖ ‖W.vec‖ * √(angle V.vec W.vec)
  dist_self V := by
    rcases eq_or_ne V.vec 0 with h | h
    · simp [h]
    · simp [angle_self h]
  dist_comm V W := by rw [abs_sub_comm, min_comm, angle_comm]
  dist_triangle U V W := by
    exact triangle_aux (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (sqrt_angle_le_two _ _)
      ((Real.sqrt_le_sqrt (angle_le_angle_add_angle _ _ _)).trans
        (sqrt_add_le_add (angle_nonneg _ _) (angle_nonneg _ _)))
  eq_of_dist_eq_zero {V W} h := by
    have h1 := abs_nonneg (‖V.vec‖ - ‖W.vec‖)
    have h2 : 0 ≤ min ‖V.vec‖ ‖W.vec‖ * √(angle V.vec W.vec) := by positivity
    have h : |‖V.vec‖ - ‖W.vec‖| + min ‖V.vec‖ ‖W.vec‖ * √(angle V.vec W.vec) = 0 := h
    have h3 : ‖V.vec‖ = ‖W.vec‖ := sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
    have h4 : min ‖V.vec‖ ‖W.vec‖ * √(angle V.vec W.vec) = 0 := by linarith
    refine AngleSpace.ext ?_
    rw [← h3, min_self, mul_eq_zero, Real.sqrt_eq_zero (angle_nonneg _ _)] at h4
    rcases h4 with h4 | h4
    · rw [norm_eq_zero.1 h4, norm_eq_zero.1 (h3.symm.trans h4)]
    · obtain ⟨hV, r, hr, hW⟩ := angle_eq_zero_iff.1 h4
      rw [hW, norm_smul, Real.norm_of_nonneg hr.le] at h3
      have : r = 1 := by
        have h5 := norm_pos_iff.2 hV
        exact mul_right_cancel₀ h5.ne' (by rw [← h3, one_mul])
      rw [hW, this, one_smul]

theorem dist_def (V W : AngleSpace E) :
    dist V W = |‖V.vec‖ - ‖W.vec‖| + min ‖V.vec‖ ‖W.vec‖ * √(angle V.vec W.vec) := rfl

theorem abs_sub_le_dist (V W : AngleSpace E) : |‖V.vec‖ - ‖W.vec‖| ≤ dist V W := by
  rw [dist_def]
  exact le_add_of_nonneg_right (by positivity)

theorem dist_zero (V : AngleSpace E) : dist V ⟨0⟩ = ‖V.vec‖ := by simp [dist_def]

/-- An upper bound of the norm of the difference by the norms and the angle. -/
private theorem norm_sub_sq_le (V W : E) :
    ‖V - W‖ ^ 2 ≤ (‖V‖ - ‖W‖) ^ 2 + ‖V‖ * ‖W‖ * angle V W ^ 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := angle V W)
  have h1 := norm_sub_sq_real V W
  rw [← cos_angle_mul_norm_mul_norm] at h1
  have h2 : 0 ≤ ‖V‖ * ‖W‖ := by positivity
  nlinarith

theorem norm_sub_le_two_mul_dist (V W : AngleSpace E) : ‖V.vec - W.vec‖ ≤ 2 * dist V W := by
  refine le_of_sq_le_sq ((norm_sub_sq_le _ _).trans ?_) (by positivity)
  rw [dist_def]
  have hρ : √(angle V.vec W.vec) ^ 2 = angle V.vec W.vec := Real.sq_sqrt (angle_nonneg _ _)
  rw [show angle V.vec W.vec ^ 2 = (√(angle V.vec W.vec) ^ 2) ^ 2 by rw [hρ]]
  have h0 := Real.sqrt_nonneg (angle V.vec W.vec)
  have h2 := sqrt_angle_le_two V.vec W.vec
  generalize √(angle V.vec W.vec) = ρ at *
  -- the numbers `m = min` and `δ = |difference|`
  have key {m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) :
      δ ^ 2 + m * (m + δ) * (ρ ^ 2) ^ 2 ≤ (2 * (δ + m * ρ)) ^ 2 := by
    have h3 : ρ ^ 2 ≤ 4 := by nlinarith
    have h4 : (ρ ^ 2) ^ 2 ≤ 4 * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    have h5 : (ρ ^ 2) ^ 2 ≤ 8 * ρ := by nlinarith [mul_nonneg h0 (sub_nonneg.2 h3)]
    have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hm hm)
    have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hm hδ)
    nlinarith [sq_nonneg δ]
  rcases le_total ‖V.vec‖ ‖W.vec‖ with h | h
  · have := key (norm_nonneg V.vec) (sub_nonneg.2 h)
    rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
    rw [add_sub_cancel] at this
    nlinarith
  · have := key (norm_nonneg W.vec) (sub_nonneg.2 h)
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    rw [add_sub_cancel] at this
    nlinarith

/-- The ray in the direction of the unit vector `u`. -/
def ray (u : E) (t : ℝ) : AngleSpace E := ⟨max t 0 • u⟩

theorem lipschitzWith_ray {u : E} (hu : ‖u‖ = 1) : LipschitzWith 1 (ray u) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, dist_def]
  have hn (t : ℝ) : ‖(ray u t).vec‖ = max t 0 := by
    rw [ray, norm_smul, hu, mul_one, Real.norm_of_nonneg (le_max_right _ _)]
  have h : min (max s 0) (max t 0) * √(angle (ray u s).vec (ray u t).vec) = 0 := by
    rcases le_or_gt s 0 with hs | hs
    · rw [max_eq_right hs, min_eq_left (le_max_right _ _), zero_mul]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht, min_eq_right (le_max_right _ _), zero_mul]
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    simp only [ray]
    rw [max_eq_left hs.le, max_eq_left ht.le, angle_smul_left_of_pos _ _ hs,
      angle_smul_right_of_pos _ _ ht, angle_self hu0, Real.sqrt_zero, mul_zero]
  rw [hn, hn, h, add_zero, Real.dist_eq]
  exact abs_max_sub_max_le_abs _ _ _

theorem ray_norm {V : E} (hV : V ≠ 0) : ray (‖V‖⁻¹ • V) ‖V‖ = ⟨V⟩ := by
  rw [ray, max_eq_left (norm_nonneg _), smul_inv_smul₀ (norm_ne_zero_iff.2 hV)]

private theorem intrinsicEDist_ray_le {u : E} (hu : ‖u‖ = 1) (s t : ℝ) :
    intrinsicEDist (ray u s) (ray u t) ≤ ENNReal.ofReal |s - t| := by
  have h : IsLengthSpace ℝ := inferInstance
  refine (intrinsicEDist_le_of_lipschitzWith_one (lipschitzWith_ray hu) s t).trans_eq ?_
  rw [← isLengthSpace_iff_edist_eq_intrinsicEDist.1 h, edist_dist, Real.dist_eq]

private theorem intrinsicEDist_zero_le (V : AngleSpace E) :
    intrinsicEDist ⟨0⟩ V ≤ ENNReal.ofReal ‖V.vec‖ := by
  rcases eq_or_ne V.vec 0 with h | h
  · have : V = ⟨0⟩ := AngleSpace.ext h
    rw [this, intrinsicEDist_self]
    exact zero_le
  · have h1 := intrinsicEDist_ray_le (norm_smul_inv_norm (𝕜 := ℝ) h) 0 ‖V.vec‖
    rw [zero_sub, abs_neg, abs_norm] at h1
    have h2 : ray (((‖V.vec‖⁻¹ : ℝ) : ℝ) • V.vec) 0 = ⟨0⟩ := by simp [ray]
    simp only [RCLike.ofReal_real_eq_id, id] at h1
    rwa [h2, ray_norm h] at h1

/-- A curve of finite length that does not pass through `0` has a constant direction. -/
private theorem angle_eq_zero_of_isCurveJoining {V W : AngleSpace E} {γ : ℝ → AngleSpace E}
    (hγ : IsCurveJoining γ V W) (hlen : eVariationOn γ (Icc 0 1) ≠ ∞)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).vec ≠ 0) : angle V.vec W.vec = 0 := by
  have hnorm : Continuous fun V : AngleSpace E => ‖V.vec‖ :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun V W => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_sub_le_dist V W).continuous
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hnorm.comp_continuousOn hγ.continuousOn)
  set m := ‖(γ t₀).vec‖
  have hm : 0 < m := norm_pos_iff.2 (h0 t₀ ht₀)
  have hmin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : m ≤ ‖(γ t).vec‖ := hmin ht
  let u (t : ℝ) : E := ‖(γ t).vec‖⁻¹ • (γ t).vec
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖u t‖ = 1 := by
    simp only [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 t ht))]
  have hang (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      angle (u s) (u t) = angle (γ s).vec (γ t).vec := by
    simp only [u]
    rw [angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (h0 s hs))),
      angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (h0 t ht)))]
  have h := eq_of_edist_le_mul_sq (h := u) (C := Real.toNNReal (m⁻¹ ^ 2)) zero_le_one
    hγ.continuousOn hlen fun s hs t ht => ?_
  · have h01 := hang 0 1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [hγ.source, hγ.target, h, angle_self] at h01
    · exact h01.symm
    · intro h'
      have := hu 1 (right_mem_Icc.2 zero_le_one)
      rw [h', norm_zero] at this
      exact zero_ne_one this
  · change edist (u s) (u t) ≤ ENNReal.ofReal (m⁻¹ ^ 2) * _
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_pow dist_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖u s - u t‖ ≤ angle (γ s).vec (γ t).vec := by
      refine le_of_sq_le_sq ((norm_sub_sq_le _ _).trans ?_) (angle_nonneg _ _)
      rw [hu s hs, hu t ht, hang s t hs ht]
      simp
    rw [dist_eq_norm, ← mul_pow]
    refine h1.trans ?_
    rw [← Real.sq_sqrt (angle_nonneg (γ s).vec (γ t).vec)]
    gcongr
    rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm, dist_def]
    refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg _))
    gcongr
    exact le_min (hmin s hs) (hmin t ht)

end AngleSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exercise 2.3.11** (i) (p. 37): the topology determined by `d` is the standard one. -/
theorem exercise_2_3_11_1 : IsHomeomorph (AngleSpace.vec : AngleSpace E → E) := by
  have hc : Continuous (AngleSpace.vec : AngleSpace E → E) :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun V W => by
      rw [dist_eq_norm]
      exact AngleSpace.norm_sub_le_two_mul_dist V W).continuous
  have hc' : Continuous (AngleSpace.mk : E → AngleSpace E) := by
    refine continuous_iff_continuousAt.2 fun W => tendsto_iff_dist_tendsto_zero.2 ?_
    rcases eq_or_ne W 0 with rfl | hW
    · simp only [AngleSpace.dist_zero]
      simpa using continuous_norm.tendsto (0 : E)
    · have h1 : ContinuousAt (fun V : E => angle V W) W :=
        (continuousAt_angle (x := (W, W)) hW hW).comp
          (f := fun V => (V, W)) (by fun_prop)
      have h2 : ContinuousAt (fun V : E => |‖V‖ - ‖W‖| + min ‖V‖ ‖W‖ * √(angle V W)) W := by
        fun_prop
      have h3 := h2.tendsto
      simp only [sub_self, abs_zero, min_self, angle_self hW, Real.sqrt_zero, mul_zero,
        add_zero] at h3
      exact h3
  exact (Homeomorph.mk ⟨AngleSpace.vec, AngleSpace.mk, fun _ => rfl, fun _ => rfl⟩ hc
    hc').isHomeomorph

/-- **Exercise 2.3.11** (ii) (p. 37): the induced intrinsic metric is `| |V| - |W| |` if the angle
of `V` and `W` is zero, and `|V| + |W|` otherwise. If one of the vectors is `0`, then the two
expressions agree. -/
theorem exercise_2_3_11_2 (V W : AngleSpace E) : intrinsicEDist V W =
    if angle V.vec W.vec = 0 then ENNReal.ofReal |‖V.vec‖ - ‖W.vec‖|
      else ENNReal.ofReal (‖V.vec‖ + ‖W.vec‖) := by
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · obtain ⟨hV, r, hr, hW⟩ := angle_eq_zero_iff.1 h
      have hu : ‖‖V.vec‖⁻¹ • V.vec‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hV)]
      have h1 := AngleSpace.intrinsicEDist_ray_le hu ‖V.vec‖ ‖W.vec‖
      have hW' : AngleSpace.ray (‖V.vec‖⁻¹ • V.vec) ‖W.vec‖ = W := by
        refine AngleSpace.ext ?_
        rw [AngleSpace.ray, max_eq_left (norm_nonneg _), hW, norm_smul, Real.norm_of_nonneg hr.le,
          mul_smul, smul_inv_smul₀ (norm_ne_zero_iff.2 hV)]
      rwa [AngleSpace.ray_norm hV, hW'] at h1
    · refine le_trans ?_ (edist_le_intrinsicEDist V W)
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (AngleSpace.abs_sub_le_dist V W)
  · refine le_antisymm ?_ ?_
    · refine (intrinsicEDist_triangle V ⟨0⟩ W).trans ?_
      rw [intrinsicEDist_comm V, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact add_le_add (AngleSpace.intrinsicEDist_zero_le V) (AngleSpace.intrinsicEDist_zero_le W)
    · rw [intrinsicEDist_eq_iInf_isCurveJoining]
      refine le_iInf₂ fun γ hγ => ?_
      by_cases hlen : eVariationOn γ (Icc 0 1) = ∞
      · exact hlen ▸ le_top
      obtain ⟨t, ht, h0⟩ : ∃ t ∈ Icc (0 : ℝ) 1, (γ t).vec = 0 := by
        by_contra! h0
        exact h (AngleSpace.angle_eq_zero_of_isCurveJoining hγ hlen h0)
      have h0 : γ t = ⟨0⟩ := AngleSpace.ext h0
      refine le_trans ?_ (edist_add_edist_le_eVariationOn ht)
      rw [h0, hγ.source, hγ.target, edist_comm _ W, edist_dist, edist_dist, AngleSpace.dist_zero,
        AngleSpace.dist_zero, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]

/-- The bouquet of rays: one copy of `[0, ∞)` for each `i : ι`, attached to each other at `0`. -/
abbrev RayBouquet (ι : Type*) : Type _ :=
  MetricQuotient (wedgeRel (X := fun _ : ι => Ici (0 : ℝ)) fun _ => ⟨0, self_mem_Ici⟩)

/-- **Exercise 2.3.11** (iii) (p. 37): the space with the induced intrinsic metric is isometric to
the bouquet of rays with one ray for each unit vector. For the plane there is a continuum of rays.
-/
noncomputable def exercise_2_3_11_3 [Nontrivial E] :
    RayBouquet (Metric.sphere (0 : E) 1) ≃ᵢ (ofMetric (AngleSpace E)).Space := by
  let _ : EMetricSpace (ofMetric (AngleSpace E)).Space :=
    LengthStructure.emetricSpace isCompatible_ofMetric
  let F : DisjointUnion (fun _ : Metric.sphere (0 : E) 1 => Ici (0 : ℝ)) →
      (ofMetric (AngleSpace E)).Space :=
    fun p => (ofMetric (AngleSpace E)).toSpace ⟨(p.2 : ℝ) • (p.1 : E)⟩
  have hF (p q : DisjointUnion (fun _ : Metric.sphere (0 : E) 1 => Ici (0 : ℝ))) :
      edist (F p) (F q) =
        gluingEDist (wedgeRel (X := fun _ : Metric.sphere (0 : E) 1 => Ici (0 : ℝ))
          fun _ => ⟨0, self_mem_Ici⟩) p q := by
    obtain ⟨u, s, hs⟩ := p
    obtain ⟨w, t, ht⟩ := q
    have hs : 0 ≤ s := hs
    have ht : 0 ≤ t := ht
    have hu : ‖(u : E)‖ = 1 := by simp
    have hw : ‖(w : E)‖ = 1 := by simp
    change (ofMetric (AngleSpace E)).pathEDist ⟨s • (u : E)⟩ ⟨t • (w : E)⟩ = gluingEDist _
      (DisjointUnion.mk (X := fun _ : Metric.sphere (0 : E) 1 => Ici (0 : ℝ)) u ⟨s, hs⟩)
      (DisjointUnion.mk (X := fun _ : Metric.sphere (0 : E) 1 => Ici (0 : ℝ)) w ⟨t, ht⟩)
    rw [pathEDist_ofMetric, exercise_2_3_11_2]
    simp only [norm_smul, hu, hw, mul_one, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    by_cases huw : u = w
    · subst huw
      rw [gluingEDist_wedgeRel_same, Subtype.edist_eq, edist_dist, Real.dist_eq]
      split_ifs with h
      · rfl
      · congr 1
        rcases hs.eq_or_lt with rfl | hs
        · rw [zero_sub, abs_neg, abs_of_nonneg ht, zero_add]
        rcases ht.eq_or_lt with rfl | ht
        · rw [sub_zero, add_zero, abs_of_pos hs]
        refine absurd ?_ h
        rw [angle_smul_left_of_pos _ _ hs, angle_smul_right_of_pos _ _ ht, angle_self]
        intro h0
        rw [h0, norm_zero] at hu
        exact zero_ne_one hu
    · rw [gluingEDist_wedgeRel_of_ne _ huw, ite_eq_right]
      · rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
          sub_zero, zero_sub, abs_neg, abs_of_nonneg hs, abs_of_nonneg ht, ENNReal.ofReal_add hs ht]
      · intro h
        obtain ⟨hV, r, hr, h⟩ := angle_eq_zero_iff.1 h
        have hs0 : s ≠ 0 := by
          rintro rfl
          simp at hV
        have h1 := congrArg norm h
        rw [norm_smul, norm_smul, norm_smul, hu, hw, mul_one, mul_one, Real.norm_of_nonneg hs,
          Real.norm_of_nonneg ht, Real.norm_of_nonneg hr.le] at h1
        rw [smul_smul, h1] at h
        exact huw (Subtype.ext (smul_right_injective E (mul_ne_zero hr.ne' hs0) h).symm)
  refine MetricQuotient.isometryEquivOfMap F (fun p q => ?_) (fun p q hpq => ?_) (fun V => ?_)
    fun p q => (hF p q).ge
  · rw [hF, ENNReal.coe_one, one_mul]
    exact gluingEDist_le_edist _ _ _
  · rw [← edist_eq_zero, hF]
    exact gluingEDist_eq_zero_of_rel hpq
  · obtain ⟨⟨V⟩, rfl⟩ := (ofMetric (AngleSpace E)).toSpace.surjective V
    rcases eq_or_ne V 0 with rfl | hV
    · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
      exact ⟨.mk ⟨u, by simpa using hu⟩ ⟨0, self_mem_Ici⟩,
        congrArg (ofMetric (AngleSpace E)).toSpace (AngleSpace.ext (zero_smul ℝ u))⟩
    · refine ⟨.mk ⟨‖V‖⁻¹ • V, ?_⟩ ⟨‖V‖, norm_nonneg V⟩,
        congrArg (ofMetric (AngleSpace E)).toSpace (AngleSpace.ext ?_)⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hV)]
      · exact smul_inv_smul₀ (norm_ne_zero_iff.2 hV) V

end MetricGeometry
