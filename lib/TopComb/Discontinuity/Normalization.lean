module

public import TopComb.Discontinuity.AngularSphere

@[expose] public section

/-!
# Discontinuity bounds under radial normalization

The chord between normalized nonzero vectors is bounded by their original distance divided
by the smaller norm. Converting angular distance to chord length gives the normalization
estimate for the modulus of discontinuity in Lemmas 4.10 and 4.11 of arXiv:2511.07636.
-/

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal

namespace TopComb.Discontinuity

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lemma 4.10 of arXiv:2511.07636: the smaller norm controls the change in chord length
under radial normalization. -/
theorem norm_sub_normalize_mul_min_le {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    min ‖x‖ ‖y‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  change min ‖x‖ ‖y‖ * ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ≤ ‖x - y‖
  have hi : inner ℝ x y = ‖x‖ * ‖y‖ *
      inner ℝ (NormedSpace.normalize x) (NormedSpace.normalize y) := by
    conv_lhs =>
      rw [← NormedSpace.norm_smul_normalize x, ← NormedSpace.norm_smul_normalize y]
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  have hsq : ‖x - y‖ ^ 2 = (‖x‖ - ‖y‖) ^ 2 + ‖x‖ * ‖y‖ *
      ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, NormedSpace.norm_normalize hx,
      NormedSpace.norm_normalize hy, hi]
    ring
  have hm : 0 ≤ min ‖x‖ ‖y‖ := le_min (norm_nonneg _) (norm_nonneg _)
  have hmin : (min ‖x‖ ‖y‖) ^ 2 ≤ ‖x‖ * ‖y‖ := by
    simpa only [pow_two] using
      mul_le_mul (min_le_left ‖x‖ ‖y‖) (min_le_right ‖x‖ ‖y‖) hm (norm_nonneg x)
  have hprod := mul_le_mul_of_nonneg_right hmin
    (sq_nonneg ‖NormedSpace.normalize x - NormedSpace.normalize y‖)
  apply (sq_le_sq₀ (mul_nonneg hm (norm_nonneg _)) (norm_nonneg _)).mp
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- The angular form of the chord estimate in Lemma 4.10 of arXiv:2511.07636. -/
theorem two_mul_sin_dist_normalize_mul_le {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    {c : ℝ} (hcx : c ≤ ‖x‖) (hcy : c ≤ ‖y‖) :
    2 * Real.sin (dist (AngSphere.normalize x hx) (AngSphere.normalize y hy) / 2) * c ≤
      ‖x - y‖ := by
  have chord : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ =
      2 * Real.sin (dist (AngSphere.normalize x hx) (AngSphere.normalize y hy) / 2) := by
    simpa only [Subtype.dist_eq, dist_eq_norm, AngSphere.coe_toSphere,
      AngSphere.coe_normalize, AngSphere.dist_eq_angle] using
      AngSphere.chord_eq_two_mul_sin (AngSphere.normalize x hx).toSphere
        (AngSphere.normalize y hy).toSphere
  calc
    _ = c * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ := by rw [chord]; ring
    _ ≤ min ‖x‖ ‖y‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ :=
      mul_le_mul_of_nonneg_right (le_min hcx hcy) (norm_nonneg _)
    _ ≤ ‖x - y‖ := norm_sub_normalize_mul_min_le hx hy

/-- The angular diameter bounds every spherical modulus of discontinuity. -/
theorem modDisc_angSphere_le_pi [TopologicalSpace X] (f : X → AngSphere E) :
    Rips.modDisc f ≤ ENNReal.ofReal Real.pi := by
  apply Rips.modDisc_le_of_local
  intro x
  refine ⟨univ, univ_mem, ediam_image_le_iff.mpr ?_⟩
  intro a _ b _
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (AngSphere.dist_le_pi _ _)

/-- The normalization estimate of Lemma 4.11 of arXiv:2511.07636, for any common
nonnegative lower bound on the norms. -/
theorem two_mul_sin_modDisc_normalize_mul_le_of_forall_le [TopologicalSpace X]
    (g : X → E) (hg : ∀ x, g x ≠ 0) {c : ℝ} (hc : 0 ≤ c) (hcg : ∀ x, c ≤ ‖g x‖) :
    ENNReal.ofReal (2 * Real.sin
      ((Rips.modDisc (fun x => AngSphere.normalize (g x) (hg x))).toReal / 2) * c) ≤
      Rips.modDisc g := by
  let Φ := fun x => AngSphere.normalize (g x) (hg x)
  let A := (Rips.modDisc Φ).toReal
  change ENNReal.ofReal (2 * Real.sin (A / 2) * c) ≤ Rips.modDisc g
  by_contra! small
  have hApos : 0 < A := by
    by_contra! hA
    have hzero : A = 0 := le_antisymm hA ENNReal.toReal_nonneg
    simp only [hzero, zero_div, Real.sin_zero, mul_zero, zero_mul,
      ENNReal.ofReal_zero, not_lt_zero] at small
  obtain ⟨δ, hgδ, hδA⟩ := exists_between small
  have cont : Continuous (fun t : ℝ => ENNReal.ofReal (2 * Real.sin (t / 2) * c)) :=
    ENNReal.continuous_ofReal.comp
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_id.div_const 2))).mul continuous_const)
  have near : ∀ᶠ t in 𝓝[<] A, δ < ENNReal.ofReal (2 * Real.sin (t / 2) * c) :=
    (cont.continuousAt.eventually (eventually_gt_nhds hδA)).filter_mono
      nhdsWithin_le_nhds
  have interval : ∀ᶠ t in 𝓝[<] A, t ∈ Ioo 0 A := Ioo_mem_nhdsLT hApos
  obtain ⟨θ, ⟨hθ0, hθA⟩, hδθ⟩ := (interval.and near).exists
  obtain ⟨b, hb⟩ := iInf_lt_iff.mp hgδ
  obtain ⟨localBound, hbδ⟩ := iInf_lt_iff.mp hb
  have hmod : Rips.modDisc Φ ≤ ENNReal.ofReal θ := by
    apply Rips.modDisc_le_of_local
    intro z
    obtain ⟨U, hU, hUg⟩ := localBound z
    refine ⟨U, hU, ediam_image_le_iff.mpr ?_⟩
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    by_contra! hθxy
    have hs : Real.sin (θ / 2) ≤ Real.sin (dist (Φ x) (Φ y) / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [AngSphere.dist_le_pi (Φ x) (Φ y)]) (by linarith)
    have lower : 2 * Real.sin (θ / 2) * c ≤ ‖g x - g y‖ := calc
      _ ≤ 2 * Real.sin (dist (Φ x) (Φ y) / 2) * c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hc
      _ ≤ ‖g x - g y‖ := two_mul_sin_dist_normalize_mul_le (hg x) (hg y) (hcg x) (hcg y)
    have upper : ENNReal.ofReal ‖g x - g y‖ ≤ b := by
      simpa only [edist_dist, dist_eq_norm] using
        (edist_le_ediam_of_mem (mem_image_of_mem g hx) (mem_image_of_mem g hy)).trans hUg
    exact (hbδ.trans hδθ).not_ge ((ENNReal.ofReal_le_ofReal lower).trans upper)
  have : A ≤ θ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmod
    simpa only [ENNReal.toReal_ofReal hθ0.le] using h
  exact hθA.not_ge this

/-- Lemma 4.11 of arXiv:2511.07636: the infimum of the norms and the angular modulus
bound the original modulus of discontinuity. The real infimum is zero on an empty domain. -/
theorem two_mul_sin_modDisc_normalize_mul_le [TopologicalSpace X]
    (g : X → E) (hg : ∀ x, g x ≠ 0) :
    ENNReal.ofReal (2 * Real.sin
      ((Rips.modDisc (fun x => AngSphere.normalize (g x) (hg x))).toReal / 2) *
        (⨅ x, ‖g x‖)) ≤ Rips.modDisc g := by
  apply two_mul_sin_modDisc_normalize_mul_le_of_forall_le g hg
    (Real.iInf_nonneg fun x => norm_nonneg (g x))
  intro x
  exact ciInf_le ⟨0, fun _ ⟨y, hy⟩ => hy ▸ norm_nonneg (g y)⟩ x

end TopComb.Discontinuity
