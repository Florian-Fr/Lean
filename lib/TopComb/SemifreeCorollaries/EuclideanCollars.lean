module

public import TopComb.CircleBoundaryIndex.CollarCohomology

@[expose] public section

/-!
# The collar at infinity of the Euclidean space

* `TopComb.SemifreeCorollaries.euclideanCollar`: let `Ψ` be a homeomorphism of `S` with the unit
  sphere of `ℝᵐ⁺¹`. The complement of the origin of `ℝᵐ⁺¹` is an open collar
  `(t, y) ↦ √(ε/t - 1) Ψ(y)`, `0 < t < ε`, over `S`;
* `TopComb.SemifreeCorollaries.isSmooth_euclideanCollar`: it is smooth if `Ψ` is a diffeomorphism.
-/

noncomputable section

open Set Function Topology Module Metric Manifold
open scoped ContDiff Manifold

namespace TopComb.SemifreeCorollaries

variable {m : ℕ}

/-- The point `v/‖v‖` of the unit sphere for `v ≠ 0`. -/
def spherePoint (v : EuclideanSpace ℝ (Fin (m + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  open Classical in if h : v ≠ 0 then ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2
    (norm_smul_inv_norm (𝕜 := ℝ) h)⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩

theorem coe_spherePoint {v : EuclideanSpace ℝ (Fin (m + 1))} (h : v ≠ 0) :
    (spherePoint v : EuclideanSpace ℝ (Fin (m + 1))) = ‖v‖⁻¹ • v := by
  rw [spherePoint, dite_eq_left h]

theorem norm_smul_spherePoint (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖v‖ • (spherePoint v : EuclideanSpace ℝ (Fin (m + 1))) = v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp
  · rw [coe_spherePoint h, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

theorem norm_smul_sphere {t : ℝ} (ht : 0 ≤ t) (y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ‖t • (y : EuclideanSpace ℝ (Fin (m + 1)))‖ = t := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht]

theorem smul_sphere_ne_zero {t : ℝ} (ht : 0 < t)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    t • (y : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := fun h => by
  have h1 := norm_smul_sphere ht.le y
  rw [h, norm_zero] at h1
  exact ht.ne h1

theorem spherePoint_smul {t : ℝ} (ht : 0 < t) (y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    spherePoint (t • (y : EuclideanSpace ℝ (Fin (m + 1)))) = y := Subtype.ext <| by
  rw [coe_spherePoint (smul_sphere_ne_zero ht y), norm_smul_sphere ht.le,
    inv_smul_smul₀ ht.ne']

theorem contMDiffOn_spherePoint :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡 m) ∞ (spherePoint (m := m)) {0}ᶜ := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      fun v : U =>
        ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • (v : EuclideanSpace ℝ (Fin (m + 1))) :=
    fun v => by
      have h2 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (m + 1)) => ‖w‖⁻¹ • w) v :=
        ((contDiffAt_norm ℝ v.2).inv (norm_ne_zero_iff.2 v.2)).smul contDiffAt_id
      exact (contMDiffAt_subtype_iff (U := U)).2 h2.contMDiffAt
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡 m) ∞
      fun v : U => spherePoint (v : EuclideanSpace ℝ (Fin (m + 1))) := by
    refine (h1.codRestrict_sphere (n := m) fun v => mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (𝕜 := ℝ) v.2)).congr fun v => Subtype.ext ?_
    exact coe_spherePoint v.2
  exact fun v hv => ((contMDiffAt_subtype_iff (U := U)).1 (h2 ⟨v, hv⟩)).contMDiffWithinAt

variable {S : Type} [TopologicalSpace S]

theorem radius_pos {ε t : ℝ} (h₀ : 0 < t) (h₁ : t < ε) : 0 < ε / t - 1 :=
  sub_pos.2 ((one_lt_div h₀).2 h₁)

theorem euclideanDist_lt_iff {ε : ℝ} (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ε / (1 + ‖v‖ ^ 2) < ε ↔ v ≠ 0 := by
  rw [div_lt_iff₀ (by positivity), lt_mul_iff_one_lt_right hε, lt_add_iff_pos_right,
    sq_pos_iff, norm_ne_zero_iff]

/-- **The collar at infinity** `(t, y) ↦ √(ε/t - 1) Ψ(y)` of the Euclidean space. -/
def euclideanCollar (Ψ : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {ε : ℝ} (hε : 0 < ε) :
    OpenCollar (EuclideanSpace ℝ (Fin (m + 1))) S where
  dist v := ε / (1 + ‖v‖ ^ 2)
  proj v := Ψ.symm (spherePoint v)
  size := ε
  param q := √(ε / q.1 - 1) • (Ψ q.2 : EuclideanSpace ℝ (Fin (m + 1)))
  continuous_dist := continuous_const.div (by fun_prop) fun v => by positivity
  dist_pos v := by positivity
  size_pos := hε
  continuousOn_proj := Ψ.symm.continuous.comp_continuousOn
    (contMDiffOn_spherePoint.continuousOn.mono fun v hv => (euclideanDist_lt_iff hε v).1 hv)
  continuousOn_param := by
    have h : ContinuousOn (fun q : ℝ × S => ε / q.1 - 1) {q | 0 < q.1 ∧ q.1 < ε} :=
      (continuousOn_const.div continuousOn_fst fun q (hq : 0 < q.1 ∧ _) => hq.1.ne').sub
        continuousOn_const
    exact (Real.continuous_sqrt.comp_continuousOn h).smul (by fun_prop)
  dist_param t y h₀ h₁ := by
    have h := radius_pos h₀ h₁
    rw [norm_smul_sphere (Real.sqrt_nonneg _), Real.sq_sqrt h.le, add_sub_cancel,
      div_div_cancel₀ hε.ne']
  proj_param t y h₀ h₁ := by
    rw [spherePoint_smul (Real.sqrt_pos.2 (radius_pos h₀ h₁)), Ψ.symm_apply_apply]
  param_dist v _ := by
    rw [Ψ.apply_symm_apply, div_div_cancel₀ hε.ne', add_sub_cancel_left,
      Real.sqrt_sq (norm_nonneg _), norm_smul_spherePoint]
  isCompact δ hδ := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) √(ε / δ)).of_isClosed_subset
      (isClosed_le continuous_const (continuous_const.div (by fun_prop) fun v => by positivity))
      fun v hv => ?_
    have h : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
    have h1 : δ * (1 + ‖v‖ ^ 2) ≤ ε := (le_div_iff₀ h).1 hv
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hδ).2 ?_)
    linarith

theorem mem_collarSet_euclideanCollar (Ψ : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {ε : ℝ} (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    v ∈ (euclideanCollar Ψ hε).collarSet ↔ v ≠ 0 := euclideanDist_lt_iff hε v

/-- The collar at infinity is smooth if `Ψ` is a diffeomorphism. -/
theorem isSmooth_euclideanCollar [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
    (Ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {ε : ℝ} (hε : 0 < ε) :
    (euclideanCollar Ψ.toHomeomorph hε).IsSmooth (E := EuclideanSpace ℝ (Fin (m + 1))) (𝓡 m) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨?_, ?_, ?_⟩
  · have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin (m + 1)) => ε / (1 + ‖v‖ ^ 2) :=
      contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun v => by positivity
    exact h.contMDiff.contMDiffOn
  · exact Ψ.symm.contMDiff.comp_contMDiffOn
      (contMDiffOn_spherePoint.mono fun v hv => (euclideanDist_lt_iff hε v).1 hv)
  · have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => √(ε / t - 1)) {t | 0 < t ∧ t < ε} := fun t ht =>
      (((contDiffAt_const.div contDiffAt_id ht.1.ne').sub contDiffAt_const).sqrt
        (radius_pos ht.1 ht.2).ne').contDiffWithinAt
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × S => √(ε / q.1 - 1))
        {q | 0 < q.1 ∧ q.1 < ε} := h1.contMDiffOn.comp contMDiffOn_fst fun q hq => hq
    exact h2.smul ((contMDiff_coe_sphere.comp (Ψ.contMDiff.comp contMDiff_snd)).contMDiffOn)

end TopComb.SemifreeCorollaries
