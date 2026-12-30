module

public import TopComb.MetricThickening.CriticalSphere.CriticalDisks

@[expose] public section

/-!
# Retraction of the superlevel set of the barycenter norm

This is part of the proof of Theorem 5.4 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real
open scoped Classical RealInnerProductSpace ContinuousMap

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The superlevel set complementary to the interiors of the small regular simplex disks. -/
def criticalOuterLaws (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (CriticalThickening E) := {μ | criticalDiskRadius E ≤ ‖sphereMean μ.1‖}

omit [FiniteDimensional ℝ E] in
theorem sphereMean_dirac (x : AngSphere E) : sphereMean (FiniteProbability.dirac x) = (x : E) :=
  by simp [sphereMean]

omit [FiniteDimensional ℝ E] in
theorem norm_le_norm_sphereMean_mix_of_inner (μ ν ν' : FiniteProbability (AngSphere E))
    (hm : sphereMean μ ≠ 0) (t : unitInterval)
    (hν : ‖sphereMean μ‖ ^ 2 ≤ ⟪sphereMean μ, sphereMean ν⟫)
    (hν' : ‖sphereMean μ‖ ^ 2 ≤ ⟪sphereMean μ, sphereMean ν'⟫) :
    ‖sphereMean μ‖ ≤ ‖sphereMean (FiniteProbability.mix t ν ν')‖ := by
  have hh : ‖sphereMean μ‖ ^ 2 ≤
      ⟪sphereMean μ, sphereMean (FiniteProbability.mix t ν ν')⟫ := by
    rw [inner_sphereMean, FiniteProbability.linearExt_mix, ← inner_sphereMean, ← inner_sphereMean]
    have ha := mul_le_mul_of_nonneg_left hν (sub_nonneg.mpr t.2.2)
    have hb := mul_le_mul_of_nonneg_left hν' t.2.1
    linarith
  have hn := hh.trans (real_inner_le_norm _ _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hm)
  simpa [pow_two] using hn

omit [FiniteDimensional ℝ E] in
theorem norm_sq_le_inner_dirac_normalize (μ : FiniteProbability (AngSphere E))
    (hm : sphereMean μ ≠ 0) :
    ‖sphereMean μ‖ ^ 2 ≤
      ⟪sphereMean μ,
        sphereMean (FiniteProbability.dirac (AngSphere.normalize (sphereMean μ) hm))⟫ := by
  rw [sphereMean_dirac, AngSphere.coe_normalize, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hp := norm_pos_iff.mpr hm
  have h : ‖sphereMean μ‖⁻¹ * ‖sphereMean μ‖ ^ 2 = ‖sphereMean μ‖ := by
    field_simp [hp.ne']
  rw [h, pow_two]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_sphereMean_le _)

/-- The reweighting homotopy restricts to the superlevel set. -/
def criticalOuterHomotopyEquiv (hdim : 0 < Module.finrank ℝ E) :
    criticalOuterLaws E ≃ₕ AngSphere E := by
  let K := vietorisRipsLe (AngSphere E) (regularSimplexAngle E)
  have hr : 0 ≤ regularSimplexAngle E := arccos_nonneg _
  have ha := criticalDiskRadius_pos hdim
  have hd : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have ha1 : criticalDiskRadius E ≤ 1 := by
    unfold criticalDiskRadius
    rw [div_le_iff₀ (by linarith)]
    linarith
  let X := ↥(criticalOuterLaws E)
  have hm (μ : X) : sphereMean μ.1.1 ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (ha.trans_le μ.2))
  let b : C(X, AngSphere E) := ⟨fun μ => AngSphere.normalize (sphereMean μ.1.1) (hm μ),
    AngSphere.continuous_normalize.comp ((continuous_sphereMean.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hm)⟩
  let i₀ : C(AngSphere E, CriticalThickening E) :=
    ⟨ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr),
      (ComplexThickening.isometry_diracMap (singleton_mem_vietorisRipsLe hr)).continuous⟩
  have hi (x : AngSphere E) : i₀ x ∈ criticalOuterLaws E := by
    change criticalDiskRadius E ≤ ‖sphereMean (FiniteProbability.dirac x)‖
    rwa [sphereMean_dirac, AngSphere.coe_norm]
  let i : C(AngSphere E, X) := ⟨fun x => ⟨i₀ x, hi x⟩, i₀.continuous.subtype_mk hi⟩
  let R₀ : C(X, CriticalThickening E) :=
    ⟨fun μ => ⟨hemisphereReweight μ.1.1 (hm μ), (K.isRelLowerSet_faces μ.1.2).2
      (hemisphereReweight_support_subset _ _) (FiniteProbability.support_nonempty _)⟩,
      (continuous_hemisphereReweight.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hm)).subtype_mk _⟩
  have hR (t : unitInterval) (μ : X) :
      criticalDiskRadius E ≤ ‖sphereMean (FiniteProbability.mix t μ.1.1 (R₀ μ).1)‖ :=
    μ.2.trans (norm_le_norm_sphereMean_mix_of_inner _ _ _ (hm μ) t
      (by rw [real_inner_self_eq_norm_sq])
      (norm_sq_le_inner_sphereMean_hemisphereReweight _ (hm μ)))
  have hs (t : unitInterval) (μ : X) :
      criticalDiskRadius E ≤ ‖sphereMean (FiniteProbability.mix t (R₀ μ).1 (i₀ (b μ)).1)‖ :=
    μ.2.trans (norm_le_norm_sphereMean_mix_of_inner _ _ _ (hm μ) t
      (norm_sq_le_inner_sphereMean_hemisphereReweight _ (hm μ))
      (norm_sq_le_inner_dirac_normalize _ (hm μ)))
  have hRm (μ : X) : R₀ μ ∈ criticalOuterLaws E := by
    simpa [criticalOuterLaws] using hR 1 μ
  let R : C(X,X) := ⟨fun μ => ⟨R₀ μ, hRm μ⟩, R₀.continuous.subtype_mk hRm⟩
  have h₁ (p : unitInterval × X) :
      (FiniteProbability.mix p.1 p.2.1.1 (R₀ p.2).1).weights.support ∈ K := by
    refine (K.isRelLowerSet_faces p.2.1.2).2 (fun x hx => ?_) (FiniteProbability.support_nonempty _)
    rcases FiniteProbability.support_mix_subset p.1 _ _ hx with h | h
    · exact h
    · exact hemisphereReweight_support_subset p.2.1.1 (hm p.2) h
  have h₂ (p : unitInterval × X) :
      (FiniteProbability.mix p.1 (R₀ p.2).1 (i₀ (b p.2)).1).weights.support ∈ K := by
    let s := (R₀ p.2).1.weights.support ∪ {b p.2}
    have hs' : s ∈ K := ⟨(FiniteProbability.support_nonempty _).mono Finset.subset_union_left,
      hemisphereReweight_union_dist_le (hm := hm p.2) hr (arccos_le_pi _) p.2.1.2.2⟩
    refine (K.isRelLowerSet_faces hs').2 (fun x hx => ?_) (FiniteProbability.support_nonempty _)
    rcases FiniteProbability.support_mix_subset p.1 _ _ hx with h | h
    · exact Finset.mem_union_left _ h
    · change x ∈ (FiniteProbability.dirac (b p.2)).weights.support at h
      rw [FiniteProbability.support_dirac] at h
      exact Finset.mem_union_right _ h
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id _) R :=
    { toFun := fun p => ⟨⟨_, h₁ p⟩, hR p.1 p.2⟩
      continuous_toFun := (ComplexThickening.continuous_mix_of_continuous continuous_fst
        (continuous_subtype_val.comp continuous_snd)
        (R₀.continuous.comp continuous_snd) h₁).subtype_mk _
      map_zero_left := fun μ => Subtype.ext (Subtype.ext (FiniteProbability.mix_zero _ _))
      map_one_left := fun μ => Subtype.ext (Subtype.ext (FiniteProbability.mix_one _ _)) }
  let H₂ : ContinuousMap.Homotopy R (i.comp b) :=
    { toFun := fun p => ⟨⟨_, h₂ p⟩, hs p.1 p.2⟩
      continuous_toFun := (ComplexThickening.continuous_mix_of_continuous continuous_fst
        (R₀.continuous.comp continuous_snd)
        ((i₀.comp b).continuous.comp continuous_snd) h₂).subtype_mk _
      map_zero_left := fun μ => Subtype.ext (Subtype.ext (FiniteProbability.mix_zero _ _))
      map_one_left := fun μ => Subtype.ext (Subtype.ext (FiniteProbability.mix_one _ _)) }
  have hbi : b.comp i = ContinuousMap.id _ := by
    ext x
    change (AngSphere.normalize (sphereMean (i x).1.1) (hm (i x)) : E) = x
    rw [AngSphere.coe_normalize]
    change ‖sphereMean (FiniteProbability.dirac x)‖⁻¹ • sphereMean (FiniteProbability.dirac x) = _
    simp [sphereMean_dirac]
  exact { toFun := b, invFun := i, left_inv := ⟨(H₁.trans H₂).symm⟩,
          right_inv := by rw [hbi] }

theorem criticalOuterHomotopyEquiv_apply (hdim : 0 < Module.finrank ℝ E)
    (μ : criticalOuterLaws E) :
    (criticalOuterHomotopyEquiv hdim).toFun μ =
      AngSphere.normalize (sphereMean μ.1.1)
        (norm_ne_zero_iff.mp (ne_of_gt ((criticalDiskRadius_pos hdim).trans_le μ.2))) := rfl

end TopComb.CriticalSphere
