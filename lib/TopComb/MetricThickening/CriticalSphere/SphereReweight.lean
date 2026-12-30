module

public import TopComb.MetricThickening.CriticalSphere.Circle
public import TopComb.MetricThickening.CriticalSphere.Reweight

@[expose] public section

/-!
# The normalized barycenter homotopy for spherical thickenings

The first segment reweights a law by the positive part of the inner product with its
mean. The second segment introduces the Dirac mass at the normalized original mean.
Every surviving atom is at least as close to this direction as the original diameter.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real
open scoped ContinuousMap RealInnerProductSpace Classical

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem continuous_sphereMean [FiniteDimensional ℝ E] :
    Continuous (sphereMean : FiniteProbability (AngSphere E) → E) := by
  let lift (μ : FiniteProbability (AngSphere E)) : MetricThickening (AngSphere E) π :=
    ⟨μ, fun x _ y _ => AngSphere.dist_le_pi x y⟩
  have hl : Continuous lift := (Isometry.of_dist_eq fun _ _ => rfl : Isometry lift).continuous
  exact MetricThickening.continuous_barycenter.comp hl

/-- The weight assigned to an atom before normalizing the reweighted law. -/
def hemisphereWeight (m : E) (x : AngSphere E) : ℝ := max ⟪m, (x : E)⟫ 0

theorem hemisphereWeight_nonneg (m : E) (x : AngSphere E) : 0 ≤ hemisphereWeight m x :=
  le_max_right _ _

theorem hemisphereWeight_le (m : E) (x : AngSphere E) :
    hemisphereWeight m x ≤ ‖m‖ := by
  refine max_le ?_ (norm_nonneg _)
  exact (le_abs_self _).trans (by simpa using abs_real_inner_le_norm m (x : E))

theorem abs_hemisphereWeight_sub_le (m m' : E) (hm : ‖m‖ ≤ 1) (x y : AngSphere E) :
    |hemisphereWeight m x - hemisphereWeight m' y| ≤ ‖m - m'‖ + dist x y := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have heq : ⟪m, (x : E)⟫ - ⟪m', (y : E)⟫ =
      ⟪m, (x : E) - y⟫ + ⟪m - m', (y : E)⟫ := by
    rw [inner_sub_right, inner_sub_left]
    ring
  have hxy : ‖(x : E) - y‖ ≤ dist x y := by
    rw [← dist_eq_norm, AngSphere.dist_eq_angle]
    exact AngSphere.chord_le_angle x.toSphere y.toSphere
  rw [heq]
  calc
    _ ≤ |⟪m, (x : E) - y⟫| + |⟪m - m', (y : E)⟫| := abs_add_le _ _
    _ ≤ ‖m‖ * ‖(x : E) - y‖ + ‖m - m'‖ := by
      simpa only [AngSphere.coe_norm, mul_one] using add_le_add
        (abs_real_inner_le_norm m ((x : E) - y)) (abs_real_inner_le_norm (m - m') (y : E))
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hm (norm_nonneg ((x : E) - y))]

theorem hemisphere_normalizer_pos (μ : FiniteProbability (AngSphere E))
    (hm : sphereMean μ ≠ 0) : 0 < μ.linearExt (hemisphereWeight (sphereMean μ)) := by
  have h := μ.linearExt_mono (f := fun x : AngSphere E => ⟪sphereMean μ, (x : E)⟫)
    (g := hemisphereWeight (sphereMean μ)) fun _ _ => le_max_left _ _
  rw [← inner_sphereMean, real_inner_self_eq_norm_sq] at h
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hm)).trans_le h

/-- Reweight by the positive part of the inner product with the mean. -/
def hemisphereReweight (μ : FiniteProbability (AngSphere E)) (hm : sphereMean μ ≠ 0) :
    FiniteProbability (AngSphere E) :=
  μ.reweight _ (hemisphereWeight_nonneg _) (hemisphere_normalizer_pos μ hm)

theorem continuous_hemisphereReweight [FiniteDimensional ℝ E] :
    Continuous (fun μ : {μ : FiniteProbability (AngSphere E) // sphereMean μ ≠ 0} =>
      hemisphereReweight μ.1 μ.2) := by
  apply Metric.continuous_iff.mpr
  intro μ ε hε
  let Z := μ.1.linearExt (hemisphereWeight (sphereMean μ.1))
  have hZ : 0 < Z := hemisphere_normalizer_pos μ.1 μ.2
  let η := ε * Z / (2 + 8 * π)
  have heta : 0 < η := by dsimp [η]; positivity
  have hc := Metric.continuous_iff.mp
    (continuous_sphereMean.comp (continuous_subtype_val :
      Continuous (Subtype.val : {μ : FiniteProbability (AngSphere E) // sphereMean μ ≠ 0} →
        FiniteProbability (AngSphere E)))) μ η heta
  obtain ⟨δ, hδ, hc⟩ := hc
  refine ⟨min δ η, lt_min hδ heta, fun ν hν => ?_⟩
  have hd : dist μ.1 ν.1 < η := by
    have hh := (lt_min_iff.mp hν).2
    change dist ν.1 μ.1 < η at hh
    rwa [dist_comm] at hh
  obtain ⟨p, hp⟩ := FiniteProbability.exists_cost_lt (μ := μ.1) (ν := ν.1) hd
  have hm : ‖sphereMean μ.1 - sphereMean ν.1‖ < η := by
    rw [← dist_eq_norm, dist_comm]
    exact hc ν (lt_min_iff.mp hν).1
  have hb := FiniteProbability.dist_reweight_le_of_coupling p
    (hemisphereWeight_nonneg (sphereMean μ.1)) (hemisphereWeight_nonneg (sphereMean ν.1))
    (hemisphere_normalizer_pos μ.1 μ.2) (hemisphere_normalizer_pos ν.1 ν.2)
    AngSphere.dist_le_pi Real.pi_pos.le
    (fun x => (hemisphereWeight_le _ x).trans (norm_sphereMean_le _))
    (L := 1) (fun x y => by simpa only [one_mul] using
      abs_hemisphereWeight_sub_le _ _ (norm_sphereMean_le μ.1) x y)
  simp only [one_mul] at hb
  rw [dist_comm]
  refine hb.trans_lt ((div_lt_iff₀ hZ).mpr ?_)
  have haux : (2 + 8 * π) * η = ε * Z := by
    dsimp [η]
    field_simp
  have hb₁ := mul_lt_mul_of_pos_left (add_lt_add hm hp) (by positivity : 0 < 2 * π)
  have hb₂ := mul_pos (by positivity : 0 < 1 + 4 * π) heta
  nlinarith

theorem hemisphereReweight_support_subset (μ : FiniteProbability (AngSphere E))
    (hm : sphereMean μ ≠ 0) :
    (hemisphereReweight μ hm).weights.support ⊆ μ.weights.support :=
  FiniteProbability.support_reweight_subset _ _ _ _

theorem inner_pos_of_mem_hemisphereReweight {μ : FiniteProbability (AngSphere E)}
    {hm : sphereMean μ ≠ 0} {x : AngSphere E}
    (hx : x ∈ (hemisphereReweight μ hm).weights.support) :
    0 < ⟪(AngSphere.normalize (sphereMean μ) hm : E), (x : E)⟫ := by
  have h := FiniteProbability.pos_of_mem_support_reweight hx
  change 0 < max ⟪sphereMean μ, (x : E)⟫ 0 at h
  rw [lt_max_iff] at h
  rw [AngSphere.coe_normalize, real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hm)) (h.resolve_right (lt_irrefl _))

theorem dist_normalize_le_of_mem_hemisphereReweight {μ : FiniteProbability (AngSphere E)}
    {hm : sphereMean μ ≠ 0} {x : AngSphere E} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρπ : ρ ≤ π)
    (hμ : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y ≤ ρ)
    (hx : x ∈ (hemisphereReweight μ hm).weights.support) :
    dist x (AngSphere.normalize (sphereMean μ) hm) ≤ ρ := by
  have hcos : cos ρ ≤ ⟪(x : E), sphereMean μ⟫ := by
    rw [inner_sphereMean, ← FiniteProbability.linearExt_const (X := AngSphere E) (cos ρ) μ]
    exact μ.linearExt_mono fun y hy => cos_le_inner_of_dist_le hρπ
      (hμ y hy x (hemisphereReweight_support_subset μ hm hx))
  have hpos := inner_pos_of_mem_hemisphereReweight hx
  rw [AngSphere.coe_normalize, real_inner_smul_left, 
    ← div_eq_inv_mul] at hpos
  have hn := norm_pos_iff.mpr hm
  have hinner : 0 < ⟪(x : E), sphereMean μ⟫ := by
    rw [real_inner_comm]
    simpa using (lt_div_iff₀ hn).mp hpos
  apply dist_le_of_cos_le_inner hρ0 hρπ
  rw [AngSphere.coe_normalize, real_inner_smul_left, ← div_eq_inv_mul]
  rw [← real_inner_comm (x : E) (sphereMean μ)] at hcos hinner
  refine hcos.trans ((le_div_iff₀ hn).mpr ?_)
  exact mul_le_of_le_one_right (by simpa using hinner.le) (norm_sphereMean_le μ)


section Homotopy

variable [FiniteDimensional ℝ E]

/-- Concatenate the support reweighting and the segment to the normalized original mean. -/
def hemisphereHomotopyEquiv (K : PreAbstractSimplicialComplex (AngSphere E))
    (hsing : ∀ x, {x} ∈ K) (hm : ∀ μ : ComplexThickening K, sphereMean μ.1 ≠ 0)
    (hstar : ∀ μ : ComplexThickening K,
      (hemisphereReweight μ.1 (hm μ)).weights.support ∪
        {AngSphere.normalize (sphereMean μ.1) (hm μ)} ∈ K) :
    ComplexThickening K ≃ₕ AngSphere E := by
  classical
  let i : C(AngSphere E, ComplexThickening K) :=
    ⟨ComplexThickening.diracMap hsing, (ComplexThickening.isometry_diracMap hsing).continuous⟩
  let b : C(ComplexThickening K, AngSphere E) :=
    ⟨fun μ => AngSphere.normalize (sphereMean μ.1) (hm μ),
      AngSphere.continuous_normalize.comp
        ((continuous_sphereMean.comp continuous_subtype_val).subtype_mk hm)⟩
  let R : C(ComplexThickening K, ComplexThickening K) :=
    ⟨fun μ => ⟨hemisphereReweight μ.1 (hm μ),
      (K.isRelLowerSet_faces μ.2).2 (hemisphereReweight_support_subset _ _)
        (FiniteProbability.support_nonempty _)⟩,
      (continuous_hemisphereReweight.comp (continuous_subtype_val.subtype_mk hm)).subtype_mk _⟩
  have h₁ (p : unitInterval × ComplexThickening K) :
      (FiniteProbability.mix p.1 p.2.1 (R p.2).1).weights.support ∈ K := by
    refine (K.isRelLowerSet_faces p.2.2).2 (fun x hx => ?_) (FiniteProbability.support_nonempty _)
    rcases FiniteProbability.support_mix_subset p.1 _ _ hx with h | h
    · exact h
    · exact hemisphereReweight_support_subset p.2.1 (hm p.2) h
  have h₂ (p : unitInterval × ComplexThickening K) :
      (FiniteProbability.mix p.1 (R p.2).1 (i (b p.2)).1).weights.support ∈ K := by
    refine (K.isRelLowerSet_faces (hstar p.2)).2 (fun x hx => ?_)
      (FiniteProbability.support_nonempty _)
    rcases FiniteProbability.support_mix_subset p.1 _ _ hx with h | h
    · exact Finset.mem_union_left _ h
    · change x ∈ (FiniteProbability.dirac (b p.2)).weights.support at h
      rw [FiniteProbability.support_dirac] at h
      exact Finset.mem_union_right _ h
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id _) R :=
    { toFun := fun p => ⟨FiniteProbability.mix p.1 p.2.1 (R p.2).1, h₁ p⟩
      continuous_toFun := ComplexThickening.continuous_mix_of_continuous continuous_fst
        continuous_snd (R.continuous.comp continuous_snd) h₁
      map_zero_left := fun μ => Subtype.ext (FiniteProbability.mix_zero _ _)
      map_one_left := fun μ => Subtype.ext (FiniteProbability.mix_one _ _) }
  let H₂ : ContinuousMap.Homotopy R (i.comp b) :=
    { toFun := fun p => ⟨FiniteProbability.mix p.1 (R p.2).1 (i (b p.2)).1, h₂ p⟩
      continuous_toFun := ComplexThickening.continuous_mix_of_continuous continuous_fst
        (R.continuous.comp continuous_snd) ((i.comp b).continuous.comp continuous_snd) h₂
      map_zero_left := fun μ => Subtype.ext (FiniteProbability.mix_zero _ _)
      map_one_left := fun μ => Subtype.ext (FiniteProbability.mix_one _ _) }
  have hbi : b.comp i = ContinuousMap.id _ := by
    ext x
    change (AngSphere.normalize (sphereMean (i x).1) (hm (i x)) : E) = x
    rw [AngSphere.coe_normalize]
    change ‖sphereMean (FiniteProbability.dirac x)‖⁻¹ •
      sphereMean (FiniteProbability.dirac x) = (x : E)
    simp [sphereMean]
  exact
    { toFun := b
      invFun := i
      left_inv := ⟨(H₁.trans H₂).symm⟩
      right_inv := by rw [hbi] }

omit [FiniteDimensional ℝ E] in
theorem hemisphereReweight_union_dist_le {μ : FiniteProbability (AngSphere E)}
    {hm : sphereMean μ ≠ 0} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρπ : ρ ≤ π)
    (hμ : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y ≤ ρ) :
    ∀ x ∈ (hemisphereReweight μ hm).weights.support ∪ {AngSphere.normalize (sphereMean μ) hm},
      ∀ y ∈ (hemisphereReweight μ hm).weights.support ∪ {AngSphere.normalize (sphereMean μ) hm},
        dist x y ≤ ρ :=
  dist_le_of_mem_union_singleton hρ0
    (fun x hx y hy => hμ x (hemisphereReweight_support_subset _ _ hx)
      y (hemisphereReweight_support_subset _ _ hy))
    (fun _ hx => dist_normalize_le_of_mem_hemisphereReweight hρ0 hρπ hμ hx)

/-- Proposition 5.3 for the closed thickening below the regular-simplex angle. -/
theorem proposition_5_3_subcritical_le (hdim : 0 < Module.finrank ℝ E) {r : ℝ} (hr0 : 0 < r)
    (hr : r < arccos (-1 / (Module.finrank ℝ E : ℝ))) :
    ∃ e : ComplexThickening (vietorisRipsLe (AngSphere E) r) ≃ₕ AngSphere E,
      (∀ μ, ∃ h : sphereMean μ.1 ≠ 0, e.toFun μ = AngSphere.normalize (sphereMean μ.1) h) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr0.le) x := by
  classical
  have hm := sphereMean_ne_zero (vietorisRipsLe (AngSphere E) r)
    (fun _ h => (mem_vietorisRipsLe.mp h).2) hdim hr
  refine ⟨hemisphereHomotopyEquiv _ (singleton_mem_vietorisRipsLe hr0.le) hm ?_,
    fun μ => ⟨hm μ, rfl⟩, fun _ => rfl⟩
  exact fun μ => ⟨(FiniteProbability.support_nonempty _).mono Finset.subset_union_left,
    hemisphereReweight_union_dist_le hr0.le (hr.le.trans (arccos_le_pi _)) μ.2.2⟩

/-- Proposition 5.3 for the open thickening through the regular-simplex angle. -/
theorem proposition_5_3_through_critical_lt (hdim : 0 < Module.finrank ℝ E) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ arccos (-1 / (Module.finrank ℝ E : ℝ))) :
    ∃ e : ComplexThickening (vietorisRipsLt (AngSphere E) r) ≃ₕ AngSphere E,
      (∀ μ, ∃ h : sphereMean μ.1 ≠ 0, e.toFun μ = AngSphere.normalize (sphereMean μ.1) h) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr0) x := by
  classical
  let K := vietorisRipsLt (AngSphere E) r
  have hρ (μ : ComplexThickening K) := exists_lt_forall_dist_le μ.1.support_nonempty μ.2.2
  have hm (μ : ComplexThickening K) : sphereMean μ.1 ≠ 0 := by
    obtain ⟨ρ, hρr, hs⟩ := hρ μ
    exact MetricThickening.barycenter_ne_zero hdim (hρr.trans_le hr) ⟨μ.1, hs⟩
  refine ⟨hemisphereHomotopyEquiv K (singleton_mem_vietorisRipsLt hr0) hm ?_,
    fun μ => ⟨hm μ, rfl⟩, fun _ => rfl⟩
  intro μ
  obtain ⟨ρ, hρr, hs⟩ := hρ μ
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  have hρ0 := dist_nonneg.trans (hs x hx x hx)
  exact ⟨(FiniteProbability.support_nonempty _).mono Finset.subset_union_left,
    fun a ha b hb =>
      (hemisphereReweight_union_dist_le hρ0 (hρr.le.trans (hr.trans (arccos_le_pi _))) hs
        a ha b hb).trans_lt hρr⟩

end Homotopy
end TopComb.CriticalSphere
