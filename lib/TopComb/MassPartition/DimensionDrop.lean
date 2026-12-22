module

public import TopComb.MassPartition.OrthantMarginal

/-!
# Equipartitions in one lower dimension

Lemma 2.2 of arXiv:1001.0193, with the number of masses first in `massDelta`.
The radial lift sends each point `x` to the segment from `(x, −1)` to `2 • (x, −1)`.
A hyperplane through the origin cuts the entire segment on the side prescribed by its
affine restriction at height `−1`. A standard Gaussian forces all cuts through the origin.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Products

variable {d k : ℕ}

/-- The point at parameter `t` on the ray through `(x, −1)`. -/
def radialPoint (z : E d × ℝ) : E (d + 1) :=
  z.2 • hypPoint z.1 (-1)

theorem continuous_radialPoint : Continuous (radialPoint (d := d)) := by
  refine continuous_snd.smul ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  intro i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_const
  · simp only [Fin.snoc_castSucc]
    fun_prop

theorem inner_radialPoint (u : E (d + 1)) (x : E d) (t : ℝ) :
    inner ℝ u (radialPoint (x, t)) = t * hypValue u x := by
  rw [radialPoint, real_inner_smul_right, hypValue_eq]
  simp [hypPoint, PiLp.inner_apply, Fin.sum_univ_castSucc, sub_eq_add_neg, mul_comm]

/-- Lift a mass on the plane `x_{d+1} = −1` along rays from the origin, with
the same uniform distribution on the radial parameter interval `[1,2]` on each ray. -/
def radialLift (μ : Measure (E d)) : Measure (E (d + 1)) :=
  (μ.prod (volume.restrict (Icc (1 : ℝ) 2))).map radialPoint

/-- Almost every ray meets any prescribed affine hyperplane at most once. -/
theorem IsMass.radialLift_mass {μ : Measure (E d)} (hμ : IsMass μ) :
    IsMass (radialLift μ) := by
  have := hμ.1
  refine ⟨by unfold radialLift; infer_instance, fun u hu b => ?_⟩
  have hs : MeasurableSet {y | inner ℝ u y = b} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [radialLift, Measure.map_apply continuous_radialPoint.measurable hs,
    Measure.prod_apply (continuous_radialPoint.measurable hs)]
  have hv : ∀ᵐ x ∂μ, hypValue u x ≠ 0 := by
    simpa [ae_iff] using hμ.measure_hypValue_eq_zero hu
  rw [← lintegral_zero (μ := μ)]
  apply lintegral_congr_ae
  filter_upwards [hv] with x hx
  apply Measure.absolutelyContinuous_restrict
  refine measure_mono_null ?_ (Real.volume_singleton (a := b / hypValue u x))
  intro t ht
  change inner ℝ u (radialPoint (x, t)) = b at ht
  rw [inner_radialPoint] at ht
  exact (eq_div_iff hx).mpr ht

/-- Each central orthant cuts the radial lift in exactly the mass of the corresponding
affine orthant in the original space. -/
theorem radialLift_orthant (μ : Measure (E d)) [IsFiniteMeasure μ]
    (u : Fin k → E (d + 1)) (β : Fin k → ZMod 2) :
    radialLift μ (affineOrthant u 0 β) = μ (orthant u β) := by
  have hs := measurableSet_affineOrthant u 0 β
  rw [radialLift, Measure.map_apply continuous_radialPoint.measurable hs,
    Measure.prod_apply_symm (continuous_radialPoint.measurable hs)]
  calc
    _ = ∫⁻ _ : ℝ, μ (orthant u β) ∂volume.restrict (Icc 1 2) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      congr 1
      ext x
      simp only [mem_preimage, affineOrthant, mem_ofPred_eq, Pi.zero_apply, sub_zero,
        inner_radialPoint, orthant]
      refine forall_congr' fun i => ?_
      rw [mul_left_comm, mul_pos_iff_of_pos_left ht']
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num

theorem radialLift_univ (μ : Measure (E d)) :
    radialLift μ univ = μ univ := by
  rw [radialLift, Measure.map_apply continuous_radialPoint.measurable MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Real.volume_Icc]
  norm_num

/-- For a nonzero mass, the restriction of a central equipartition of its radial lift
to the plane `x_{d+1} = −1` gives an affine equipartition. -/
theorem IsEquipartitionK.of_radialLift {μ : Measure (E d)} (hμ : IsMass μ) (h0 : μ univ ≠ 0)
    {u : Fin k → E (d + 1)} (h : IsEquipartitionK (radialLift μ) u 0) :
    IsEquipartitionK μ (fun i => hypNormal (u i)) (fun i => u i (Fin.last d)) := by
  have := hμ.1
  constructor
  · intro i hi
    let b : ZMod 2 := if 0 < u i (Fin.last d) then 0 else 1
    have hempty : orthant u (fun _ => b) = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have hp := hy i
      simp only [hypValue, hi, inner_zero_left, zero_sub, b] at hp
      split_ifs at hp with hpos
      · rw [walshSign_zero] at hp
        linarith
      · rw [walshSign_one] at hp
        linarith
    have hmass := h.two_pow_mul hμ.radialLift_mass (fun _ => b)
    rw [radialLift_orthant, hempty, measure_empty, mul_zero, radialLift_univ] at hmass
    exact h0 hmass.symm
  · intro β γ
    have heq := h.2 β γ
    rw [radialLift_orthant, radialLift_orthant] at heq
    exact heq

theorem isMass_stdGaussian (m : ℕ) : IsMass (stdGaussian (E m)) :=
  ⟨inferInstance, fun _ hu a => stdGaussian_hyperplane_null hu a⟩

theorem IsBisector.stdGaussian_offset {u : E d} (hu : u ≠ 0) {a : ℝ}
    (h : IsBisector (stdGaussian (E d)) u a) : a = 0 := by
  apply (strictAnti_halfDiff_stdGaussian hu).injective
  rw [show halfDiff (stdGaussian (E d)) u a = 0 from h,
    halfDiff_stdGaussian hu, zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- The dimension reduction of Lemma 2.2 of arXiv:1001.0193, for any admissible triple.
A common equipartition of the lifted masses and a standard Gaussian restricts to a
common equipartition in one lower dimension. -/
theorem MassEquipartPropK.dimension_drop {j : ℕ} (h : MassEquipartPropK (j + 1) k (d + 1)) :
    MassEquipartPropK j k d := by
  classical
  intro μ hμ
  let ν : Fin j → Measure (E d) := fun l =>
    if μ l univ = 0 then stdGaussian (E d) else μ l
  have hν : ∀ l, IsMass (ν l) := fun l => by
    unfold ν
    split
    · exact isMass_stdGaussian d
    · exact hμ l
  have hν0 : ∀ l, ν l univ ≠ 0 := fun l => by
    unfold ν
    split
    · simp
    · assumption
  let ρ : Fin (j + 1) → Measure (E (d + 1)) :=
    Fin.cons (stdGaussian (E (d + 1))) (fun l => radialLift (ν l))
  have hρ : ∀ i, IsMass (ρ i) := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa only [ρ, Fin.cons_zero] using isMass_stdGaussian (d + 1)
    · simpa only [ρ, Fin.cons_succ] using (hν l).radialLift_mass
  obtain ⟨u, a, hu⟩ := h ρ hρ
  have hG : IsEquipartitionK (stdGaussian (E (d + 1))) u a := by
    simpa only [ρ, Fin.cons_zero] using hu 0
  have ha : a = 0 := funext fun i =>
    (hG.isBisector (isMass_stdGaussian _) i).stdGaussian_offset (hG.1 i)
  subst a
  refine ⟨fun i => hypNormal (u i), fun i => u i (Fin.last d), fun l => ?_⟩
  have hl : IsEquipartitionK (radialLift (ν l)) u 0 := by
    simpa only [ρ, Fin.cons_succ] using hu l.succ
  have heq := hl.of_radialLift (hν l) (hν0 l)
  by_cases h0 : μ l univ = 0
  · refine ⟨heq.1, fun β γ => ?_⟩
    rw [measure_mono_null (subset_univ _) h0, measure_mono_null (subset_univ _) h0]
  · simpa only [ν, h0, ite_false] using heq

/-- Lemma 2.2 of arXiv:1001.0193. For a positive number of hyperplanes, prescribing
one further mass increases the least sufficient dimension by at least one. -/
theorem massDelta_add_one_le_succ {j : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    massDelta j k + 1 ≤ massDelta (j + 1) k := by
  have hj' : 1 ≤ j + 1 := Nat.succ_pos j
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (show massDelta (j + 1) k ≠ 0 from ne_of_gt (hk.trans (le_massDelta hj')))
  have h : MassEquipartPropK (j + 1) k (m + 1) := by
    rw [← Nat.succ_eq_add_one m, ← hm]
    exact massEquipartPropK_massDelta hj'
  rw [hm]
  exact Nat.succ_le_succ ((massEquipartPropK_iff_massDelta_le hj).mp h.dimension_drop)

/-- Repeated dimension reduction. -/
theorem massDelta_add_le {j : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (r : ℕ) :
    massDelta j k + r ≤ massDelta (j + r) k := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    exact (Nat.succ_le_succ ih).trans
      (massDelta_add_one_le_succ (hj.trans (Nat.le_add_right j r)) hk)

end TopComb.MassPartition
