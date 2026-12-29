module

public import TopComb.ConvexSurfaceArea.Basic
public import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.Coarea.Lipschitz

/-!
# Surface area, volume and the gauge function

Let `K` be a convex set in a Euclidean space of dimension `n` with `0` in its interior, and let `g`
be its gauge function. The level set `{g = t}` is the frontier of `t K`, and its surface area is
`t ^ (n - 1)` times that of `K`. The coarea formula for `g` on `K` therefore gives
`S(K) = n ∫_K ‖∇g‖` (`surfaceArea_eq_lintegral_fderiv_gauge`).

If `K` contains a ball of radius `r`, then `g` has the Lipschitz constant `1 / r` for the centre
of the ball as origin, and hence `r S(K) ≤ n V(K)`
(`ofReal_mul_surfaceArea_le_finrank_mul_volume`). Equality holds for polytopes all of whose facets
touch the ball, since the gradient of `g` has norm `1 / r` almost everywhere
(`ofReal_mul_surfaceArea_eq_finrank_mul_volume`). An example is the cube
(`surfaceArea_unitCube`).

## References

* K. Ball, *Volume ratios and a reverse isoperimetric inequality*, J. London Math. Soc. 44 (1991),
  351–359
-/

@[expose] public section

open Bornology Filter Metric Module MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace TopComb.ConvexSurfaceArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- For `0 < t` the level set `{gauge K = t}` is the frontier of `t K`. -/
theorem gauge_eq_iff_mem_frontier_smul (hK : Convex ℝ K) (h0 : K ∈ 𝓝 0) {t : ℝ} (ht : 0 < t)
    (x : E) : gauge K x = t ↔ x ∈ frontier (t • K) := by
  have h1 : frontier (t • K) = t • frontier K :=
    ((Homeomorph.smulOfNeZero t ht.ne').image_frontier K).symm
  rw [h1, mem_smul_set_iff_inv_smul_mem₀ ht.ne', ← gauge_eq_one_iff_mem_frontier hK h0,
    gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_eq_one₀ ht.ne', eq_comm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Surface area and gauge function.** The surface area of a convex set `K` with `0` in its
interior is `n ∫_K ‖∇g‖`, where `g` is the gauge function of `K` and `n` the dimension. -/
theorem surfaceArea_eq_lintegral_fderiv_gauge (hK : Convex ℝ K) (h0 : K ∈ 𝓝 0) :
    surfaceArea K = finrank ℝ E * ∫⁻ x in K, ‖fderiv ℝ (gauge K) x‖ₑ := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn | hn
  · have : Subsingleton E := finrank_zero_iff.1 hn
    simp [surfaceArea, hn]
  obtain ⟨C, hC⟩ := hK.lipschitz_gauge h0
  have h1 :=
    hC.lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
      (s := interior K) isOpen_interior.measurableSet.nullMeasurableSet
  simp only [ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm, finrank_self] at h1
  have h2 : (interior K : Set E) =ᵐ[volume] K :=
    interior_ae_eq_of_null_frontier (hK.addHaar_frontier volume)
  rw [← setLIntegral_congr h2, ← h1]
  have h3 : ∫⁻ y : ℝ, μHE[finrank ℝ E - 1] (interior K ∩ gauge K ⁻¹' {y}) =
      ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ (finrank ℝ E - 1)) * surfaceArea K := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ))]
      with y hy
    by_cases h : y ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h]
      have h4 : interior K ∩ gauge K ⁻¹' {y} = frontier (y • K) := by
        ext x
        rw [← gauge_eq_iff_mem_frontier_smul hK h0 h.1, mem_inter_iff, mem_preimage,
          mem_singleton_iff, ← gauge_lt_one_iff_mem_interior hK h0]
        exact ⟨And.right, fun h5 ↦ ⟨h5 ▸ h.2, h5⟩⟩
      rw [h4, ← surfaceArea, surfaceArea_smul h.1.ne', ENNReal.ofReal_pow h.1.le,
        Real.eNorm_eq_ofReal h.1.le]
    · rw [indicator_of_notMem h]
      refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro x ⟨h5, rfl⟩
      exact h ⟨(gauge_nonneg x).lt_of_ne fun h6 ↦ hy h6.symm,
        (gauge_lt_one_iff_mem_interior hK h0).2 h5⟩
  have h4 : ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ (finrank ℝ E - 1)) =
      (finrank ℝ E : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    · rw [one_pow, zero_pow (by omega), sub_zero, ← Nat.cast_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
        ENNReal.ofReal_natCast]
    · exact ((continuous_pow _).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with y hy
      exact pow_nonneg hy.1.le _
  rw [h3, lintegral_mul_const _ (by fun_prop), h4, ← mul_assoc, ENNReal.mul_inv_cancel
    (by exact_mod_cast hn.ne') (by simp), one_mul]

private theorem ofReal_mul_surfaceArea_le_aux (hK : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hB : ball 0 r ⊆ K) : ENNReal.ofReal r * surfaceArea K ≤ finrank ℝ E * volume K := by
  lift r to ℝ≥0 using hr.le
  have h0 : K ∈ 𝓝 0 := mem_of_superset (ball_mem_nhds 0 hr) hB
  have hr' : r ≠ 0 := by exact_mod_cast hr.ne'
  have h1 := hK.lipschitzWith_gauge (r := r) (by exact_mod_cast hr) hB
  have h2 : ∫⁻ x in K, ‖fderiv ℝ (gauge K) x‖ₑ ≤ (r : ℝ≥0∞)⁻¹ * volume K := by
    rw [← setLIntegral_const]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.coe_inv hr', eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact norm_fderiv_le_of_lipschitz ℝ h1
  rw [surfaceArea_eq_lintegral_fderiv_gauge hK h0, ENNReal.ofReal_coe_nnreal]
  calc (r : ℝ≥0∞) * (finrank ℝ E * ∫⁻ x in K, ‖fderiv ℝ (gauge K) x‖ₑ)
      ≤ r * (finrank ℝ E * ((r : ℝ≥0∞)⁻¹ * volume K)) := by gcongr
    _ = r * (r : ℝ≥0∞)⁻¹ * (finrank ℝ E * volume K) := by ring
    _ = finrank ℝ E * volume K := by
      rw [ENNReal.mul_inv_cancel (by exact_mod_cast hr') (by simp), one_mul]

/-- **Surface area and inradius.** If a convex set `K` in an `n`-dimensional Euclidean space
contains a ball of radius `r`, then `r S(K) ≤ n V(K)`. -/
theorem ofReal_mul_surfaceArea_le_finrank_mul_volume (hK : Convex ℝ K) {c : E} {r : ℝ}
    (hr : 0 < r) (hB : ball c r ⊆ K) :
    ENNReal.ofReal r * surfaceArea K ≤ finrank ℝ E * volume K := by
  have h := ofReal_mul_surfaceArea_le_aux (hK.vadd (-c)) hr (by
    rw [← neg_add_cancel c, ← vadd_eq_add, ← Metric.vadd_ball]
    exact vadd_set_mono hB)
  rwa [surfaceArea_vadd, measure_vadd] at h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gauge function of a bounded intersection of half-spaces `⟪uᵢ, x⟫ ≤ r` with unit normals has
a gradient of norm `1 / r` at every point `x ≠ 0` where it is differentiable. -/
theorem exists_fderiv_gauge_setOf_inner_le {ι : Type*} [Finite ι] {u : ι → E} {r : ℝ} (hr : 0 < r)
    (hb : IsBounded {x | ∀ i, ⟪u i, x⟫ ≤ r}) {x : E} (hx : x ≠ 0)
    (hd : DifferentiableAt ℝ (gauge {x | ∀ i, ⟪u i, x⟫ ≤ r}) x) :
    ∃ i, ⟪u i, x⟫ = r * gauge {x | ∀ i, ⟪u i, x⟫ ≤ r} x ∧
      fderiv ℝ (gauge {x | ∀ i, ⟪u i, x⟫ ≤ r}) x = r⁻¹ • innerSL ℝ (u i) := by
  set K := {x | ∀ i, ⟪u i, x⟫ ≤ r}
  have ho : IsOpen {x | ∀ i, ⟪u i, x⟫ < r} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
  have h0 : K ∈ 𝓝 0 := mem_of_superset (ho.mem_nhds (by simp [hr])) fun x hx i ↦ (hx i).le
  have habs : Absorbent ℝ K := absorbent_nhds_zero h0
  have hK : Convex ℝ K := by
    simp only [K, ofPred_forall]
    exact convex_iInter fun i ↦ convex_halfSpace_le (innerₗ E (u i)).isLinear r
  have hle (i) (y : E) : ⟪u i, y⟫ ≤ r * gauge K y := by
    rw [← div_le_iff₀' hr]
    refine le_of_forall_gt fun a ha ↦ ?_
    obtain ⟨b, hb0, hba, z, hz, rfl⟩ := exists_lt_of_gauge_lt habs ha
    refine lt_of_le_of_lt ?_ hba
    change ⟪u i, b • z⟫ / r ≤ b
    rw [real_inner_smul_right, div_le_iff₀ hr]
    exact mul_le_mul_of_nonneg_left (hz i) hb0.le
  have hpos : 0 < gauge K x := (gauge_pos habs (NormedSpace.isVonNBounded_iff ℝ |>.2 hb)).2 hx
  obtain ⟨i, hi⟩ : ∃ i, ⟪u i, x⟫ = r * gauge K x := by
    by_contra! h
    have h1 : (gauge K x)⁻¹ • x ∈ interior K := interior_maximal
      (show {x | ∀ i, ⟪u i, x⟫ < r} ⊆ K from fun x hx i ↦ (hx i).le) ho fun i ↦ by
        rw [real_inner_smul_right, inv_mul_lt_iff₀ hpos, mul_comm]
        exact (hle i x).lt_of_ne (h i)
    rw [← gauge_lt_one_iff_mem_interior hK h0, gauge_smul_of_nonneg (inv_nonneg.2 hpos.le),
      smul_eq_mul, inv_mul_cancel₀ hpos.ne'] at h1
    exact lt_irrefl _ h1
  refine ⟨i, hi, ?_⟩
  have h1 : HasFDerivAt (fun y ↦ gauge K y - (r⁻¹ • innerSL ℝ (u i)) y)
      (fderiv ℝ (gauge K) x - r⁻¹ • innerSL ℝ (u i)) x :=
    hd.hasFDerivAt.sub (r⁻¹ • innerSL ℝ (u i)).hasFDerivAt
  have h2 (y) : (r⁻¹ • innerSL ℝ (u i)) y = ⟪u i, y⟫ / r := by
    simp [div_eq_inv_mul]
  refine sub_eq_zero.1 (IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall fun y ↦ ?_) h1)
  rw [h2, h2, hi, mul_div_cancel_left₀ _ hr.ne', sub_self, sub_nonneg, div_le_iff₀' hr]
  exact hle i y

/-- **Circumscribed polytopes.** If all facets of a polytope in an `n`-dimensional Euclidean space
touch a ball of radius `r`, then `r S(K) = n V(K)`. The polytope is given as a bounded intersection
of the half-spaces `⟪uᵢ, x - c⟫ ≤ r` with unit vectors `uᵢ`. -/
theorem ofReal_mul_surfaceArea_eq_finrank_mul_volume {ι : Type*} [Finite ι] {u : ι → E} {c : E}
    {r : ℝ} (hr : 0 < r) (hu : ∀ i, ‖u i‖ = 1) (hb : IsBounded {x | ∀ i, ⟪u i, x - c⟫ ≤ r}) :
    ENNReal.ofReal r * surfaceArea {x | ∀ i, ⟪u i, x - c⟫ ≤ r} =
      finrank ℝ E * volume {x | ∀ i, ⟪u i, x - c⟫ ≤ r} := by
  set K := {x | ∀ i, ⟪u i, x⟫ ≤ r} with hKdef
  have hc : {x | ∀ i, ⟪u i, x - c⟫ ≤ r} = c +ᵥ K := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    rfl
  rw [hc] at hb ⊢
  have hb' : IsBounded K := by simpa using hb.vadd (-c)
  rw [surfaceArea_vadd, measure_vadd]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [surfaceArea, finrank_zero_of_subsingleton]
  have hball : ball (0 : E) r ⊆ K := fun x hx i ↦ by
    have := real_inner_le_norm (u i) x
    rw [hu, one_mul] at this
    exact this.trans (mem_ball_zero_iff.1 hx).le
  have h0 : K ∈ 𝓝 0 := mem_of_superset (ball_mem_nhds 0 hr) hball
  have hK : Convex ℝ K := by
    simp only [K, ofPred_forall]
    exact convex_iInter fun i ↦ convex_halfSpace_le (innerₗ E (u i)).isLinear r
  obtain ⟨C, hC⟩ := hK.lipschitz_gauge h0
  have h2 : ∫⁻ x in K, ‖fderiv ℝ (gauge K) x‖ₑ = ENNReal.ofReal r⁻¹ * volume K := by
    rw [← setLIntegral_const]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hC.ae_differentiableAt (μ := volume),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : E))] with x hx hx0
    obtain ⟨i, -, hi⟩ := exists_fderiv_gauge_setOf_inner_le hr hb' hx0 hx
    rw [hi, ← ofReal_norm, norm_smul, innerSL_apply_norm, hu, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr)]
  rw [surfaceArea_eq_lintegral_fderiv_gauge hK h0, h2, mul_left_comm,
    ← mul_assoc (ENNReal.ofReal r), ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
    ENNReal.ofReal_one, one_mul]

/-- The unit cube is the intersection of the half-spaces `±(xᵢ - 1 / 2) ≤ 1 / 2`. -/
theorem unitCube_eq_setOf_inner_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      {x | ∀ p : ι × Bool, ⟪EuclideanSpace.single p.1 (if p.2 then 1 else -1),
        x - WithLp.toLp 2 fun _ ↦ 1 / 2⟫ ≤ (1 / 2 : ℝ)} := by
  ext x
  simp only [mem_ofPred_eq, Prod.forall, Bool.forall_bool, mem_Icc,
    EuclideanSpace.inner_single_left]
  refine forall_congr' fun i ↦ ?_
  simp only [ite_true, Bool.false_eq_true, ite_false, map_neg, map_one, PiLp.sub_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The unit cube has volume one. -/
theorem volume_unitCube (ι : Type*) [Fintype ι] :
    volume {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Icc (0 : ℝ) 1} = 1 := by
  have hm : MeasurableSet (univ.pi fun _ : ι ↦ Icc (0 : ℝ) 1) :=
    .univ_pi fun _ ↦ measurableSet_Icc
  have h := (PiLp.volume_preserving_ofLp ι).measure_preimage hm.nullMeasurableSet
  rw [volume_pi_pi] at h
  refine Eq.trans (congrArg volume ?_) (h.trans (by simp))
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]

theorem isBounded_unitCube (ι : Type*) [Fintype ι] :
    IsBounded {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  refine (PiLp.antilipschitzWith_ofLp 2 fun _ : ι ↦ ℝ).isBounded_preimage
    (isBounded_Icc (0 : ι → ℝ) 1) |>.subset fun x hx ↦ ?_
  exact ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩

/-- The vectors `± eᵢ` are unit vectors. -/
theorem norm_single_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι × Bool) :
    ‖(EuclideanSpace.single p.1 (if p.2 then 1 else -1) : EuclideanSpace ℝ ι)‖ = 1 := by
  split_ifs <;> simp

/-- **The surface area of the unit cube** in dimension `n` is `2 n`. -/
theorem surfaceArea_unitCube (ι : Type*) [Fintype ι] :
    surfaceArea {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Icc (0 : ℝ) 1} = 2 * Fintype.card ι := by
  classical
  have h1 := unitCube_eq_setOf_inner_le ι
  have hb := isBounded_unitCube ι
  rw [h1] at hb
  have h2 := ofReal_mul_surfaceArea_eq_finrank_mul_volume (one_half_pos (α := ℝ)) norm_single_ite hb
  rw [← h1, volume_unitCube, mul_one, finrank_euclideanSpace] at h2
  have h3 : 2 * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    norm_num
  rw [← h2, ← mul_assoc, h3, one_mul]

end TopComb.ConvexSurfaceArea
