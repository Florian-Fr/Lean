module

public import TopComb.PeriodicMetrics.AsymptoticVolume
public import TopComb.SystolicGeometry.LipschitzVolume
import TopComb.PeriodicMetrics.StableNorm
import TopComb.MetricVolume.AffineCube
import TopComb.MetricVolume.Besikovitch
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Lower bounds for the volume growth of periodic metrics

Let `d` be a length metric on a vector space `V` of dimension `n`, invariant under a lattice `L`,
and let `ν` be an invariant measure with a Lipschitz volume bound, for example the volume of a
periodic Riemannian metric. Let `D` be the unit ball of the stable norm of `d` and `F` a fundamental
domain of `L`.

* `two_pow_le_measureReal_mul_div_covolume`: `ν F * μ Q / covol L ≥ 2ⁿ` for every parallelepiped
  `Q` with centre `0` that contains `D`.
* `two_pow_mul_le_asymptoticVolume_mul`: `2ⁿ μ D ≤ Ω(d) μ Q`, where `Ω(d)` is the asymptotic volume.
* `two_div_pow_le_asymptoticVolume`: **`Ω(d) ≥ (2 / n)ⁿ`** (D. Burago, Y. Burago, S. Ivanov, *A
  Course in Metric Geometry*, 2001, Theorem 8.5.20).
* `div_pow_le_measureReal_of_le_stableNorm`: **the stable systolic inequality**. If all nonzero
  lattice vectors have stable norm at least `s`, then `ν F ≥ (s / n)ⁿ`.

The first statement follows from the Besikovitch inequality for the large multiples of `Q` and from
the theorem of D. Burago that `d` differs from the metric of the stable norm by a bounded amount.
The last one uses in addition the theorem of Minkowski on lattice points in convex bodies.
-/

@[expose] public section

open Filter Module Set Topology Metric TauCeti MeasureTheory Bornology
open TopComb.PeriodicMetrics TopComb.MetricVolume
open scoped Pointwise ENNReal NNReal unitInterval

namespace TopComb.SystolicGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **Auerbach bases** for a seminorm that vanishes only at `0`. -/
theorem exists_basis_seminorm_le_one [i : AddCommGroup V] [m : Module ℝ V]
    [fd : FiniteDimensional ℝ V] {N : Seminorm ℝ V} (hN : ∀ x, N x = 0 → x = 0) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, (∀ i, N (b i) ≤ 1) ∧ ∀ x i, |b.repr x i| ≤ N x := by
  let G : AddGroupNorm V := { N.toAddGroupSeminorm with eq_zero_of_map_eq_zero' := hN }
  let i₁ : NormedAddCommGroup V := G.toNormedAddCommGroup
  let i₂ : NormedSpace ℝ V := { m with norm_smul_le := fun a x ↦ (map_smul_eq_mul N a x).le }
  exact @exists_basis_norm_le_one V i₁ i₂ fd

omit [FiniteDimensional ℝ V] in
/-- If a parallelepiped, the image of `[-1, 1]ⁿ` under an affine map, contains the unit ball of a
norm, then the coordinates given by its linear part are bounded by the norm. So the parallelepiped
with the same linear part and with centre `0` contains the unit ball as well. -/
theorem abs_symm_apply_le_of_subset {N : Seminorm ℝ V} (hN : ∀ x, N x = 0 → x = 0) {n : ℕ}
    {T : (Fin n → ℝ) ≃L[ℝ] V} {c : V}
    (h : {v | N v ≤ 1} ⊆ (fun x ↦ c + T x) '' Icc (-1) 1) (v : V) (i : Fin n) :
    |T.symm v i| ≤ N v := by
  have key (w : V) (hw : N w ≤ 1) : |T.symm w i - T.symm c i| ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := h hw
    have : T.symm (c + T x) i - T.symm c i = x i := by simp
    rw [this]
    exact abs_le.2 ⟨hx.1 i, hx.2 i⟩
  have key' (w : V) (hw : N w ≤ 1) : |T.symm w i| ≤ 1 := by
    have h1 := abs_le.1 (key w hw)
    have h2 := abs_le.1 (key (-w) (by rwa [map_neg_eq_map]))
    rw [map_neg, Pi.neg_apply] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases (apply_nonneg N v).eq_or_lt with h0 | h0
  · rw [hN v h0.symm]
    simp
  · have h1 := key' ((N v)⁻¹ • v) (by
      rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_cancel₀ h0.ne'])
    rwa [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h0),
      inv_mul_le_iff₀ h0, mul_one] at h1

section Parallelepiped

variable [MeasurableSpace V] [BorelSpace V]

/-- For every norm there is a parallelepiped with centre `0`, the image of `[-1, 1]ⁿ` under a linear
isomorphism, that contains the unit ball and has at most `nⁿ` times its volume. -/
theorem exists_parallelepiped {N : Seminorm ℝ V} (hN : ∀ x, N x = 0 → x = 0) {n : ℕ}
    (hn : finrank ℝ V = n) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ T : (Fin n → ℝ) ≃L[ℝ] V, (∀ v i, |T.symm v i| ≤ N v) ∧
      μ.real (T '' Icc (-1) 1) ≤ (n : ℝ) ^ n * μ.real {v | N v ≤ 1} := by
  obtain ⟨b, hb, hb'⟩ : ∃ b : Basis (Fin n) ℝ V, (∀ i, N (b i) ≤ 1) ∧
      ∀ x i, |b.repr x i| ≤ N x :=
    hn ▸ exists_basis_seminorm_le_one hN
  let T : (Fin n → ℝ) ≃L[ℝ] V := b.equivFun.symm.toContinuousLinearEquiv
  refine ⟨T, hb', ?_⟩
  have h1 (a : Fin n → ℝ) (ha : a ∈ Icc (-1 : Fin n → ℝ) 1) : N (T a) ≤ n := by
    have : T a = ∑ i, a i • b i := b.equivFun_symm_apply a
    rw [this]
    calc N (∑ i, a i • b i) ≤ ∑ i, N (a i • b i) :=
          Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_smul_eq_mul]
          exact (mul_le_mul (abs_le.2 ⟨ha.1 i, ha.2 i⟩) (hb i) (apply_nonneg _ _)
            zero_le_one).trans_eq (one_mul 1)
      _ = n := by simp
  have hfin : μ {v | N v ≤ 1} ≠ ∞ := by
    have : {v | N v ≤ 1} ⊆ T '' Icc (-1) 1 := fun v hv ↦
      ⟨T.symm v, ⟨fun i ↦ (abs_le.1 ((hb' v i).trans hv)).1,
        fun i ↦ (abs_le.1 ((hb' v i).trans hv)).2⟩, T.apply_symm_apply v⟩
    exact ((measure_mono this).trans_lt (isCompact_Icc.image T.continuous).measure_lt_top).ne
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [show (n : ℝ) ^ n = 1 by simp [h0], one_mul]
    refine measureReal_mono ?_ hfin
    rintro _ ⟨a, ha, rfl⟩
    exact (h1 a ha).trans (by rw [h0]; simp)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast h0
    have h2 : T '' Icc (-1) 1 ⊆ (n : ℝ) • {v | N v ≤ 1} := by
      rintro _ ⟨a, ha, rfl⟩
      rw [mem_smul_set_iff_inv_smul_mem₀ hn'.ne', mem_ofPred_eq, map_smul_eq_mul, norm_inv,
        Real.norm_of_nonneg hn'.le, inv_mul_le_iff₀ hn', mul_one]
      exact h1 a ha
    have h3 : μ ((n : ℝ) • {v | N v ≤ 1}) =
        ENNReal.ofReal ((n : ℝ) ^ n) * μ {v | N v ≤ 1} := by
      rw [Measure.addHaar_smul, abs_of_pos (pow_pos hn' _), hn]
    calc μ.real (T '' Icc (-1) 1) ≤ μ.real ((n : ℝ) • {v | N v ≤ 1}) :=
          measureReal_mono h2 (by rw [h3]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      _ = _ := by
          rw [measureReal_def, h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            measureReal_def]

end Parallelepiped

section Counting

variable [DiscreteTopology L] [IsZLattice ℝ L] [MeasurableSpace V] [BorelSpace V] {ν : Measure V}
  [VAddInvariantMeasure L V ν] [IsFiniteMeasureOnCompacts ν] {F : Set V}

/-- **Measures of large parallelepipeds** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 8.5.21, first step): for an invariant measure `ν` and a parallelepiped
`Q = T ([-1, 1]ⁿ)` the measures of the interiors of the multiples `r Q` are asymptotic to
`rⁿ ν F μ Q / covol L`. -/
theorem tendsto_measureReal_smul_parallelepiped {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] V)
    (hF : IsAddFundamentalDomain L F ν) (hFb : IsBounded F) (μ : Measure V) [μ.IsAddHaarMeasure] :
    Tendsto (fun r : ℝ ↦ ν.real {y | ‖T.symm y‖ < r} / r ^ n) atTop
      (𝓝 (ν.real F * μ.real (T '' Icc (-1) 1) / ZLattice.covolume L μ)) := by
  have hn : finrank ℝ V = n := by
    rw [← T.toLinearEquiv.finrank_eq, finrank_fin_fun]
  let d : PeriodicMetric L := .ofHomeomorph T.toHomeomorph fun g _ x y ↦ by
    change dist (T.symm (x + g)) (T.symm (y + g)) = dist (T.symm x) (T.symm y)
    rw [map_add, map_add, dist_add_right]
  have hd (x y : V) : d.dist x y = ‖T.symm x - T.symm y‖ :=
    (PeriodicMetric.ofHomeomorph_dist _ _ x y).trans (dist_eq_norm _ _)
  have : IsLengthSpace d.Space := by
    have : IsGeodesicSpace d.Space := ⟨fun x y ↦ ?_⟩
    · infer_instance
    let e : d.Space ≃ᵢ (Fin n → ℝ) := PeriodicMetric.ofHomeomorphIsometryEquiv _ _
    obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment (e x) (e y)
    refine ⟨e.symm ∘ g, ?_⟩
    have := hg.comp_isometry e.symm.isometry
    rwa [e.symm_apply_apply, e.symm_apply_apply] at this
  let N : Seminorm ℝ V := (normSeminorm ℝ (Fin n → ℝ)).comp (T.symm : V →ₗ[ℝ] Fin n → ℝ)
  have hN (v : V) : N v = ‖T.symm v‖ := rfl
  have hst : N = d.stableNorm := by
    refine eq_stableNorm _ fun g ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    rw [PeriodicMetric.orbitSeminorm_toSpace, hd, zero_add, map_zero, zero_sub, norm_neg]
    change ‖T.symm (g : V)‖ = ‖T.symm (k • (g : V))‖ / k
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul, norm_smul, Real.norm_natCast,
      mul_div_cancel_left₀ _ hk']
  have h1 : {v | d.stableNorm v ≤ 1} = T '' Icc (-1) 1 := by
    rw [← hst]
    ext v
    rw [mem_ofPred_eq, hN]
    refine ⟨fun h ↦ ⟨T.symm v, ⟨fun i ↦ (abs_le.1 ((norm_le_pi_norm _ i).trans h)).1,
      fun i ↦ (abs_le.1 ((norm_le_pi_norm _ i).trans h)).2⟩, T.apply_symm_apply v⟩, ?_⟩
    rintro ⟨a, ha, rfl⟩
    rw [T.symm_apply_apply, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ abs_le.2 ⟨ha.1 i, ha.2 i⟩
  have h2 := d.tendsto_measureReal_ball_div_pow hF hFb μ 0
  rw [h1, hn] at h2
  refine h2.congr fun r ↦ ?_
  congr 3
  ext y
  rw [hd, map_zero, zero_sub, norm_neg]

variable (d : PeriodicMetric L) [IsLengthSpace d.Space]

/-- **The volume of a cell and parallelepipeds around the unit ball of the stable norm.** Let `d` be
a periodic length metric on an `n`-dimensional space, `ν` an invariant measure with a Lipschitz
volume bound for `d`, and `Q = T ([-1, 1]ⁿ)` a parallelepiped that contains the unit ball of the
stable norm. Then `ν F * μ Q / covol L ≥ 2ⁿ` for a bounded fundamental domain `F`. -/
theorem two_pow_le_measureReal_mul_div_covolume {n : ℕ}
    (hν : @HasLipschitzVolumeBound n V d.toMetricSpace.toPseudoEMetricSpace _ ν)
    (T : (Fin n → ℝ) ≃L[ℝ] V) (hT : ∀ v i, |T.symm v i| ≤ d.stableNorm v)
    (hF : IsAddFundamentalDomain L F ν) (hFb : IsBounded F) (μ : Measure V) [μ.IsAddHaarMeasure] :
    2 ^ n ≤ ν.real F * μ.real (T '' Icc (-1) 1) / ZLattice.covolume L μ := by
  obtain ⟨C, hC⟩ := d.exists_abs_dist_sub_stableNorm_le
  have key (r : ℝ) (hr : 0 ≤ r) (hrC : 0 ≤ 2 * r - C) :
      (2 * r - C) ^ n ≤ ν.real {y | ‖T.symm y‖ < r + 1} := by
    let h : (Fin n → I) → V := fun x ↦ T fun i ↦ r * (2 * (x i : ℝ) - 1)
    have hh : Continuous h := T.continuous.comp (by fun_prop)
    have hTh (x : Fin n → I) (i : Fin n) : T.symm (h x) i = r * (2 * (x i : ℝ) - 1) := by
      simp [h]
    have hface (i : Fin n) (x y : Fin n → I) (hx : x i = 0) (hy : y i = 1) :
        ENNReal.ofReal (2 * r - C) ≤ @edist _ d.toMetricSpace.toPseudoEMetricSpace.toEDist
          (h x) (h y) := by
      rw [show @edist _ d.toMetricSpace.toPseudoEMetricSpace.toEDist (h x) (h y) =
        ENNReal.ofReal (d.dist (h x) (h y)) from
          @edist_dist V d.toMetricSpace.toPseudoMetricSpace _ _]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (abs_le.1 (hC (h x) (h y))).1
      have h2 := hT (h x - h y) i
      rw [map_sub, Pi.sub_apply, hTh, hTh, hx, hy] at h2
      have h3 : |r * (2 * ((0 : I) : ℝ) - 1) - r * (2 * ((1 : I) : ℝ) - 1)| = 2 * r := by
        rw [show r * (2 * ((0 : I) : ℝ) - 1) - r * (2 * ((1 : I) : ℝ) - 1) = -(2 * r) by
          simp; ring, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    have hh' : @Continuous _ V _
        d.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        h := by rw [d.topology_eq]; exact hh
    obtain ⟨f, hf, hsub⟩ := @exists_lipschitzWith_one_Icc_subset n V d.toMetricSpace.toEMetricSpace
      h (fun _ ↦ ENNReal.ofReal (2 * r - C)) hh' hface
    have h1 := @HasLipschitzVolumeBound.volume_le_of_subset_image n V
      d.toMetricSpace.toPseudoEMetricSpace _ ν hν f hf (range h)
      (isCompact_range hh).measurableSet _ measurableSet_Icc hsub
    rw [volume_Icc_zero_toReal fun _ ↦ ENNReal.ofReal_ne_top, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow hrC] at h1
    have h2 : range h ⊆ {y | ‖T.symm y‖ < r + 1} := by
      rintro _ ⟨x, rfl⟩
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr).2 fun i ↦ ?_) (lt_add_one r)
      rw [hTh, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
      refine mul_le_of_le_one_right hr (abs_le.2 ⟨?_, ?_⟩) <;> linarith [(x i).2.1, (x i).2.2]
    have h3 : ν {y | ‖T.symm y‖ < r + 1} ≠ ∞ := by
      have : IsBounded {y | ‖T.symm y‖ < r + 1} := by
        have h4 : {y | ‖T.symm y‖ < r + 1} = T '' ball 0 (r + 1) := by
          ext y
          rw [T.image_eq_preimage_symm]
          simp
        rw [h4]
        exact (T : (Fin n → ℝ) →L[ℝ] V).lipschitzWith.isBounded_image isBounded_ball
      exact this.measure_lt_top.ne
    exact (ENNReal.ofReal_le_iff_le_toReal h3).1 (h1.trans (measure_mono h2))
  have hlim : Tendsto (fun r : ℝ ↦ (2 - (2 + C) / r) ^ n) atTop (𝓝 (2 ^ n)) := by
    have : Tendsto (fun r : ℝ ↦ 2 - (2 + C) / r) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at this
    exact this.pow n
  refine le_of_tendsto_of_tendsto hlim (tendsto_measureReal_smul_parallelepiped T hF hFb μ) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop 1, eventually_ge_atTop ((2 + C) / 2)]
    with r h0 h1 h2
  rw [le_div_iff₀ (pow_pos h0 n), ← mul_pow]
  have := key (r - 1) (by linarith) (by linarith)
  rw [sub_add_cancel] at this
  convert this using 2
  field_simp
  ring

/-- **Asymptotic volumes and parallelepipeds** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 8.5.21): if the parallelepiped `Q` with centre `0` contains the unit ball
`D` of the stable norm, then `2ⁿ μ D ≤ Ω(d) μ Q`. -/
theorem two_pow_mul_le_asymptoticVolume_mul {n : ℕ}
    (hν : @HasLipschitzVolumeBound n V d.toMetricSpace.toPseudoEMetricSpace _ ν)
    (T : (Fin n → ℝ) ≃L[ℝ] V) (hT : ∀ v i, |T.symm v i| ≤ d.stableNorm v)
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    2 ^ n * μ.real {v | d.stableNorm v ≤ 1} ≤
      d.asymptoticVolume ν * μ.real (T '' Icc (-1) 1) := by
  obtain ⟨F, hFb, -, hF⟩ := exists_isAddFundamentalDomain L ν
  rw [d.asymptoticVolume_eq hF hFb μ]
  calc 2 ^ n * μ.real {v | d.stableNorm v ≤ 1}
      ≤ ν.real F * μ.real (T '' Icc (-1) 1) / ZLattice.covolume L μ *
          μ.real {v | d.stableNorm v ≤ 1} := by
        gcongr
        exact two_pow_le_measureReal_mul_div_covolume d hν T hT hF hFb μ
    _ = _ := by ring

/-- **A lower bound for the asymptotic volume** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 8.5.20): the asymptotic volume of a periodic length metric on an
`n`-dimensional vector space is at least `(2 / n)ⁿ`, for every invariant measure with a Lipschitz
volume bound. -/
theorem two_div_pow_le_asymptoticVolume
    (hν : @HasLipschitzVolumeBound (finrank ℝ V) V d.toMetricSpace.toPseudoEMetricSpace _ ν) :
    (2 / finrank ℝ V : ℝ) ^ finrank ℝ V ≤ d.asymptoticVolume ν := by
  let μ : Measure V := Measure.addHaar
  obtain ⟨T, hT, hTμ⟩ := exists_parallelepiped
    (fun x ↦ d.eq_zero_of_stableNorm_eq_zero (v := x)) rfl μ
  have h1 := two_pow_mul_le_asymptoticVolume_mul d hν T hT μ
  have hD : 0 < μ.real {v | d.stableNorm v ≤ 1} :=
    measureReal_seminorm_le_one_pos (fun x ↦ d.eq_zero_of_stableNorm_eq_zero) μ
  set n := finrank ℝ V
  have hn : (0 : ℝ) < (n : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simp
    · positivity
  have h0 : 0 ≤ d.asymptoticVolume ν := by
    obtain ⟨F, hFb, -, hF⟩ := exists_isAddFundamentalDomain L ν
    rw [d.asymptoticVolume_eq hF hFb μ]
    have := (ZLattice.covolume_pos L μ).le
    positivity
  have h2 : 2 ^ n * μ.real {v | d.stableNorm v ≤ 1} ≤
      d.asymptoticVolume ν * (n : ℝ) ^ n * μ.real {v | d.stableNorm v ≤ 1} := by
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left hTμ h0)
  rw [div_pow, div_le_iff₀ hn]
  exact le_of_mul_le_mul_right h2 hD

/-- **The stable systolic inequality.** Let `d` be a length metric on an `n`-dimensional vector
space, invariant under a lattice `L`, and let `ν` be an invariant measure with a Lipschitz volume
bound. If the stable norm of every nonzero vector of `L` is at least `s ≥ 0`, then the measure of a
bounded fundamental domain, the volume of the torus, is at least `(s / n)ⁿ`. -/
theorem div_pow_le_measureReal_of_le_stableNorm
    (hν : @HasLipschitzVolumeBound (finrank ℝ V) V d.toMetricSpace.toPseudoEMetricSpace _ ν)
    (hF : IsAddFundamentalDomain L F ν) (hFb : IsBounded F) {s : ℝ} (hs : 0 ≤ s)
    (hsL : ∀ g ∈ L, g ≠ 0 → s ≤ d.stableNorm g) :
    (s / finrank ℝ V : ℝ) ^ finrank ℝ V ≤ ν.real F := by
  let μ : Measure V := Measure.addHaar
  obtain ⟨T, hT, hTμ⟩ := exists_parallelepiped
    (fun x ↦ d.eq_zero_of_stableNorm_eq_zero (v := x)) rfl μ
  have h1 := two_pow_le_measureReal_mul_div_covolume d hν T hT hF hFb μ
  have hcov := ZLattice.covolume_pos L μ
  have hD : 0 < μ.real {v | d.stableNorm v ≤ 1} :=
    measureReal_seminorm_le_one_pos (fun x ↦ d.eq_zero_of_stableNorm_eq_zero) μ
  set n := finrank ℝ V
  have hn : (0 : ℝ) < (n : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simp
    · positivity
  -- Minkowski's theorem
  have h2 : s ^ n * μ.real {v | d.stableNorm v ≤ 1} ≤ 2 ^ n * ZLattice.covolume L μ := by
    have hmin (t : ℝ) (ht : 0 ≤ t) (hts : t < s ∨ n = 0) :
        t ^ n * μ.real {v | d.stableNorm v ≤ 1} ≤ 2 ^ n * ZLattice.covolume L μ := by
      by_contra! hlt
      obtain ⟨F₀, hF₀b, -, hF₀⟩ := exists_isAddFundamentalDomain L μ
      rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF₀] at hlt
      have hvol : μ (t • {v | d.stableNorm v ≤ 1}) =
          ENNReal.ofReal (t ^ n) * μ {v | d.stableNorm v ≤ 1} := by
        rw [Measure.addHaar_smul, abs_of_nonneg (pow_nonneg ht _)]
      have hfin : μ {v | d.stableNorm v ≤ 1} ≠ ∞ := fun h ↦ by
        rw [measureReal_def, h] at hD
        exact lt_irrefl _ hD
      have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
      obtain ⟨g, hg0, hg⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
        (μ := μ) (F := F₀) (L := L.toAddSubgroup) (s := t • {v | d.stableNorm v ≤ 1}) hF₀
        (by
          rintro _ ⟨v, hv, rfl⟩
          exact ⟨-v, by simpa using hv, smul_neg t v⟩)
        (by
          have : Convex ℝ {v | d.stableNorm v ≤ 1} := by
            simpa [Seminorm.closedBall_zero_eq] using d.stableNorm.convex_closedBall 0 1
          exact this.smul t)
        (by
          rw [hvol, ← ENNReal.toReal_lt_toReal
            (ENNReal.mul_ne_top hF₀b.measure_lt_top.ne (by simp))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin), ENNReal.toReal_mul,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _), mul_comm]
          simpa [measureReal_def] using hlt)
      rcases hts with hts | hts
      swap
      · have : Subsingleton V := finrank_zero_iff.1 hts
        exact hg0 (Subtype.ext (Subsingleton.elim _ _))
      obtain ⟨v, hv, hvg⟩ := hg
      have h4 := hsL g g.2 fun h ↦ hg0 (Subtype.ext h)
      rw [← hvg] at h4
      change s ≤ d.stableNorm (t • v) at h4
      rw [map_smul_eq_mul, Real.norm_of_nonneg ht] at h4
      have h5 : t * d.stableNorm v ≤ t := mul_le_of_le_one_right ht hv
      linarith
    rcases hs.eq_or_lt with rfl | hs'
    · rcases Nat.eq_zero_or_pos n with h | h
      · exact hmin 0 le_rfl (.inr h)
      · rw [zero_pow h.ne', zero_mul]
        positivity
    · have hlim : Tendsto (fun t : ℝ ↦ t ^ n * μ.real {v | d.stableNorm v ≤ 1}) (𝓝[<] s)
          (𝓝 (s ^ n * μ.real {v | d.stableNorm v ≤ 1})) :=
        ((continuous_pow n).mul continuous_const).continuousWithinAt
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hs'] with t ht using hmin t ht.1.le (.inl ht.2)
  rw [div_pow, div_le_iff₀ hn]
  rw [le_div_iff₀ hcov] at h1
  have h3 : 2 ^ n * ZLattice.covolume L μ ≤
      ν.real F * (n : ℝ) ^ n * μ.real {v | d.stableNorm v ≤ 1} := by
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left hTμ measureReal_nonneg)
  exact le_of_mul_le_mul_right (h2.trans h3) hD

end Counting

end TopComb.SystolicGeometry
