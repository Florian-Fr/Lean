module

public import TopComb.PeriodicMetrics.PeriodicMetric
public import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# The asymptotic volume of a periodic metric

Let `d` be a periodic length metric for a lattice `L` in a real vector space `V` of dimension `n`,
and let `ν` be a measure on `V` that is invariant under `L` and finite on compact sets, for example
the Riemannian volume if `d` is Riemannian. The **asymptotic volume** of `d` for the measure `ν` is
the limit of `ν (B x r) / r ^ n` for `r → ∞`, where `B x r` is the ball of the metric `d`.

The limit exists, it does not depend on `x`, and it is equal to `ν F * μ D / covolume L μ`, where
`F` is a bounded fundamental domain of `L`, `D` is the unit ball of the stable norm, and `μ` is any
Haar measure on `V` (`tendsto_measureReal_ball_div_pow`). For `L = ℤⁿ` in `ℝⁿ` the set `F` can be
the cube `[0, 1)ⁿ`, and then the limit is `ν F * μ D` for the Lebesgue measure `μ`.

The proof counts the translates of `F` that meet a ball or are contained in it. As `d` differs from
its stable norm by a bounded function, the volume of `B x r` is between `Ω * (r - K) ^ n` and
`Ω * (r + K) ^ n`, for a constant `K` (`exists_measureReal_ball_bounds`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 8.5.17 and
  Proposition 8.5.18
-/

@[expose] public section

open Filter Module Set Topology Metric TauCeti MeasureTheory Bornology
open scoped Pointwise

namespace TopComb.PeriodicMetrics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V}

/-! ### Counting cells -/

section Count

/-- The number of points `g` of a lattice with `N g ≤ r`. -/
private noncomputable def count (L : Submodule ℤ V) (N : Seminorm ℝ V) (r : ℝ) : ℕ :=
  {g : L | N g ≤ r}.ncard

private theorem finite_count [DiscreteTopology L] {N : Seminorm ℝ V} (hN : ∀ x, N x = 0 → x = 0)
    (r : ℝ) : {g : L | N g ≤ r}.Finite := by
  obtain ⟨a, ha, h⟩ := exists_mul_norm_le hN
  refine (finite_norm_le (r / a)).subset fun g hg ↦ ?_
  change ‖(g : V)‖ ≤ r / a
  rw [le_div_iff₀' ha]
  exact (h g).trans hg

variable [MeasurableSpace V] [BorelSpace V]

/-- Comparison of the volume of a set with the number of cells. -/
private theorem count_mul_le_and_le [DiscreteTopology L] {N : Seminorm ℝ V}
    (hN : ∀ x, N x = 0 → x = 0) {ν : Measure V} [VAddInvariantMeasure L V ν] {F S : Set V}
    (hF : IsAddFundamentalDomain L F ν) (hFin : ν F ≠ ⊤) {c ρ R : ℝ} (hc : ∀ x ∈ F, N x ≤ c)
    (hρ : {y | N y ≤ ρ} ⊆ S) (hR : S ⊆ {y | N y ≤ R}) :
    count L N (ρ - c) * ν.real F ≤ ν.real S ∧ ν.real S ≤ count L N (R + c) * ν.real F := by
  have hfin (r : ℝ) := finite_count (L := L) hN r
  have hcell (r : ℝ) : ν (⋃ g ∈ (hfin r).toFinset, g +ᵥ F) = count L N r * ν F := by
    rw [measure_biUnion_finset₀ (fun g _ g' _ h ↦ hF.aedisjoint h)
      fun g _ ↦ hF.nullMeasurableSet_vadd g]
    simp only [measure_vadd, Finset.sum_const, nsmul_eq_mul, count,
      ncard_eq_toFinset_card _ (hfin r)]
  have hup : ν S ≤ count L N (R + c) * ν F := by
    rw [← hcell]
    refine measure_mono_ae ?_
    filter_upwards [hF.ae_covers] with y ⟨g, hg⟩ hy
    refine mem_iUnion₂.2 ⟨-g, ?_, mem_vadd_set_iff_neg_vadd_mem.2 (by rwa [neg_neg])⟩
    rw [Finite.mem_toFinset]
    have h1 : N ((-g : L) : V) ≤ N y + N (g +ᵥ y) := by
      have : ((-g : L) : V) = y - (g +ᵥ y) := by
        change -(g : V) = y - (g + y)
        abel
      rw [this]
      exact map_sub_le_add N _ _
    exact h1.trans (add_le_add (hR hy) (hc _ hg))
  have hlow : count L N (ρ - c) * ν F ≤ ν S := by
    rw [← hcell]
    refine measure_mono (iUnion₂_subset fun g hg ↦ ?_)
    rintro _ ⟨y, hy, rfl⟩
    rw [Finite.mem_toFinset] at hg
    refine hρ ?_
    have h1 : N ((g : V) + y) ≤ N g + N y := map_add_le_add N _ _
    have h2 : N g ≤ ρ - c := hg
    exact h1.trans (by linarith [hc y hy])
  have htop : (count L N (R + c) : ENNReal) * ν F ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFin
  have hS : ν S ≠ ⊤ := ne_top_of_le_ne_top htop hup
  constructor
  · have := ENNReal.toReal_mono hS hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  · have := ENNReal.toReal_mono htop hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this

/-- The volume of a ball of a seminorm. -/
private theorem measureReal_seminorm_le (N : Seminorm ℝ V) (μ : Measure V) [μ.IsAddHaarMeasure]
    {r : ℝ} (hr : 0 < r) :
    μ.real {y | N y ≤ r} = r ^ finrank ℝ V * μ.real {y | N y ≤ 1} := by
  have h : {y | N y ≤ r} = r • {y | N y ≤ 1} := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_ofPred_eq, mem_ofPred_eq, map_smul_eq_mul,
      norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
  rw [h, measureReal_def, Measure.addHaar_smul, abs_of_pos (pow_pos hr _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos hr _).le, measureReal_def]

/-- The number of lattice points in the ball of radius `r` of a norm is asymptotic to the volume of
the ball, with an error of the order of the boundary. -/
private theorem exists_count_bounds [DiscreteTopology L] [IsZLattice ℝ L] {N : Seminorm ℝ V}
    (hN : ∀ x, N x = 0 → x = 0) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r, c < r →
      μ.real {y | N y ≤ 1} / ZLattice.covolume L μ * (r - c) ^ finrank ℝ V ≤ count L N r ∧
      count L N r ≤ μ.real {y | N y ≤ 1} / ZLattice.covolume L μ * (r + c) ^ finrank ℝ V := by
  have : VAddInvariantMeasure L V μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup V μ)
  let b := Module.Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
  have hF : IsAddFundamentalDomain L F μ := ZLattice.isAddFundamentalDomain b μ
  have hcov : ZLattice.covolume L μ = μ.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain L μ hF
  have hpos : 0 < ZLattice.covolume L μ := ZLattice.covolume_pos L μ
  have hFb : IsBounded F := ZSpan.fundamentalDomain_isBounded _
  obtain ⟨K, hK, hKN⟩ := exists_seminorm_le_mul_norm N
  obtain ⟨M, hM⟩ := hFb.exists_norm_le
  have hc : ∀ x ∈ F, N x ≤ K * |M| := fun x hx ↦
    (hKN x).trans (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_abs_self M)) hK.le)
  set c := K * |M|
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c, hc0, fun r hr ↦ ⟨?_, ?_⟩⟩
  · have h := (count_mul_le_and_le (L := L) hN hF hFb.measure_lt_top.ne hc (ρ := r - c) (R := r - c)
      Subset.rfl Subset.rfl).2
    rw [measureReal_seminorm_le N μ (sub_pos.2 hr), sub_add_cancel, ← hcov] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (μ.real _)]
    exact h
  · have h := (count_mul_le_and_le (L := L) hN hF hFb.measure_lt_top.ne hc (ρ := r + c) (R := r + c)
      Subset.rfl Subset.rfl).1
    rw [measureReal_seminorm_le N μ (by linarith), add_sub_cancel_right, ← hcov] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm (μ.real _)]
    exact h

end Count

/-! ### Volumes of balls -/

namespace PeriodicMetric

variable [MeasurableSpace V] [BorelSpace V] (d : PeriodicMetric L)

/-- The **asymptotic volume** of a periodic metric `d` on a vector space of dimension `n`, for a
measure `ν`: the limit of `ν (B r) / r ^ n` for `r → ∞`, where `B r` is the ball of radius `r` about
the origin for the metric `d`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Definition 8.5.17.) For the existence of the limit see `tendsto_asymptoticVolume`. -/
noncomputable def asymptoticVolume (ν : Measure V) : ℝ :=
  limUnder atTop fun r : ℝ ↦ ν.real {y | d.dist 0 y < r} / r ^ finrank ℝ V

variable [DiscreteTopology L] [IsZLattice ℝ L] [IsLengthSpace d.Space] {ν : Measure V}
  [VAddInvariantMeasure L V ν] [IsFiniteMeasureOnCompacts ν] {F : Set V}

/-- Bounds for the volumes of balls of a periodic length metric: with
`Ω = ν F * μ D / covolume L μ` the volume of the ball of radius `r` is between `Ω * (r - K) ^ n` and
`Ω * (r + K) ^ n`. -/
theorem exists_measureReal_ball_bounds (hF : IsAddFundamentalDomain L F ν) (hFb : IsBounded F)
    (μ : Measure V) [μ.IsAddHaarMeasure] (x : V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r, K < r →
      ν.real F * μ.real {v | d.stableNorm v ≤ 1} / ZLattice.covolume L μ * (r - K) ^ finrank ℝ V ≤
        ν.real {y | d.dist x y < r} ∧
      ν.real {y | d.dist x y < r} ≤
        ν.real F * μ.real {v | d.stableNorm v ≤ 1} / ZLattice.covolume L μ *
          (r + K) ^ finrank ℝ V := by
  have hN : ∀ v, d.stableNorm v = 0 → v = 0 := fun v ↦ d.eq_zero_of_stableNorm_eq_zero
  obtain ⟨c, hc0, hc⟩ := exists_count_bounds (L := L) hN μ
  obtain ⟨C, hC⟩ := d.exists_abs_dist_sub_stableNorm_le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  obtain ⟨K, hK, hKN⟩ := exists_seminorm_le_mul_norm d.stableNorm
  obtain ⟨M, hM⟩ := hFb.exists_norm_le
  have hcF : ∀ y ∈ F, d.stableNorm y ≤ K * |M| := fun y hy ↦
    (hKN y).trans (mul_le_mul_of_nonneg_left ((hM y hy).trans (le_abs_self M)) hK.le)
  set c' := K * |M|
  have hc' : 0 ≤ c' := by positivity
  set A := C + d.stableNorm x + 1 with hA
  have hx0 : 0 ≤ d.stableNorm x := apply_nonneg _ x
  have hdist (y : V) : |d.dist x y - d.stableNorm y| ≤ C + d.stableNorm x := by
    have h1 := abs_le.1 (hC x y)
    have h2 := map_sub_le_add d.stableNorm x y
    have h3 := map_sub_le_add d.stableNorm x (x - y)
    rw [sub_sub_cancel] at h3
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hνF : 0 ≤ ν.real F := measureReal_nonneg
  refine ⟨A + c' + c, by positivity, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := count_mul_le_and_le (L := L) hN hF hFb.measure_lt_top.ne hcF
    (S := {y | d.dist x y < r}) (ρ := r - A) (R := r + A)
    (fun y hy ↦ by
      have := (abs_le.1 (hdist y)).2
      have hy' : d.stableNorm y ≤ r - A := hy
      change d.dist x y < r
      linarith)
    (fun y hy ↦ by
      have := (abs_le.1 (hdist y)).1
      have hy' : d.dist x y < r := hy
      change d.stableNorm y ≤ r + A
      linarith)
  constructor
  · refine le_trans ?_ h1
    have h3 := mul_le_mul_of_nonneg_right (hc (r - A - c') (by linarith)).1 hνF
    refine le_trans (le_of_eq ?_) h3
    ring
  · refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_right (hc (r + A + c') (by linarith)).2 hνF
    refine h3.trans (le_of_eq ?_)
    ring

/-- **The asymptotic volume of a periodic length metric.** Let `ν` be a measure on `V` that is
invariant under the lattice `L` and finite on compact sets, `F` a bounded fundamental domain of `L`,
and `D` the unit ball of the stable norm of `d`. For every `x` the volume of the ball of radius `r`
about `x` for the metric `d`, divided by `r ^ n`, tends to `ν F * μ D / covolume L μ` for `r → ∞`.
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 8.5.18.) -/
theorem tendsto_measureReal_ball_div_pow (hF : IsAddFundamentalDomain L F ν) (hFb : IsBounded F)
    (μ : Measure V) [μ.IsAddHaarMeasure] (x : V) :
    Tendsto (fun r : ℝ ↦ ν.real {y | d.dist x y < r} / r ^ finrank ℝ V) atTop
      (𝓝 (ν.real F * μ.real {v | d.stableNorm v ≤ 1} / ZLattice.covolume L μ)) := by
  obtain ⟨K, hK, h⟩ := d.exists_measureReal_ball_bounds hF hFb μ x
  set Ω := ν.real F * μ.real {v | d.stableNorm v ≤ 1} / ZLattice.covolume L μ
  have hlim (k : ℝ) : Tendsto (fun r : ℝ ↦ Ω * ((r + k) / r) ^ finrank ℝ V) atTop (𝓝 Ω) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 + k / r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := k)).div_atTop tendsto_id)
    have h2 := (h1.pow (finrank ℝ V)).const_mul Ω
    rw [one_pow, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [add_div, div_self hr.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-K)) (hlim K) ?_ ?_
  · filter_upwards [eventually_gt_atTop K] with r hr
    rw [div_pow, ← mul_div_assoc, ← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right (h r hr).1 (pow_nonneg (hK.trans hr.le) _)
  · filter_upwards [eventually_gt_atTop K] with r hr
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h r hr).2 (pow_nonneg (hK.trans hr.le) _)

/-- The value of the asymptotic volume. -/
theorem asymptoticVolume_eq (hF : IsAddFundamentalDomain L F ν) (hFb : IsBounded F) (μ : Measure V)
    [μ.IsAddHaarMeasure] : d.asymptoticVolume ν =
      ν.real F * μ.real {v | d.stableNorm v ≤ 1} / ZLattice.covolume L μ :=
  (d.tendsto_measureReal_ball_div_pow hF hFb μ 0).limUnder_eq

/-- The fundamental domain of a basis of the lattice is a fundamental domain for every measure. -/
theorem _root_.TopComb.PeriodicMetrics.exists_isAddFundamentalDomain (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (ν : Measure V) :
    ∃ F : Set V, IsBounded F ∧ MeasurableSet F ∧ IsAddFundamentalDomain L F ν :=
  let b := Module.Free.chooseBasis ℤ L
  ⟨_, ZSpan.fundamentalDomain_isBounded _, ZSpan.fundamentalDomain_measurableSet _,
    ZLattice.isAddFundamentalDomain b ν⟩

/-- **The volumes of balls about every point, divided by `r ^ n`, tend to the asymptotic volume.**
-/
theorem tendsto_asymptoticVolume (x : V) :
    Tendsto (fun r : ℝ ↦ ν.real {y | d.dist x y < r} / r ^ finrank ℝ V) atTop
      (𝓝 (d.asymptoticVolume ν)) := by
  obtain ⟨F, hFb, -, hF⟩ := exists_isAddFundamentalDomain L ν
  rw [d.asymptoticVolume_eq hF hFb Measure.addHaar]
  exact d.tendsto_measureReal_ball_div_pow hF hFb _ x

omit [BorelSpace V] in
/-- The unit ball of a norm has positive finite volume. -/
theorem _root_.TopComb.PeriodicMetrics.measureReal_seminorm_le_one_pos {N : Seminorm ℝ V}
    (hN : ∀ x, N x = 0 → x = 0) (μ : Measure V) [μ.IsAddHaarMeasure] :
    0 < μ.real {v | N v ≤ 1} := by
  obtain ⟨a, ha, h⟩ := exists_mul_norm_le hN
  refine ENNReal.toReal_pos ?_ ?_
  · refine (lt_of_lt_of_le ?_ (measure_mono (s := {v | N v < 1}) fun v (hv : N v < 1) ↦ hv.le)).ne'
    exact (isOpen_lt (continuous_seminorm N) continuous_const).measure_pos μ ⟨0, by simp⟩
  · refine (IsBounded.measure_lt_top ?_).ne
    refine isBounded_iff_forall_norm_le.2 ⟨a⁻¹, fun v hv ↦ ?_⟩
    rw [← one_div, le_div_iff₀' ha]
    exact (h v).trans hv

/-- The asymptotic volume is positive if a bounded fundamental domain has positive volume. -/
theorem asymptoticVolume_pos (hF : IsAddFundamentalDomain L F ν) (hFb : IsBounded F)
    (h0 : ν F ≠ 0) : 0 < d.asymptoticVolume ν := by
  rw [d.asymptoticVolume_eq hF hFb Measure.addHaar]
  have h1 : 0 < ν.real F := ENNReal.toReal_pos h0 hFb.measure_lt_top.ne
  have h2 := measureReal_seminorm_le_one_pos (fun v ↦ d.eq_zero_of_stableNorm_eq_zero (v := v))
    (Measure.addHaar (G := V))
  have h3 := ZLattice.covolume_pos L (Measure.addHaar (G := V))
  positivity

end PeriodicMetric

end TopComb.PeriodicMetrics
