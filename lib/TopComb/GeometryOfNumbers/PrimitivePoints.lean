module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

@[expose] public section

/-!
# The density of primitive integer points

An integer vector is primitive if the greatest common divisor of its coordinates is `1`. Let `U` be
a bounded measurable set in `ℝ ^ d` whose boundary has measure zero. The number of integer vectors
in `n U` is asymptotically `vol(U) n ^ d`, and for `d ≥ 2` the number of the primitive ones is
asymptotically `vol(U) n ^ d / ζ(d)`.

## Main results

* `GeometryOfNumbers.tendsto_ncard_div_pow`: all integer vectors.
* `GeometryOfNumbers.tendsto_ncard_ne_zero_div_pow`: the integer vectors different from `0`.
* `GeometryOfNumbers.tendsto_ncard_primitive_div_pow`: the primitive integer vectors.

The last result follows from Möbius inversion: the number of primitive vectors in `n U` is the sum
of `μ(k) A(n, k)`, where `A(n, k)` is the number of nonzero integer vectors `w` with `k w ∈ n U`.
For fixed `k` the quotient `A(n, k) / n ^ d` tends to `vol(U) / k ^ d`, and it is at most a constant
times `1 / k ^ d`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 2.2.
-/

noncomputable section

open Filter Metric Module MeasureTheory Set Bornology Fintype
open scoped Topology Pointwise ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [Fintype ι]

/-- The greatest common divisor of the coordinates of an integer vector. -/
def vecGcd (z : ι → ℤ) : ℕ := Finset.univ.gcd fun i => (z i).natAbs

theorem dvd_vecGcd_iff {z : ι → ℤ} {k : ℕ} : k ∣ vecGcd z ↔ ∀ i, (k : ℤ) ∣ z i := by
  simp [vecGcd, Finset.dvd_gcd_iff, Int.natCast_dvd]

theorem vecGcd_eq_zero_iff {z : ι → ℤ} : vecGcd z = 0 ↔ z = 0 := by
  simp [vecGcd, Finset.gcd_eq_zero_iff, funext_iff]

/-- A nonzero integer vector is a positive multiple of a primitive one. -/
theorem exists_eq_vecGcd_smul {z : ι → ℤ} (hz : z ≠ 0) :
    ∃ w : ι → ℤ, vecGcd w = 1 ∧ z = fun i => (vecGcd z : ℤ) * w i := by
  have hg : vecGcd z ≠ 0 := fun h => hz (vecGcd_eq_zero_iff.1 h)
  choose w hw using dvd_vecGcd_iff.1 (dvd_refl (vecGcd z))
  refine ⟨w, ?_, funext hw⟩
  have h1 : vecGcd z * vecGcd w ∣ vecGcd z := by
    rw [dvd_vecGcd_iff]
    intro i
    rw [hw i, Nat.cast_mul]
    exact mul_dvd_mul_left _ (dvd_vecGcd_iff.1 (dvd_refl (vecGcd w)) i)
  exact Nat.dvd_one.1 ((mul_dvd_mul_iff_left hg).1 (by rwa [mul_one]))

/-- The integer vectors `z` with `z / n ∈ U`. -/
def dilatePoints (U : Set (ι → ℝ)) (n : ℕ) : Set (ι → ℤ) :=
  {z | (n : ℝ)⁻¹ • (fun i => (z i : ℝ)) ∈ U}

omit [Fintype ι] in
theorem mem_dilatePoints {U : Set (ι → ℝ)} {n : ℕ} {z : ι → ℤ} :
    z ∈ dilatePoints U n ↔ (n : ℝ)⁻¹ • (fun i => (z i : ℝ)) ∈ U := Iff.rfl

/-- There are at most `(3 s) ^ d` nonzero integer vectors whose coordinates have absolute value at
most `s`. -/
theorem ncard_ne_zero_le {s : ℝ} (hs : 0 ≤ s) :
    {w : ι → ℤ | w ≠ 0 ∧ ∀ i, |(w i : ℝ)| ≤ s}.Finite ∧
      ({w : ι → ℤ | w ≠ 0 ∧ ∀ i, |(w i : ℝ)| ≤ s}.ncard : ℝ) ≤ (3 * s) ^ card ι := by
  classical
  have hsub : {w : ι → ℤ | w ≠ 0 ∧ ∀ i, |(w i : ℝ)| ≤ s} ⊆
      (Fintype.piFinset fun _ : ι => Finset.Icc (-(⌊s⌋₊ : ℤ)) ⌊s⌋₊ : Finset (ι → ℤ)) := by
    rintro w ⟨-, hw⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h : ((w i).natAbs : ℝ) ≤ s := by rw [Nat.cast_natAbs, Int.cast_abs]; exact hw i
    have h' := Nat.le_floor h
    omega
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rcases lt_or_ge s 1 with h1 | h1
  · have he : {w : ι → ℤ | w ≠ 0 ∧ ∀ i, |(w i : ℝ)| ≤ s} = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro w ⟨hw0, hw⟩
      refine hw0 (funext fun i => ?_)
      have h : |(w i : ℝ)| < 1 := (hw i).trans_lt h1
      have h' : |w i| < 1 := by exact_mod_cast h
      simpa using Int.abs_lt_one_iff.1 h'
    rw [he, ncard_empty, Nat.cast_zero]
    positivity
  · have h2 := ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
      at h2
    have h3 : ((⌊s⌋₊ : ℤ) + 1 - -(⌊s⌋₊ : ℤ)).toNat = 2 * ⌊s⌋₊ + 1 := by omega
    rw [h3] at h2
    calc (_ : ℝ) ≤ ((2 * ⌊s⌋₊ + 1) ^ card ι : ℕ) := by exact_mod_cast h2
      _ = (2 * (⌊s⌋₊ : ℝ) + 1) ^ card ι := by push_cast; ring
      _ ≤ (3 * s) ^ card ι := by
          have := Nat.floor_le hs
          gcongr
          linarith

/-- For a set in the cube of half-side `R` the vectors in `dilatePoints U n` have coordinates of
absolute value at most `n R`. -/
theorem abs_le_of_mem_dilatePoints {U : Set (ι → ℝ)} {R : ℝ} (hU : U ⊆ closedBall 0 R) {n : ℕ}
    (hn : 0 < n) {z : ι → ℤ} (hz : z ∈ dilatePoints U n) (i : ι) : |(z i : ℝ)| ≤ n * R := by
  have h1 := (norm_le_pi_norm _ i).trans (mem_closedBall_zero_iff.1 (hU hz))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rwa [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Real.norm_of_nonneg hn'.le,
    Real.norm_eq_abs, inv_mul_le_iff₀ hn'] at h1

theorem finite_dilatePoints {U : Set (ι → ℝ)} (hU : IsBounded U) {n : ℕ} (hn : 0 < n) :
    (dilatePoints U n).Finite := by
  classical
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  have h : dilatePoints U n ⊆
      insert 0 {w : ι → ℤ | w ≠ 0 ∧ ∀ i, |(w i : ℝ)| ≤ n * max R 0} := by
    intro z hz
    by_cases h0 : z = 0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, fun i => (abs_le_of_mem_dilatePoints hR hn hz i).trans ?_⟩
      gcongr
      exact le_max_left _ _
  exact ((ncard_ne_zero_le (by positivity)).1.insert 0).subset h

theorem sum_smul_basisFun (m : ι → ℤ) :
    ∑ i, m i • Pi.basisFun ℝ ι i = fun i => (m i : ℝ) := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The number of integer vectors in `n U` is asymptotically `vol(U) n ^ d`. -/
theorem tendsto_ncard_div_pow {U : Set (ι → ℝ)} (hU : IsBounded U) (hm : MeasurableSet U)
    (hf : volume (frontier U) = 0) :
    Tendsto (fun n : ℕ => ((dilatePoints U n).ncard : ℝ) / n ^ card ι) atTop
      (𝓝 (volume.real U)) := by
  refine (tendsto_card_div_pow_atTop_volume U hU hm hf).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  congr 2
  rw [Nat.card_coe_set_eq]
  have hinj : Function.Injective fun z : ι → ℤ => (n : ℝ)⁻¹ • (fun i => (z i : ℝ)) := by
    intro z w h
    have h' := smul_right_injective _ hn' h
    exact funext fun i => by exact_mod_cast congrFun h' i
  rw [← ncard_image_of_injective _ hinj]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
    refine ⟨m, ?_, ?_⟩
    · rw [mem_dilatePoints, ← sum_smul_basisFun]
      exact hx
    · change _ = (n : ℝ)⁻¹ • ∑ i, m i • Pi.basisFun ℝ ι i
      rw [sum_smul_basisFun]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨hm, fun i => (m i : ℝ), ?_, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨m, sum_smul_basisFun m⟩

/-- The number of nonzero integer vectors in `n U` is asymptotically `vol(U) n ^ d` for `d ≥ 1`. -/
theorem tendsto_ncard_ne_zero_div_pow [Nonempty ι] {U : Set (ι → ℝ)} (hU : IsBounded U)
    (hm : MeasurableSet U) (hf : volume (frontier U) = 0) :
    Tendsto (fun n : ℕ => ({z | z ≠ 0 ∧ z ∈ dilatePoints U n}.ncard : ℝ) / n ^ card ι) atTop
      (𝓝 (volume.real U)) := by
  have h1 := tendsto_ncard_div_pow hU hm hf
  have h2 : Tendsto (fun n : ℕ => ((dilatePoints U n).ncard : ℝ) / n ^ card ι -
      1 / (n : ℝ) ^ card ι) atTop (𝓝 (volume.real U)) := by
    have h : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ card ι) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop card_ne_zero).comp
        tendsto_natCast_atTop_atTop)
    simpa using h1.sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← sub_div]
    gcongr
    have hset : {z | z ≠ 0 ∧ z ∈ dilatePoints U n} = dilatePoints U n \ {0} := by
      ext z
      simp [and_comm]
    have h := le_ncard_sdiff ({0} : Set (ι → ℤ)) (dilatePoints U n)
    rw [ncard_singleton, ← hset] at h
    rw [sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.1 h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    gcongr
    · exact finite_dilatePoints hU hn
    · exact fun z hz => hz.2

/-- The series `∑ 1 / n ^ d` and `∑ μ(n) / n ^ d` are inverse to each other. -/
theorem tsum_moebius_mul_tsum {d : ℕ} (hd : 2 ≤ d) :
    (∑' k : ℕ, (μ k : ℝ) * (1 / (k : ℝ) ^ d)) * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ d = 1 := by
  have hs : 1 < (d : ℂ).re := by simpa using (by omega : 1 < d)
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
    zeta_nat_eq_tsum_of_gt_one (by omega : 1 < d)] at h1
  have hsum : Summable fun k : ℕ => 1 / (k : ℝ) ^ d :=
    Real.summable_one_div_nat_pow.2 (by omega)
  have h2 : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ d = ∑' k : ℕ, 1 / (k : ℝ) ^ d := by
    rw [hsum.tsum_eq_zero_add]
    simp [show d ≠ 0 by omega]
  have h3 : LSeries (fun n => ((μ n : ℤ) : ℂ)) d =
      ((∑' k : ℕ, (μ k : ℝ) * (1 / (k : ℝ) ^ d) : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [LSeries.term_of_ne_zero hk, Complex.cpow_natCast]
      push_cast
      ring
  rw [h2]
  have h4 : ((∑' k : ℕ, 1 / (k : ℝ) ^ d : ℝ) : ℂ) = ∑' k : ℕ, 1 / (k : ℂ) ^ d := by
    rw [Complex.ofReal_tsum]
    push_cast
    rfl
  rw [← h4, h3, mul_comm] at h1
  exact_mod_cast h1

/-- The value `ζ(d)` is at least `1`. -/
theorem one_le_tsum {d : ℕ} (hd : 2 ≤ d) : 1 ≤ ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ d := by
  have hsum : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ d := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < d))
    simpa using h
  have h := hsum.le_tsum 0 fun k _ => by positivity
  simpa using h

/-- **The density of the primitive vectors.** For `d ≥ 2` the number of primitive integer vectors in
`n U` is asymptotically `vol(U) n ^ d / ζ(d)`. -/
theorem tendsto_ncard_primitive_div_pow (hd : 2 ≤ card ι) {U : Set (ι → ℝ)} (hU : IsBounded U)
    (hm : MeasurableSet U) (hf : volume (frontier U) = 0) :
    Tendsto (fun n : ℕ => ({z | vecGcd z = 1 ∧ z ∈ dilatePoints U n}.ncard : ℝ) / n ^ card ι) atTop
      (𝓝 (volume.real U / ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ card ι)) := by
  classical
  have hne : Nonempty ι := card_pos_iff.1 (by omega)
  obtain ⟨R', hR'⟩ := hU.subset_closedBall 0
  set R := max R' 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : U ⊆ closedBall 0 R := hR'.trans (closedBall_subset_closedBall (le_max_left _ _))
  -- the nonzero vectors `w` with `k w / n ∈ U`
  let A : ℕ → ℕ → Set (ι → ℤ) := fun n k =>
    {w | w ≠ 0 ∧ w ∈ dilatePoints ((fun x : ι → ℝ => (k : ℝ) • x) ⁻¹' U) n}
  have hAcoord : ∀ n k, 0 < n → 0 < k → A n k ⊆
      {w | w ≠ 0 ∧ ∀ i, |(w i : ℝ)| ≤ n * R / k} := by
    rintro n k hn hk w ⟨h0, hw⟩
    refine ⟨h0, fun i => ?_⟩
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hw' : (fun i => (k : ℤ) * w i) ∈ dilatePoints U n := by
      rw [mem_dilatePoints, mem_preimage] at hw
      rw [mem_dilatePoints]
      convert hw using 1
      ext i
      simp
      ring
    have h := abs_le_of_mem_dilatePoints hR hn hw' i
    rw [le_div_iff₀ hk']
    simpa [abs_mul, abs_of_pos hk', mul_comm] using h
  -- limits of the numbers of these vectors
  have hlim : ∀ k : ℕ, Tendsto (fun n : ℕ => (μ k : ℝ) * (((A n k).ncard : ℝ) / n ^ card ι)) atTop
      (𝓝 (volume.real U * ((μ k : ℝ) * (1 / (k : ℝ) ^ card ι)))) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    let e : (ι → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.smulOfNeZero (k : ℝ) hk'.ne'
    have hpre : (fun x : ι → ℝ => (k : ℝ) • x) ⁻¹' U = (k : ℝ)⁻¹ • U :=
      preimage_smul₀ hk'.ne' U
    have hvol : volume.real ((fun x : ι → ℝ => (k : ℝ) • x) ⁻¹' U) =
        volume.real U * (1 / (k : ℝ) ^ card ι) := by
      rw [hpre, measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul, ← measureReal_def,
        ENNReal.toReal_ofReal (abs_nonneg _), finrank_fintype_fun_eq_card, abs_of_pos
        (by positivity), inv_pow, one_div, mul_comm]
    have h := tendsto_ncard_ne_zero_div_pow (U := (fun x : ι → ℝ => (k : ℝ) • x) ⁻¹' U)
      (hpre ▸ hU.smul₀ _) (hm.preimage (measurable_const_smul _)) (by
        have hfr : frontier ((fun x : ι → ℝ => (k : ℝ) • x) ⁻¹' U) =
            (fun x : ι → ℝ => (k : ℝ) • x) ⁻¹' frontier U := (e.preimage_frontier U).symm
        rw [hfr, preimage_smul₀ hk'.ne', Measure.addHaar_smul, hf, mul_zero])
    rw [hvol] at h
    have h' := h.const_mul (μ k : ℝ)
    rwa [show volume.real U * ((μ k : ℝ) * (1 / (k : ℝ) ^ card ι)) =
      (μ k : ℝ) * (volume.real U * (1 / (k : ℝ) ^ card ι)) by ring]
  -- domination
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ‖(μ k : ℝ) * (((A n k).ncard : ℝ) / n ^ card ι)‖ ≤
      (3 * R) ^ card ι * (1 / (k : ℝ) ^ card ι) := by
    filter_upwards [eventually_gt_atTop 0] with n hn k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [card_ne_zero]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 ≤ n * R / k := by positivity
    obtain ⟨h1, h2⟩ := ncard_ne_zero_le (ι := ι) hs
    have h3 : ((A n k).ncard : ℝ) ≤ (3 * (n * R / k)) ^ card ι :=
      (by exact_mod_cast ncard_le_ncard (hAcoord n k hn hk) h1 : ((A n k).ncard : ℝ) ≤ _).trans h2
    have hμ : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 1 * ((3 * (n * R / k)) ^ card ι / n ^ card ι) := by gcongr
      _ = _ := by
        rw [one_mul, ← div_pow, one_div, ← inv_pow, ← mul_pow]
        congr 1
        field_simp
  have hsum : Summable fun k : ℕ => (3 * R) ^ card ι * (1 / (k : ℝ) ^ card ι) :=
    (Real.summable_one_div_nat_pow.2 (by omega)).mul_left _
  have hT := tendsto_tsum_of_dominated_convergence hsum hlim hdom
  have hζ : 0 < ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ card ι := one_pos.trans_le (one_le_tsum hd)
  have hval : ∑' k : ℕ, volume.real U * ((μ k : ℝ) * (1 / (k : ℝ) ^ card ι)) =
      volume.real U / ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ card ι := by
    rw [tsum_mul_left, div_eq_mul_inv, eq_inv_of_mul_eq_one_left (tsum_moebius_mul_tsum hd)]
  rw [hval] at hT
  -- Möbius inversion
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfin : {z | z ≠ 0 ∧ z ∈ dilatePoints U n}.Finite :=
    (finite_dilatePoints hU hn).subset fun z hz => hz.2
  set T := hfin.toFinset with hTdef
  have hTmem : ∀ z, z ∈ T ↔ z ≠ 0 ∧ z ∈ dilatePoints U n := fun z => hfin.mem_toFinset
  have hAcard : ∀ k, 0 < k → (A n k).ncard = (T.filter fun z => k ∣ vecGcd z).card := by
    intro k hk
    have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have hinj : Function.Injective fun (w : ι → ℤ) (i : ι) => (k : ℤ) * w i := fun w w' h =>
      funext fun i => mul_left_cancel₀ hkz (congrFun h i)
    rw [← ncard_image_of_injective _ hinj, ← ncard_coe_finset]
    congr 1
    ext z
    rw [Finset.mem_coe, Finset.mem_filter, hTmem, dvd_vecGcd_iff]
    have hmem : ∀ w : ι → ℤ, w ∈ dilatePoints ((fun x : ι → ℝ => (k : ℝ) • x) ⁻¹' U) n ↔
        (fun i => (k : ℤ) * w i) ∈ dilatePoints U n := fun w => by
      rw [mem_dilatePoints, mem_dilatePoints, mem_preimage]
      refine iff_of_eq (congrArg (· ∈ U) (funext fun i => ?_))
      simp
      ring
    constructor
    · rintro ⟨w, ⟨hw0, hw⟩, rfl⟩
      refine ⟨⟨fun h => hw0 (hinj (h.trans (by ext; simp))), (hmem w).1 hw⟩,
        fun i => dvd_mul_right _ _⟩
    · rintro ⟨⟨hz0, hz⟩, hk⟩
      choose w hw using hk
      obtain rfl : z = fun i => (k : ℤ) * w i := funext hw
      refine ⟨w, ⟨fun h => hz0 (by simp [h]; rfl), (hmem w).2 hz⟩, rfl⟩
  have hzero : ∀ k ∉ T.biUnion fun z => (vecGcd z).divisors,
      (μ k : ℝ) * (((A n k).ncard : ℝ) / n ^ card ι) = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    rw [hAcard k hk0, Finset.card_eq_zero.2, Nat.cast_zero, zero_div, mul_zero]
    refine Finset.filter_eq_empty_iff.2 fun z hz hdvd => hk ?_
    refine Finset.mem_biUnion.2 ⟨z, hz, Nat.mem_divisors.2 ⟨hdvd, fun h => ?_⟩⟩
    exact ((hTmem z).1 hz).1 (vecGcd_eq_zero_iff.1 h)
  rw [tsum_eq_sum hzero]
  simp only [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  have hprim : ({z | vecGcd z = 1 ∧ z ∈ dilatePoints U n}.ncard : ℝ) =
      ∑ z ∈ T, if vecGcd z = 1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    congr 2
    ext z
    rw [Finset.mem_coe, Finset.mem_filter, hTmem]
    refine ⟨fun h => ⟨⟨fun h0 => ?_, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    have := vecGcd_eq_zero_iff.2 h0
    simp [h.1] at this
  have hmoeb : ∀ z ∈ T, (if vecGcd z = 1 then (1 : ℝ) else 0) =
      ∑ k ∈ (vecGcd z).divisors, (μ k : ℝ) := by
    intro z _
    have h := congrArg (fun f : ArithmeticFunction ℤ => f (vecGcd z))
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact_mod_cast h.symm
  rw [hprim, Finset.sum_congr rfl hmoeb]
  have hexp : ∀ k ∈ T.biUnion fun z => (vecGcd z).divisors, (μ k : ℝ) * ((A n k).ncard : ℝ) =
      ∑ z ∈ T, if k ∣ vecGcd z then (μ k : ℝ) else 0 := by
    intro k hk
    obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.1 hk
    rw [hAcard k (Nat.pos_of_mem_divisors hz), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  rw [Finset.mem_filter]
  refine ⟨fun h => Nat.mem_divisors.2 ⟨h.2, fun h0 => ?_⟩, fun h =>
    ⟨Finset.mem_biUnion.2 ⟨z, hz, h⟩, Nat.dvd_of_mem_divisors h⟩⟩
  exact ((hTmem z).1 hz).1 (vecGcd_eq_zero_iff.1 h0)

end TopComb.GeometryOfNumbers
