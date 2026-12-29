module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# The part of a convex body on one side of a hyperplane near the centre of gravity

Let `K` be a convex body of dimension `n` and `φ` a linear form whose values on `K` fill the
interval `[-1, 1]`. If the centre of gravity `c` of `K` has `φ c ≥ -1 / (n + 1)`, then the
half-space `{0 ≤ φ}` contains at least the part `(1 - 1 / n)ⁿ⁻¹ / 2` of the volume of `K`, and this
is at least `1 / (2e)`.

* `TopComb.concaveOn_volume_pi_halfspace_rpow`: the `n`-th root of the volume of `K ∩ {t ≤ φ}` is a
  concave function of `t`.
* `TopComb.half_mul_pow_le_of_integral`: the inequality for the function
  `G t = vol (K ∩ {t ≤ φ}) / vol K`.
* `TopComb.half_mul_pow_mul_volume_pi_le`: the inequality for convex bodies.

The proof of J. Kahn and N. Linial compares `K` with a double cone. Here the comparison is made for
the function `G` and not for the slices. The mean of `φ + 1` is the integral of `G` over `[-1, 1]`.
Since the `n`-th root of `G` is concave, `G t ≤ G 0 (1 - v t)ⁿ` for some `0 ≤ v ≤ 1`, which
corresponds to a cone with the apex in `{φ = 1 / v}`. Since the `n`-th root of `1 - G` is concave,
`1 - G t ≥ (1 - G (-d)) ((1 + t) / (1 - d))ⁿ` for `-1 ≤ t ≤ -d`, which corresponds to a cone with
the apex in `{φ = -1}`. With `d = 1 / ((n - 1) v)` the integral of these bounds gives the result.

## References

* J. Kahn, N. Linial, *Balancing extensions via Brunn–Minkowski*, Combinatorica 11 (1991), 363–368.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3.
-/

@[expose] public section

open MeasureTheory Module Set

open scoped Pointwise

namespace TopComb

/-! ### The inequality for functions -/

/-- A concave function on `[-1, 1]` has a supporting line at `0`. -/
private theorem exists_le_sub_mul {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc (-1) 1) g) :
    ∃ s, ∀ t ∈ Icc (-1 : ℝ) 1, g t ≤ g 0 - s * t := by
  have h0 : (0 : ℝ) ∈ interior (Icc (-1 : ℝ) 1) := by
    rw [interior_Icc]
    norm_num
  have h0' := interior_subset h0
  have hf := hg.neg
  refine ⟨derivWithin (-g) (Ioi 0) 0, fun t ht => ?_⟩
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 := (hf.slope_le_leftDeriv_of_mem_interior ht h0 h).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior h0)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
    simp only [Pi.neg_apply] at h1
    linarith
  · simp
  · have h1 := hf.rightDeriv_le_slope_of_mem_interior h0 ht h
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    simp only [Pi.neg_apply] at h1
    linarith

/-- Let `G` be a decreasing function with values in `[0, 1]` on `[-1, 1]` and `G (-1) = 1` such that
the `n`-th roots of `G` and `1 - G` are concave on `[-1, 1]`, where `n ≥ 1`. If the integral of `G`
over `[-1, 1]` is at least `n / (n + 1)`, then `G 0 ≥ (1 - 1 / n)ⁿ⁻¹ / 2`. -/
theorem half_mul_pow_le_of_integral {n : ℕ} (hn : n ≠ 0) {G : ℝ → ℝ} (hG : Antitone G)
    (h0 : ∀ t, 0 ≤ G t) (h1 : G (-1) = 1)
    (hc : ConcaveOn ℝ (Icc (-1) 1) fun t => G t ^ (n : ℝ)⁻¹)
    (hd : ConcaveOn ℝ (Icc (-1) 1) fun t => (1 - G t) ^ (n : ℝ)⁻¹)
    (hi : (n : ℝ) / (n + 1) ≤ ∫ t in (-1 : ℝ)..1, G t) :
    1 / 2 * (1 - 1 / (n : ℝ)) ^ (n - 1) ≤ G 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · -- a concave function is at least the mean of its values at `-1` and `1`
    have h2 := hc.2 (x := -1) (by norm_num) (y := 1) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [h1] at h2
    norm_num
    linarith [h0 1]
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : m + 1 ≠ 0 := m.succ_ne_zero
  have hroot {x : ℝ} (hx : 0 ≤ x) : (x ^ ((m + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1) = x :=
    Real.rpow_inv_natCast_pow hx hm0
  have hle {t : ℝ} (ht : -1 ≤ t) : G t ≤ 1 := h1 ▸ hG ht
  set p := G 0 with hp
  -- the supporting line of the root of `G`
  obtain ⟨s, hs⟩ := exists_le_sub_mul hc
  set a := p ^ ((m + 1 : ℕ) : ℝ)⁻¹ with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg (h0 0) _
  have ha1 : a ≤ 1 := Real.rpow_le_one (h0 0) (hle (by norm_num)) (by positivity)
  have hs1 : 1 ≤ a + s := by
    have := hs (-1) (by norm_num)
    simp only [h1, Real.one_rpow] at this
    linarith
  have hs2 : s ≤ a := by
    have h2 := hs 1 (by norm_num)
    have h3 : 0 ≤ G 1 ^ ((m + 1 : ℕ) : ℝ)⁻¹ := Real.rpow_nonneg (h0 1) _
    linarith
  have ha2 : 0 < a := by linarith
  have hap : a ^ (m + 1) = p := hroot (h0 0)
  obtain ⟨v, rfl⟩ : ∃ v, s = a * v := ⟨s / a, (mul_div_cancel₀ _ ha2.ne').symm⟩
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_right (by linarith) ha2
  have hv1 : v ≤ 1 := by
    by_contra! h
    nlinarith
  have hGp {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : G t ≤ p * (1 - v * t) ^ (m + 1) := by
    rw [← hap, ← mul_pow, ← hroot (h0 t)]
    refine pow_le_pow_left₀ (Real.rpow_nonneg (h0 t) _) ((hs t ht).trans_eq ?_) _
    ring
  -- `w = 1 - 1 / n`
  set w : ℝ := m / (m + 1) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : 1 / 2 ≤ w := by
    rw [hw, div_le_div_iff₀ two_pos (by positivity)]
    linarith
  have hgoal : 1 - 1 / ((m + 1 : ℕ) : ℝ) = w := by
    rw [hw]
    push_cast
    field_simp
    ring
  rw [hgoal, Nat.add_sub_cancel]
  have hww (x : ℝ) : x * w⁻¹ ^ (m + 1) * w ^ (m + 1) = x := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hw0.ne', one_pow, mul_one]
  -- it is enough to have `p w⁻ⁿ ≥ 1`
  have hbig (h : 1 ≤ p * w⁻¹ ^ (m + 1)) : 1 / 2 * w ^ m ≤ p := by
    calc 1 / 2 * w ^ m ≤ w * w ^ m := by gcongr
      _ = 1 * w ^ (m + 1) := by ring
      _ ≤ p * w⁻¹ ^ (m + 1) * w ^ (m + 1) := by gcongr
      _ = p := hww p
  have hw' : w⁻¹ = 1 + 1 / m := by
    rw [hw, inv_div]
    field_simp
  rcases le_or_gt (m * v) 1 with hmv | hmv
  · refine hbig ?_
    calc (1 : ℝ) = G (-1) := h1.symm
      _ ≤ p * (1 - v * (-1)) ^ (m + 1) := hGp (by norm_num)
      _ ≤ p * w⁻¹ ^ (m + 1) := by
        have h2 : v ≤ 1 / m := by rwa [le_div_iff₀ (by linarith), mul_comm]
        have h3 : 0 ≤ 1 - v * (-1) := by linarith
        rw [hw']
        gcongr
        · exact h0 0
        · linarith
  -- the point `-d` at which the two cones meet
  have hvpos : 0 < v := by
    by_contra! h
    nlinarith
  set d := 1 / (m * v) with hdef
  have hd0 : 0 < d := by positivity
  have hd1 : d < 1 := by rwa [hdef, div_lt_one (by positivity)]
  have hvd : v * d = 1 / m := by
    rw [hdef]
    field_simp
  set A := p * w⁻¹ ^ (m + 1) with hA
  rcases le_or_gt 1 A with hA1 | hA1
  · exact hbig hA1
  have hGd : G (-d) ≤ A := by
    refine (hGp ⟨by linarith, by linarith⟩).trans_eq ?_
    rw [mul_neg, sub_neg_eq_add, hvd, ← hw']
  -- the cone on the left
  have hleft {t : ℝ} (ht : t ∈ Icc (-1) (-d)) :
      G t ≤ 1 - (1 - A) * ((1 - d)⁻¹ * (1 + t)) ^ (m + 1) := by
    set l := (1 - d)⁻¹ * (1 + t) with hl
    have hl0 : 0 ≤ l := mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith [ht.1])
    have hl1 : l ≤ 1 := by
      rw [hl, inv_mul_le_iff₀ (by linarith)]
      linarith [ht.2]
    have hlt : (1 - l) * (-1) + l * (-d) = t := by
      have : l * (1 - d) = 1 + t := by
        rw [hl]
        field_simp [(by linarith : (1 : ℝ) - d ≠ 0)]
      linarith
    have h2 := hd.2 (x := -1) (by norm_num) (y := -d) ⟨by linarith, by linarith⟩
      (sub_nonneg.2 hl1) hl0 (by ring)
    simp only [smul_eq_mul, hlt, h1, sub_self] at h2
    rw [Real.zero_rpow (by positivity), mul_zero, zero_add] at h2
    have h3 : (1 - A) ^ ((m + 1 : ℕ) : ℝ)⁻¹ ≤ (1 - G (-d)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have h4 : (l * (1 - A) ^ ((m + 1 : ℕ) : ℝ)⁻¹) ^ (m + 1) ≤ 1 - G t := by
      rw [← hroot (sub_nonneg.2 (hle ht.1))]
      exact pow_le_pow_left₀ (mul_nonneg hl0 (Real.rpow_nonneg (by linarith) _))
        ((mul_le_mul_of_nonneg_left h3 hl0).trans h2) _
    rw [mul_pow, hroot (by linarith)] at h4
    linarith
  have hint (x y : ℝ) : IntervalIntegrable G volume x y := hG.intervalIntegrable
  have hI1 : ∫ t in (-1)..(-d), G t ≤ (1 - d) - (1 - A) * ((1 - d) / (m + 2)) := by
    have h3 : (1 : ℝ) - d ≠ 0 := by linarith
    have h4 : ∫ t in (-1)..(-d), ((1 - d)⁻¹ * (1 + t)) ^ (m + 1) = (1 - d) / (m + 2) := by
      have h5 (t : ℝ) : ((1 - d)⁻¹ * (1 + t)) ^ (m + 1) =
          (1 - d)⁻¹ ^ (m + 1) * (t + 1) ^ (m + 1) := by rw [mul_pow, add_comm 1 t]
      have h6 : (1 - d)⁻¹ ^ (m + 1) * (1 - d) ^ (m + 1 + 1) = 1 - d := by
        rw [pow_succ (1 - d), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h3, one_pow, one_mul]
      simp_rw [h5]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_right (fun t => t ^ (m + 1)), integral_pow,
        neg_add_cancel, zero_pow (by omega), sub_zero, mul_div_assoc', neg_add_eq_sub, h6]
      push_cast
      ring
    refine (intervalIntegral.integral_mono_on (by linarith) (hint _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => hleft ht).trans_eq ?_
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, h4, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI2 : ∫ t in (-d)..1, G t ≤ A * w⁻¹ / (v * (m + 2)) := by
    refine (intervalIntegral.integral_mono_on (by linarith) (hint _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun t ht => hGp ⟨by linarith [ht.1], ht.2⟩).trans ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_mul (fun t => t ^ (m + 1)) hvpos.ne', integral_pow,
      mul_neg, sub_neg_eq_add, hvd, ← hw', smul_eq_mul, hA]
    have h3 : 0 ≤ (1 - v * 1) ^ (m + 1 + 1) := pow_nonneg (by linarith) _
    have h4 (u : ℝ) : p * u ^ (m + 1) * u / (v * (m + 2)) =
        p * (v⁻¹ * (u ^ (m + 1 + 1) / (((m + 1 : ℕ) : ℝ) + 1))) := by
      push_cast
      field_simp
      ring
    rw [h4]
    have h5 := h0 0
    gcongr
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) (-d)) (hint (-d) 1)] at hi
  have h2 := hi.trans (add_le_add hI1 hI2)
  -- `A (1 + v) ≥ w⁻¹`
  have h3 : w⁻¹ ≤ A * (1 + v) := by
    have h4 : A * w⁻¹ / (v * (m + 2)) = A * (d * (m + 1)) / (m + 2) := by
      rw [hdef, hw, inv_div]
      field_simp
    rw [h4] at h2
    push_cast at h2
    have h5 : ((m : ℝ) + 1) ≤
        (1 - d) * (m + 2) - (1 - A) * (1 - d) + A * (d * (m + 1)) := by
      have h6 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ m + 2)
      have h7 : ((m : ℝ) + 1) / (m + 1 + 1) * (m + 2) = m + 1 := by
        field_simp
        ring
      rw [h7] at h6
      refine h6.trans_eq ?_
      field_simp
    have h6 : d * (m + 1) ≤ A * (1 + m * d) := by linarith
    have h7 : m * v * d = 1 := by
      rw [hdef]
      field_simp
    have h8 := mul_le_mul_of_nonneg_left h6 hv0
    have h9 : w⁻¹ = v * (d * (m + 1)) := by
      rw [← mul_assoc, hvd, hw']
      field_simp
    rw [h9]
    refine h8.trans_eq ?_
    linear_combination A * h7
  have h4 : w ^ m ≤ p * (1 + v) := by
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ w ^ (m + 1))
    have h6 : w⁻¹ * w ^ (m + 1) = w ^ m := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hw0.ne', one_mul]
    have h7 := hww p
    rw [h6] at h5
    refine h5.trans_eq ?_
    linear_combination (1 + v) * h7
  nlinarith [h0 0]

/-! ### Convex bodies -/

variable {ι : Type*} [Fintype ι]

/-- For a convex body `K` in the space `ι → ℝ` of dimension `n ≥ 1` the `n`-th root of the volume of
the part of `K` in the half-space `{t ≤ φ}` is a concave function of `t`, for `t` in the range of
`φ` on `K`. -/
theorem concaveOn_volume_pi_halfspace_rpow [Nonempty ι] {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hKc : IsCompact K) (φ : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ConcaveOn ℝ (φ '' K) fun t => volume.real {x ∈ K | t ≤ φ x} ^ (Fintype.card ι : ℝ)⁻¹ := by
  have hφ : Continuous φ := φ.continuous_of_finiteDimensional
  let L := PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ
  have hL : MeasurePreserving L := PiLp.volume_preserving_ofLp ι
  have hvol (A : Set (ι → ℝ)) : volume.real (L ⁻¹' A) = volume.real A := by
    rw [measureReal_def, hL.measure_preimage_emb L.toHomeomorph.measurableEmbedding,
      measureReal_def]
  have hKc' : IsCompact (L ⁻¹' K) := L.toHomeomorph.isCompact_preimage.2 hKc
  refine ⟨hK.linear_image φ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c d hc hd hcd
  simp only [smul_eq_mul]
  have hsub : c • (L ⁻¹' {z ∈ K | φ x ≤ φ z}) + d • (L ⁻¹' {z ∈ K | φ y ≤ φ z}) ⊆
      L ⁻¹' {z ∈ K | c * φ x + d * φ y ≤ φ z} := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_preimage, map_add, map_smul, map_smul]
    refine ⟨hK hu.1 hw.1 hc hd hcd, ?_⟩
    rw [map_add, map_smul, map_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hu.2 hc) (mul_le_mul_of_nonneg_left hw.2 hd)
  have hfin : volume (L ⁻¹' {z ∈ K | c * φ x + d * φ y ≤ φ z}) ≠ ⊤ :=
    ne_top_of_le_ne_top hKc'.measure_lt_top.ne (measure_mono (preimage_mono (sep_subset _ _)))
  have hm : MeasurableSet {z ∈ K | φ y ≤ φ z} :=
    hKc.isClosed.measurableSet.inter (measurableSet_le measurable_const hφ.measurable)
  have h := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le
    (by rw [finrank_euclideanSpace]; exact Fintype.card_ne_zero)
    (A := L ⁻¹' {z ∈ K | φ x ≤ φ z}) (B := L ⁻¹' {z ∈ K | φ y ≤ φ z})
    ⟨L.symm x, by simpa using hx⟩ ⟨L.symm y, by simpa using hy⟩
    (hm.preimage L.continuous.measurable).nullMeasurableSet hc hd
    (ne_top_of_le_ne_top hfin (measure_mono hsub))
  rw [finrank_euclideanSpace, hvol, hvol] at h
  refine h.trans (Real.rpow_le_rpow measureReal_nonneg ?_ (by positivity))
  exact (measureReal_mono hsub hfin).trans_eq (hvol _)

/-- **Hyperplanes near the centre of gravity.** Let `K` be a convex body in the space `ι → ℝ` of
dimension `n` with the centre of gravity `c`, and let `φ` be a linear form that maps `K` onto
the interval `[-1, 1]`. If `φ c ≥ -1 / (n + 1)`, then the half-space `{0 ≤ φ}` contains at least the
part `(1 - 1 / n)ⁿ⁻¹ / 2` of the volume of `K`. -/
theorem half_mul_pow_mul_volume_pi_le {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hKc : IsCompact K)
    (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (hφK : φ '' K = Icc (-1) 1)
    (hc : -1 / ((Fintype.card ι : ℝ) + 1) ≤ φ (⨍ y in K, y)) :
    1 / 2 * (1 - 1 / (Fintype.card ι : ℝ)) ^ (Fintype.card ι - 1) * volume.real K ≤
      volume.real {x ∈ K | 0 ≤ φ x} := by
  have : Nonempty ι := by
    by_contra! h
    obtain ⟨x, -, hx⟩ : (1 : ℝ) ∈ φ '' K := hφK ▸ by norm_num
    rw [Subsingleton.elim x 0, map_zero] at hx
    exact zero_ne_one hx
  have hφ : Continuous φ := φ.continuous_of_finiteDimensional
  have hKm := hKc.isClosed.measurableSet
  have hfin (P : (ι → ℝ) → Prop) : volume {x ∈ K | P x} ≠ ⊤ :=
    ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono (sep_subset _ _))
  have hmem {x} (hx : x ∈ K) : φ x ∈ Icc (-1 : ℝ) 1 := hφK ▸ mem_image_of_mem φ hx
  rcases (measureReal_nonneg (μ := volume) (s := K)).eq_or_lt with h0 | hvol
  · rw [← h0, mul_zero]
    exact measureReal_nonneg
  set V := volume.real K with hV
  let G : ℝ → ℝ := fun t => volume.real {x ∈ K | t ≤ φ x} / V
  -- the part of the volume on the other side
  have hnull (t : ℝ) : volume {x | φ x = t} = 0 := by
    let S : AffineSubspace ℝ (ι → ℝ) :=
      (AffineSubspace.mk' t (⊥ : Submodule ℝ ℝ)).comap φ.toAffineMap
    have hS : {x | φ x = t} = S := by
      ext x
      simp [S, AffineSubspace.mem_mk', sub_eq_zero]
    rw [hS]
    refine Measure.addHaar_affineSubspace _ _ fun h => ?_
    have h1 (x : ι → ℝ) : φ x = t := by
      have : x ∈ (S : Set (ι → ℝ)) := by rw [h]; trivial
      rwa [← hS] at this
    obtain ⟨x, -, hx⟩ : (1 : ℝ) ∈ φ '' K := hφK ▸ by norm_num
    have h2 := h1 0
    rw [map_zero] at h2
    linarith [h1 x]
  have hcompl (t : ℝ) : 1 - G t = volume.real {x ∈ K | -t ≤ (-φ) x} / V := by
    have h1 : volume.real {x ∈ K | t ≤ φ x} + volume.real {x ∈ K | -t ≤ (-φ) x} = V := by
      have h2 : K = {x ∈ K | t ≤ φ x} ∪ {x ∈ K | -t ≤ (-φ) x} := by
        ext x
        simp only [LinearMap.neg_apply, neg_le_neg_iff, mem_union, mem_ofPred_eq, ← and_or_left]
        exact ⟨fun h => ⟨h, le_total _ _⟩, fun h => h.1⟩
      have h3 : AEDisjoint volume {x ∈ K | t ≤ φ x} {x ∈ K | -t ≤ (-φ) x} :=
        measure_mono_null (fun x hx => le_antisymm (neg_le_neg_iff.1 hx.2.2) hx.1.2) (hnull t)
      rw [hV]
      conv_rhs => rw [h2]
      refine (measureReal_union₀ ?_ h3 (hfin _) (hfin _)).symm
      exact (hKm.inter (measurableSet_le measurable_const
        (-φ).continuous_of_finiteDimensional.measurable)).nullMeasurableSet
    change 1 - _ / V = _
    rw [eq_div_iff hvol.ne', sub_mul, div_mul_cancel₀ _ hvol.ne']
    linarith
  -- the mean of `φ + 1` is the integral of `G`
  have hmean : φ (⨍ y in K, y) + 1 = ∫ t in (-1 : ℝ)..1, G t := by
    have h1 : IntegrableOn (fun x => φ x) K := hφ.continuousOn.integrableOn_compact hKc
    have hone : IntegrableOn (fun _ : ι → ℝ => (1 : ℝ)) K :=
      continuousOn_const.integrableOn_compact hKc
    have h2 : φ (⨍ y in K, y) = V⁻¹ * ∫ x in K, φ x := by
      rw [setAverage_eq, map_smul, smul_eq_mul]
      congr 1
      exact (φ.toContinuousLinearMap.integral_comp_comm
        (continuous_id.continuousOn.integrableOn_compact hKc)).symm
    have h3 : ∫ x in K, (φ x + 1) = (∫ x in K, φ x) + V := by
      rw [integral_add h1 hone, setIntegral_const, smul_eq_mul, mul_one]
    have h5 : IntegrableOn (fun x => φ x + 1) K := h1.add hone
    have h4 : ∫ x in K, (φ x + 1) = ∫ t in (0 : ℝ)..2, volume.real {x ∈ K | t - 1 ≤ φ x} := by
      rw [h5.integral_eq_integral_Ioc_meas_le (M := 2)
        ((ae_restrict_iff' hKm).2 (ae_of_all _ fun x hx => ?_))
        ((ae_restrict_iff' hKm).2 (ae_of_all _ fun x hx => ?_)),
        ← intervalIntegral.integral_of_le two_pos.le]
      · refine intervalIntegral.integral_congr fun t _ => ?_
        rw [measureReal_restrict_apply (measurableSet_le measurable_const
          (hφ.measurable.add_const 1)), inter_comm]
        congr 1
        ext x
        simp
      · have := (hmem hx).1
        simp only [Pi.zero_apply]
        linarith
      · have := (hmem hx).2
        simp only
        linarith
    rw [intervalIntegral.integral_comp_sub_right (fun t => volume.real {x ∈ K | t ≤ φ x})] at h4
    norm_num at h4
    rw [intervalIntegral.integral_div, ← h4, h2, h3]
    field_simp
  have hconc : ConcaveOn ℝ (Icc (-1) 1) fun t => G t ^ (Fintype.card ι : ℝ)⁻¹ := by
    have h := (concaveOn_volume_pi_halfspace_rpow hK hKc φ).smul
      (inv_nonneg.2 (Real.rpow_nonneg hvol.le (Fintype.card ι : ℝ)⁻¹))
    rw [hφK] at h
    refine h.congr fun t _ => ?_
    simp only [G]
    rw [Real.div_rpow measureReal_nonneg hvol.le, smul_eq_mul, div_eq_inv_mul]
  have hconc' : ConcaveOn ℝ (Icc (-1) 1) fun t => (1 - G t) ^ (Fintype.card ι : ℝ)⁻¹ := by
    have h1 : (-φ) '' K = Icc (-1) 1 := by
      have : (-φ) '' K = Neg.neg '' (φ '' K) := by rw [image_image]; rfl
      rw [this, hφK]
      simp
    have h := (concaveOn_volume_pi_halfspace_rpow hK hKc (-φ)).smul
      (inv_nonneg.2 (Real.rpow_nonneg hvol.le (Fintype.card ι : ℝ)⁻¹))
    rw [h1] at h
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have h2 := h.2 (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (y := -y)
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ ha hb hab
    simp only [hcompl, Real.div_rpow measureReal_nonneg hvol.le]
    simp only [smul_eq_mul, div_eq_inv_mul] at h2 ⊢
    rw [neg_add, ← mul_neg, ← mul_neg]
    exact h2
  have hmono : Antitone G := fun s t h => div_le_div_of_nonneg_right
    (measureReal_mono (fun x hx => ⟨hx.1, h.trans hx.2⟩) (hfin _)) hvol.le
  have h1 : G (-1) = 1 := by
    have : {x ∈ K | -1 ≤ φ x} = K := sep_eq_self_iff_mem_true.2 fun x hx => (hmem hx).1
    simp only [G, this]
    exact div_self hvol.ne'
  have h := half_mul_pow_le_of_integral Fintype.card_ne_zero hmono
    (fun t => div_nonneg measureReal_nonneg hvol.le) h1 hconc hconc' (by
      rw [← hmean]
      have : (Fintype.card ι : ℝ) / (Fintype.card ι + 1) =
        -1 / ((Fintype.card ι : ℝ) + 1) + 1 := by field_simp; ring
      linarith)
  exact (le_div_iff₀ hvol).1 h

end TopComb
