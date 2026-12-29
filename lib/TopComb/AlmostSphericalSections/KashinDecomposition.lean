module

public import TopComb.AlmostSphericalSections.Basic
public import TopComb.AlmostSphericalSections.RandomRotations
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import TopComb.ConvexVolume.PolarFormula

/-!
# Sections of the crosspolytope of half the dimension

Let `B` be the crosspolytope `{x ∈ ℝⁿ | |x₁| + ⋯ + |x_n| ≤ 1}` and let `ρ` be a random orthogonal
map. With positive probability the inequality `√n ‖x‖ ≤ 16 (‖x‖₁ + ‖ρ x‖₁)` holds for all `x ∈ ℝⁿ`,
where `‖x‖₁` is the sum of the absolute values of the coordinates. Since `‖x‖₁ ≤ √n ‖x‖`, it follows
that the intersection of `B` with a random rotated copy is `32`-almost spherical with positive
probability. The vectors `(x, ρ x)` form an `n`-dimensional subspace of `ℝ²ⁿ`, and the section of
the crosspolytope of `ℝ²ⁿ` by this subspace is `32`-almost spherical. So the `n`-dimensional
crosspolytope has a `32`-almost spherical section of dimension `⌊n / 2⌋`.

The proof is the argument with the volume ratio. Let `F(u) = (√n / ‖u‖₁)ⁿ` for unit vectors `u`. The
mean of `F` on the sphere is at most `(8 / 3)^(n / 2)`. Hence the mean of `F(u) F(ρ u)` over `ρ` and
`u` is at most `(8 / 3)ⁿ`, and for some `ρ` the mean over `u` is at most `(8 / 3)ⁿ`. If the number
`t = (‖v‖₁ + ‖ρ v‖₁) / (2 √n)` is small for some unit vector `v`, then `F(u) F(ρ u) ≥ (4 t²)⁻ⁿ` for
all `u` at distance at most `t` from `v`. The set of these `u` has measure at least `(t / 3)ⁿ`, and
this gives `t ≥ 1 / 32`.

* `TopComb.measure_setOf_forall_sqrt_card_mul_norm_le_pos`: the inequality for a random isometry.
* `TopComb.orthogonalGroup_isAlmostSpherical_inter_pos`,
  `TopComb.specialOrthogonalGroup_isAlmostSpherical_inter_pos`: the intersection of the
  crosspolytope with a random rotated copy.
* `TopComb.exists_isAlmostSpherical_section_crosspolytope`: the sections.

## References

* B. S. Kashin, *Diameters of some finite-dimensional sets and classes of smooth functions*, Math.
  USSR-Izv. 11 (1977), 317–333.
* K. Ball, *An elementary introduction to modern convex geometry*, Flavors of Geometry, MSRI Publ.
  31 (1997), 1–58.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4.
-/

public section

open MeasureTheory Metric Module TauCeti TauCeti.Probability

open scoped ENNReal

namespace TopComb

variable {ι : Type*} [Fintype ι]

/-- The sum of the absolute values of the coordinates is at most `√n` times the Euclidean norm. -/
theorem sum_abs_le_sqrt_card_mul_norm (x : EuclideanSpace ℝ ι) :
    ∑ i, |x i| ≤ √(Fintype.card ι) * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => |x i|)

/-- **Kashin's inequality for a random isometry.** Let `ρ` be a random linear isometry of `ℝⁿ` such
that the image of every unit vector is uniformly distributed on the sphere. With positive
probability `√n ‖x‖ ≤ 16 (‖x‖₁ + ‖ρ x‖₁)` for all `x`, where `‖x‖₁` is the sum of the absolute
values of the coordinates. -/
theorem measure_setOf_forall_sqrt_card_mul_norm_le_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Ω → EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hρ : Measurable fun p : Ω × EuclideanSpace ℝ ι => ρ p.1 p.2)
    (hunif : ∀ u, μ.map (fun ω => isometrySphereMap (ρ ω) u) =
      uniformSphereMeasure (EuclideanSpace ℝ ι)) :
    0 < μ {ω | ∀ x : EuclideanSpace ℝ ι,
      √(Fintype.card ι) * ‖x‖ ≤ 16 * (∑ i, |x i| + ∑ i, |ρ ω x i|)} := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 : {ω | ∀ x : EuclideanSpace ℝ ι,
        √(Fintype.card ι) * ‖x‖ ≤ 16 * (∑ i, |x i| + ∑ i, |ρ ω x i|)} = Set.univ :=
      Set.eq_univ_of_forall fun ω x => by simp
    rw [h1, measure_univ]
    exact one_pos
  set n := Fintype.card ι with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hn1 : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hfin : finrank ℝ (EuclideanSpace ℝ ι) = n := finrank_euclideanSpace
  set P := uniformSphereMeasure (EuclideanSpace ℝ ι) with hP
  let q : EuclideanSpace ℝ ι → ℝ := fun x => ∑ i, |x i|
  have hq : Measurable q := Continuous.measurable (by fun_prop)
  have hq0 : ∀ x, 0 ≤ q x := fun x => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hqpos : ∀ x : EuclideanSpace ℝ ι, x ≠ 0 → 0 < q x := fun x hx => by
    refine (hq0 x).lt_of_ne fun h => hx ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h.symm
    ext i
    exact abs_eq_zero.1 (h1 i (Finset.mem_univ i))
  have hqadd : ∀ x y, q (x + y) ≤ q x + q y := fun x y => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le _ _
  let F : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x => ENNReal.ofReal (√n / q x) ^ n
  have hF : Measurable F := by fun_prop
  have hFs : Measurable fun u : sphere (0 : EuclideanSpace ℝ ι) 1 => F u :=
    hF.comp measurable_subtype_coe
  set J := ∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1, F u ∂P
  have hJ : J ^ 2 ≤ ENNReal.ofReal ((8 / 3) ^ n) := lintegral_sum_abs_inv_pow_sq_le
  -- the mean over the isometry and the unit vector
  have hm : Measurable fun p : Ω × sphere (0 : EuclideanSpace ℝ ι) 1 =>
      F (p.2 : EuclideanSpace ℝ ι) * F (ρ p.1 (p.2 : EuclideanSpace ℝ ι)) :=
    (hF.comp (measurable_subtype_coe.comp measurable_snd)).mul
      (hF.comp (hρ.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))))
  have h1 : ∫⁻ ω, ∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1, F u * F (ρ ω u) ∂P ∂μ = J ^ 2 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have h2 : ∀ u : sphere (0 : EuclideanSpace ℝ ι) 1, ∫⁻ ω, F u * F (ρ ω u) ∂μ = F u * J :=
      fun u => by
      have h3 : Measurable fun ω => ρ ω (u : EuclideanSpace ℝ ι) :=
        hρ.comp (measurable_id.prodMk measurable_const)
      have h4 : Measurable fun ω => isometrySphereMap (ρ ω) u :=
        (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurable_comp_iff.1 <| by
          simpa only [Function.comp_def, coe_isometrySphereMap] using h3
      have h5 : Measurable fun ω => F (ρ ω (u : EuclideanSpace ℝ ι)) := hF.comp h3
      rw [lintegral_const_mul _ h5]
      congr 1
      change _ = ∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1, F u ∂P
      rw [← hunif u, lintegral_map hFs h4]
      exact lintegral_congr fun ω => by rw [coe_isometrySphereMap]
    rw [lintegral_congr h2, lintegral_mul_const _ hFs, ← sq]
  have h2 := measure_le_lintegral_pos (μ := μ)
    (f := fun ω => ∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1, F u * F (ρ ω u) ∂P)
    (Measurable.lintegral_prod_right' hm).aemeasurable
  refine h2.trans_le (measure_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, h1] at hω
  replace hω := hω.trans hJ
  -- the inequality for unit vectors
  have h3 : ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 → √n ≤ 16 * (q v + q (ρ ω v)) := fun v hv => by
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv
    have hs := hqpos v hv0
    have hr := hqpos (ρ ω v) fun h => hv0 ((ρ ω).map_eq_zero_iff.1 h)
    set t := (q v + q (ρ ω v)) / (2 * √n) with ht
    have ht0 : 0 < t := by positivity
    have hts : q v + q (ρ ω v) = 2 * √n * t := by
      rw [ht]
      field_simp
    have ht1 : t ≤ 1 := by
      have h4 := sum_abs_le_sqrt_card_mul_norm v
      have h5 := sum_abs_le_sqrt_card_mul_norm (ρ ω v)
      rw [(ρ ω).norm_map, hv, mul_one] at h5
      rw [hv, mul_one] at h4
      rw [ht, div_le_one (by positivity)]
      linarith
    set A : Set (sphere (0 : EuclideanSpace ℝ ι) 1) := {u | ‖(u : EuclideanSpace ℝ ι) - v‖ ≤ t}
    have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
    have hAP := pow_le_uniformSphereMeasure_dist_le hv ht0 ht1
    rw [hfin] at hAP
    have h4 : ∀ u ∈ A, ENNReal.ofReal ((1 / (4 * t ^ 2)) ^ n) ≤ F u * F (ρ ω u) := fun u hu => by
      have hu0 : (u : EuclideanSpace ℝ ι) ≠ 0 := ne_zero_of_mem_unit_sphere u
      have hu1 := hqpos u hu0
      have hu2 := hqpos (ρ ω u) fun h => hu0 ((ρ ω).map_eq_zero_iff.1 h)
      have h5 : q u ≤ q v + √n * t := by
        have h6 := hqadd v (u - v)
        rw [add_sub_cancel] at h6
        have h7 := (sum_abs_le_sqrt_card_mul_norm ((u : EuclideanSpace ℝ ι) - v)).trans
          (mul_le_mul_of_nonneg_left hu hn1.le)
        exact h6.trans (add_le_add_right h7 _)
      have h6 : q (ρ ω u) ≤ q (ρ ω v) + √n * t := by
        have h6 := hqadd (ρ ω v) (ρ ω (u - v))
        rw [← map_add, add_sub_cancel] at h6
        have h7 := (sum_abs_le_sqrt_card_mul_norm (ρ ω ((u : EuclideanSpace ℝ ι) - v))).trans
          (mul_le_mul_of_nonneg_left (((ρ ω).norm_map _).trans_le hu) hn1.le)
        exact h6.trans (add_le_add_right h7 _)
      have h7 : q u * q (ρ ω u) ≤ √n ^ 2 * (4 * t ^ 2) := by
        have h8 : q u + q (ρ ω u) ≤ 4 * √n * t := by linarith
        have h9 : (q u + q (ρ ω u)) ^ 2 ≤ (4 * √n * t) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
        nlinarith [sq_nonneg (q u - q (ρ ω u))]
      change _ ≤ ENNReal.ofReal (√n / q u) ^ n * ENNReal.ofReal (√n / q (ρ ω u)) ^ n
      rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ n)
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h5 : ENNReal.ofReal ((1 / (4 * t ^ 2)) ^ n) * P A ≤ ENNReal.ofReal ((8 / 3) ^ n) := by
      rw [← setLIntegral_const]
      exact ((setLIntegral_mono' hA h4).trans (setLIntegral_le_lintegral _ _)).trans hω
    rw [← ofReal_measureReal (measure_ne_top P A), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    have h6 : (1 / (4 * t ^ 2) * (t / 3)) ^ n ≤ (8 / 3) ^ n := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hAP (by positivity)).trans h5
    have h7 := le_of_pow_le_pow_left₀ hn0.ne' (by norm_num) h6
    have h8 : 1 / (4 * t ^ 2) * (t / 3) = 1 / (12 * t) := by
      field_simp
      norm_num
    rw [h8, div_le_div_iff₀ (by positivity) (by norm_num)] at h7
    rw [hts]
    nlinarith
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h4 := h3 (‖x‖⁻¹ • x) (norm_smul_inv_norm hx)
  have h5 : ∀ y, q (‖x‖⁻¹ • y) = ‖x‖⁻¹ * q y := fun y => by
    simp only [q, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm, Finset.mul_sum]
  rw [map_smul, h5, h5, ← mul_add, mul_left_comm, inv_mul_eq_div, le_div_iff₀ hx0] at h4
  exact h4

/-- **The intersection of two crosspolytopes.** Let `ρ` be a linear isometry of `ℝⁿ` such that `√n
‖x‖ ≤ 16 (‖x‖₁ + ‖ρ x‖₁)` for all `x`. Then the intersection of the crosspolytope `B` with `ρ(B)` is
`32`-almost spherical. -/
theorem isAlmostSpherical_inter_image {ρ : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι}
    (h : ∀ x : EuclideanSpace ℝ ι,
      √(Fintype.card ι) * ‖x‖ ≤ 16 * (∑ i, |x i| + ∑ i, |ρ x i|)) :
    IsAlmostSpherical 32 ({x : EuclideanSpace ℝ ι | ∑ i, |x i| ≤ 1} ∩
      ρ '' {x | ∑ i, |x i| ≤ 1}) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, 1, one_pos, fun x _ => ⟨by simp, x, by simp, Subsingleton.elim _ _⟩, fun x _ => ?_⟩
    rw [Subsingleton.elim x 0]
    exact mem_closedBall_self (by norm_num)
  have hn1 : (0 : ℝ) < √(Fintype.card ι) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  refine ⟨0, 1 / √(Fintype.card ι), by positivity, fun x hx => ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, le_div_iff₀' hn1] at hx
    refine ⟨(sum_abs_le_sqrt_card_mul_norm x).trans hx, ρ.symm x, ?_, ρ.apply_symm_apply x⟩
    refine (sum_abs_le_sqrt_card_mul_norm (ρ.symm x)).trans ?_
    rwa [ρ.symm.norm_map]
  · rintro _ ⟨h1, x, h2, rfl⟩
    rw [Set.mem_ofPred_eq] at h1 h2
    rw [mem_closedBall_zero_iff, mul_one_div, le_div_iff₀' hn1, ρ.norm_map]
    linarith [h x]

/-- **Kashin's theorem for random orthogonal maps** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.4). Let `B` be the crosspolytope in `ℝⁿ` and let `ρ` be a random element of `O(n)`. With
positive probability `B ∩ ρ(B)` is `32`-almost spherical. -/
theorem orthogonalGroup_isAlmostSpherical_inter_pos (n : ℕ) :
    0 < haarProb (Matrix.orthogonalGroup (Fin n) ℝ) {g | IsAlmostSpherical 32
      ({x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} ∩
        Matrix.UnitaryGroup.toLinearIsometryEquiv g '' {x | ∑ i, |x i| ≤ 1})} :=
  (measure_setOf_forall_sqrt_card_mul_norm_le_pos _ _ measurable_orthogonalGroup_apply
    map_orthogonalGroup_apply).trans_le (measure_mono fun _ hg => isAlmostSpherical_inter_image hg)

/-- **Kashin's theorem for random rotations** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.4). Let `B` be the crosspolytope in `ℝⁿ` and let `ρ` be a random element of `SO(n)`. With
positive probability `B ∩ ρ(B)` is `32`-almost spherical. -/
theorem specialOrthogonalGroup_isAlmostSpherical_inter_pos (n : ℕ) :
    0 < haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ) {g | IsAlmostSpherical 32
      ({x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} ∩
        specialOrthogonalAction n g '' {x | ∑ i, |x i| ≤ 1})} := by
  rcases le_or_gt 2 n with hn | hn
  · have hm : Measurable
        fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
          specialOrthogonalAction n p.1 p.2 := by
      refine Continuous.measurable ?_
      simp only [specialOrthogonalAction_apply]
      exact (PiLp.continuous_toLp 2 _).comp ((continuous_subtype_val.comp
        continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
    exact (measure_setOf_forall_sqrt_card_mul_norm_le_pos _ _ hm
      (map_specialOrthogonalGroup_apply hn)).trans_le
        (measure_mono fun _ hg => isAlmostSpherical_inter_image hg)
  · -- in dimension at most one the group is trivial
    have h1 : {g : Matrix.specialOrthogonalGroup (Fin n) ℝ | IsAlmostSpherical 32
        ({x : EuclideanSpace ℝ (Fin n) | ∑ i, |x i| ≤ 1} ∩
          specialOrthogonalAction n g '' {x | ∑ i, |x i| ≤ 1})} = Set.univ := by
      refine Set.eq_univ_of_forall fun g => isAlmostSpherical_inter_image fun x => ?_
      have h2 : √(Fintype.card (Fin n)) * ‖x‖ ≤ ∑ i, |x i| := by
        rw [Fintype.card_fin]
        interval_cases n
        · simp
        · simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
      have h3 : 0 ≤ ∑ i, |specialOrthogonalAction n g x i| :=
        Finset.sum_nonneg fun i _ => abs_nonneg _
      have h4 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    rw [h1, measure_univ]
    exact one_pos

/-- **Sections of the crosspolytope of half the dimension** (J. Matoušek, *Lectures on Discrete
Geometry*, Section 14.4). For `2 k ≤ n` the crosspolytope in `ℝⁿ` has a `32`-almost spherical
section of dimension `k`. -/
theorem exists_isAlmostSpherical_section_crosspolytope {k : ℕ} (hk : 2 * k ≤ Fintype.card ι) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ ι), finrank ℝ L = k ∧
      IsAlmostSpherical 32 ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∑ i, |x i| ≤ 1} : Set L) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨⊥, finrank_bot ℝ _, 0, 1, one_pos, fun x _ => ?_, fun x _ => ?_⟩
    · rw [Subsingleton.elim x 0]
      simp
    · rw [Subsingleton.elim x 0]
      exact mem_closedBall_self (by norm_num)
  obtain ⟨g, hg⟩ := nonempty_of_measure_ne_zero (measure_setOf_forall_sqrt_card_mul_norm_le_pos
    _ _ measurable_orthogonalGroup_apply (map_orthogonalGroup_apply (n := k))).ne'
  set ρ := Matrix.UnitaryGroup.toLinearIsometryEquiv g
  rw [Set.mem_ofPred_eq, Fintype.card_fin] at hg
  obtain ⟨f⟩ : Nonempty (Fin k ⊕ Fin k ↪ ι) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega)
  -- the subspace of the vectors `(x, ρ x)`
  let S : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun x => WithLp.toLp 2 (Function.extend f (Sum.elim x (ρ x)) 0)
      map_add' := fun x y => by
        ext j
        by_cases hj : ∃ i, f i = j
        · obtain ⟨i, rfl⟩ := hj
          rcases i with i | i <;> simp [f.injective.extend_apply]
        · simp [Function.extend_apply' _ _ _ hj]
      map_smul' := fun c x => by
        ext j
        by_cases hj : ∃ i, f i = j
        · obtain ⟨i, rfl⟩ := hj
          rcases i with i | i <;> simp [f.injective.extend_apply]
        · simp [Function.extend_apply' _ _ _ hj] }
  have hsum : ∀ (φ : ℝ → ℝ), φ 0 = 0 → ∀ x, ∑ j, φ (S x j) = ∑ i, φ (x i) + ∑ i, φ (ρ x i) :=
    fun φ hφ x => by
    rw [← Fintype.sum_of_injective f f.injective (fun i => φ (Sum.elim x (ρ x) i))
      (fun j => φ (S x j)) (fun j hj => ?_) (fun i => ?_), Fintype.sum_sum_type]
    · rfl
    · change φ (Function.extend f (Sum.elim x (ρ x)) 0 j) = 0
      rw [Function.extend_apply' _ _ _ hj]
      exact hφ
    · change _ = φ (Function.extend f (Sum.elim x (ρ x)) 0 (f i))
      rw [f.injective.extend_apply]
  have hnorm : ∀ x, ‖S x‖ = √2 * ‖x‖ := fun x => by
    have h1 := hsum (fun t => t ^ 2) (by norm_num) x
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
      ← EuclideanSpace.real_norm_sq_eq, ρ.norm_map, ← two_mul] at h1
    rw [← Real.sqrt_sq (norm_nonneg (S x)), h1, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq (norm_nonneg x)]
  have hinj : Function.Injective S := (injective_iff_map_eq_zero S).2 fun x hx => by
    have h1 := hnorm x
    rw [hx, norm_zero, eq_comm, mul_eq_zero] at h1
    exact norm_eq_zero.1 (h1.resolve_left (by positivity))
  have hk1 : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk0)
  have habs := hsum (fun t => |t|) abs_zero
  refine ⟨LinearMap.range S,
    by rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin], 0,
    √2 / (2 * √k), by positivity, ?_, ?_⟩
  · rintro ⟨_, x, rfl⟩ hy
    rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, hnorm, le_div_iff₀ (by positivity),
      mul_assoc, mul_le_iff_le_one_right (by positivity)] at hy
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    change ∑ i, |S x i| ≤ 1
    rw [habs]
    have h1 := sum_abs_le_sqrt_card_mul_norm x
    have h2 := sum_abs_le_sqrt_card_mul_norm (ρ x)
    rw [ρ.norm_map, Fintype.card_fin] at h2
    rw [Fintype.card_fin] at h1
    linarith
  · rintro ⟨_, x, rfl⟩ hy
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hy
    change ∑ i, |S x i| ≤ 1 at hy
    rw [habs] at hy
    rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, hnorm, mul_div_assoc', le_div_iff₀
      (by positivity)]
    have h1 : √k * ‖x‖ ≤ 16 := (hg x).trans (by linarith)
    calc √2 * ‖x‖ * (2 * √k) = 2 * √2 * (√k * ‖x‖) := by ring
      _ ≤ 2 * √2 * 16 := by gcongr
      _ = _ := by ring

end TopComb
