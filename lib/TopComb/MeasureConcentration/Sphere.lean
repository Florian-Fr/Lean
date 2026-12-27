module

public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TopComb.MeasureConcentration.Basic

/-!
# Concentration of measure on the sphere

Let `P` be the uniform probability measure on the unit sphere of a Euclidean space `E` of dimension
`n`. If two measurable sets `A` and `B` on the sphere have distance at least `t`, then
`P A * P B ≤ (1 - t² / 8) ^ (2 n)`. The proof, due to Arias-de-Reyna, Ball and Villa, applies the
inequality of Brunn and Minkowski to the cones over `A` and `B`: the midpoint of a point of one cone
and a point of the other has norm at most `1 - t² / 8`.

* `TopComb.norm_midpoint_smul_le`: the estimate for the midpoints.
* `TopComb.uniformSphereMeasure_mul_le`: the inequality for two sets.
* `TopComb.hasConcentration_uniformSphereMeasure`: concentration with the bound `2 exp (-n t² / 4)`.
* `TopComb.uniformSphereMeasure_add_le`, `TopComb.uniformSphereMeasure_le_sub`: Lévy's lemma, that
  is concentration of Lipschitz functions around their medians.
* `TopComb.abs_integral_uniformSphereMeasure_sub_le`: the mean of a function with Lipschitz
  constant `K` differs from every median by at most `4 K √(π / n)`.

## References

* J. Arias-de-Reyna, K. Ball, R. Villa, *Concentration of the distance in finite dimensional normed
  spaces*, Mathematika 45 (1998), 245–252.
* J. Matoušek, *Lectures on Discrete Geometry*, Theorems 14.1.1 and 14.3.2, Lemma 14.1.2,
  Proposition 14.3.3.
-/

@[expose] public section

open MeasureTheory Metric Module ProbabilityTheory TauCeti.Probability

open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace TopComb

/-- The unit sphere of a space of dimension `0` is empty. -/
private theorem isEmpty_sphere {E : Type*} [NormedAddCommGroup E] [Subsingleton E] :
    IsEmpty (sphere (0 : E) 1) := ⟨fun x => by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [Subsingleton.elim (x : E) 0, norm_zero] at h
  exact zero_ne_one h⟩

section Midpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Midpoints of points in two cones** (J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 14.1.2). If `x` and `y` are unit vectors at distance at least `t`, then the midpoint of `a x`
and `b y` has norm at most `1 - t² / 8`, for all `a, b ∈ [0, 1]`. -/
theorem norm_midpoint_smul_le {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hxy : t ≤ ‖x - y‖) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 / 2 : ℝ) • (a • x + b • y)‖ ≤ 1 - t ^ 2 / 8 := by
  have ht2 : t ≤ 2 := hxy.trans ((norm_sub_le x y).trans (by rw [hx, hy]; norm_num))
  have h0 : ‖x + y‖ ≤ 2 * (1 - t ^ 2 / 8) := by
    have h1 := parallelogram_law_with_norm ℝ x y
    rw [hx, hy] at h1
    refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
    nlinarith [mul_self_le_mul_self ht hxy, sq_nonneg (t ^ 2)]
  have key : ∀ {x y : E} {a b : ℝ}, ‖y‖ = 1 → ‖x + y‖ ≤ 2 * (1 - t ^ 2 / 8) → 0 ≤ a → a ≤ b →
      b ≤ 1 → ‖a • x + b • y‖ ≤ 2 * (1 - t ^ 2 / 8) := by
    intro x y a b hy h0 ha hab hb
    have h1 : a • x + b • y = a • (x + y) + (b - a) • y := by module
    have h2 := norm_add_le (a • (x + y)) ((b - a) • y)
    rw [norm_smul, norm_smul, hy, Real.norm_of_nonneg ha, Real.norm_of_nonneg (sub_nonneg.2 hab),
      ← h1] at h2
    have h3 : 1 ≤ 2 * (1 - t ^ 2 / 8) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h0 ha, mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hab)]
  have h1 : ‖a • x + b • y‖ ≤ 2 * (1 - t ^ 2 / 8) := by
    rcases le_total a b with hab | hab
    · exact key hy h0 ha.1 hab hb.2
    · rw [add_comm (a • x)]
      exact key hx (by rwa [add_comm]) hb.1 hab ha.2
  rw [norm_smul]
  norm_num
  linarith

end Midpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The open cone over a measurable subset of the sphere is measurable. -/
private theorem measurableSet_cone {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    MeasurableSet (Set.Ioo (0 : ℝ) 1 • ((↑) '' A : Set E)) := by
  have h : ∀ r : Set.Ioi (0 : ℝ),
      ((↑) '' (homeomorphUnitSphereProd E ⁻¹' A ×ˢ Set.Iio r) : Set E) =
        Set.Ioo (0 : ℝ) r • ((↑) '' A : Set E) := fun r => by
    rw [← Set.image2_smul, Set.image2_image_right, ← Homeomorph.image_symm, Set.image_image,
      ← Set.image_subtype_val_Ioi_Iio, Set.image2_image_left, Set.image2_swap, ← Set.image_prod]
    rfl
  rw [show Set.Ioo (0 : ℝ) 1 • ((↑) '' A : Set E) = _ from (h ⟨1, one_pos⟩).symm]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.2
    ((homeomorphUnitSphereProd E).measurable (hA.prod measurableSet_Iio))

/-- The uniform measure of a subset of the sphere is the normalized volume of the open cone. -/
theorem uniformSphereMeasure_real_mul_volume {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    (uniformSphereMeasure E).real A * volume.real (ball (0 : E) 1) =
      volume.real (Set.Ioo (0 : ℝ) 1 • ((↑) '' A : Set E)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have := isEmpty_sphere (E := E)
    simp [Set.eq_empty_of_isEmpty A]
  have hn : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  have hb : volume.real (ball (0 : E) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne).ne'
  rw [measureReal_def, uniformSphereMeasure_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Measure.toSphere_real_apply_univ,
    measureReal_def _ A, Measure.toSphere_apply' _ hA, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← measureReal_def]
  field_simp

/-- **Two sets on the sphere at positive distance** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 14.1.1 and its proof). If all distances between points of the measurable sets `A` and `B` on
the unit sphere of an `n`-dimensional space are at least `t ≥ 0`, then
`P A * P B ≤ (1 - t² / 8) ^ (2 n)`. -/
theorem uniformSphereMeasure_mul_le {A B : Set (sphere (0 : E) 1)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) (h : ∀ a ∈ A, ∀ b ∈ B, t ≤ dist a b) :
    (uniformSphereMeasure E).real A * (uniformSphereMeasure E).real B ≤
      (1 - t ^ 2 / 8) ^ (2 * finrank ℝ E) := by
  have hnn : 0 ≤ (1 - t ^ 2 / 8) ^ (2 * finrank ℝ E) := by
    rw [pow_mul]
    positivity
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simpa using hnn
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simpa using hnn
  have hnorm : ∀ x : sphere (0 : E) 1, ‖(x : E)‖ = 1 := fun x => mem_sphere_zero_iff_norm.1 x.2
  have ht2 : t ≤ 2 := by
    refine (h a₀ ha₀ b₀ hb₀).trans ?_
    rw [Subtype.dist_eq, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [hnorm, hnorm]; norm_num)
  have hr : 0 ≤ 1 - t ^ 2 / 8 := by nlinarith
  set CA : Set E := Set.Ioo (0 : ℝ) 1 • ((↑) '' A : Set E) with hCA
  set CB : Set E := Set.Ioo (0 : ℝ) 1 • ((↑) '' B : Set E) with hCB
  have hsub : ((1 - 1 / 2 : ℝ) • CA + (1 / 2 : ℝ) • CB) ⊆ closedBall (0 : E) (1 - t ^ 2 / 8) := by
    rintro _ ⟨_, ⟨_, ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, _,
      ⟨_, ⟨b, hb, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have h1 := norm_midpoint_smul_le (hnorm x) (hnorm y) ht
      (by simpa [Subtype.dist_eq, dist_eq_norm] using h x hx y hy)
      (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb)
    rw [mem_closedBall_zero_iff]
    refine le_of_eq_of_le (congrArg _ ?_) h1
    simp only
    rw [smul_add]
    norm_num
  have hBM := TauCeti.volume_rpow_mul_volume_rpow_le (A := CA) (B := CB)
    (measurableSet_cone hB).nullMeasurableSet (θ := 1 / 2) (by norm_num) (by norm_num)
  have h2 := ENNReal.toReal_mono measure_closedBall_lt_top.ne (hBM.trans (measure_mono hsub))
  have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h12, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← measureReal_def,
    ← measureReal_def, ← measureReal_def, ← uniformSphereMeasure_real_mul_volume hA,
    ← uniformSphereMeasure_real_mul_volume hB, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity), Measure.addHaar_real_closedBall _ _ hr] at h2
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h3 := Real.sqrt_le_iff.1 h2
  have h4 : (uniformSphereMeasure E).real A * (uniformSphereMeasure E).real B * V ^ 2 ≤
      (1 - t ^ 2 / 8) ^ (2 * finrank ℝ E) * V ^ 2 := by
    refine le_of_eq_of_le (by ring) (h3.2.trans (le_of_eq ?_))
    rw [mul_pow, ← pow_mul, mul_comm (finrank ℝ E) 2]
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- The bound `(1 - t² / 8) ^ (2 n)` is at most `exp (-n t² / 4)`, if `t² ≤ 8`. -/
theorem one_sub_sq_div_pow_le {t : ℝ} (ht : t ^ 2 ≤ 8) (n : ℕ) :
    (1 - t ^ 2 / 8) ^ (2 * n) ≤ Real.exp (-t ^ 2 * n / 4) := by
  refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg (t ^ 2 / 8)) _).trans
    (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Concentration of measure on the sphere** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 14.1.1). The uniform probability measure on the unit sphere of an `n`-dimensional space has
concentration with the bound `2 exp (-n t² / 4)`. -/
theorem hasConcentration_uniformSphereMeasure :
    HasConcentration (uniformSphereMeasure E) fun t => 2 * Real.exp (-t ^ 2 * finrank ℝ E / 4) := by
  intro A B hA hB hA2 t ht h
  have h1 := uniformSphereMeasure_mul_le hA hB ht h
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simpa using (by positivity)
  obtain ⟨a, ha⟩ : A.Nonempty := by
    by_contra! h0
    norm_num [h0] at hA2
  have ht2 : t ≤ 2 := by
    refine (h a ha b hb).trans ?_
    rw [Subtype.dist_eq, dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.1 a.2, mem_sphere_zero_iff_norm.1 b.2]
    norm_num
  have h2 := one_sub_sq_div_pow_le (t := t) (by nlinarith) (finrank ℝ E)
  nlinarith [mul_le_mul_of_nonneg_right hA2
    (measureReal_nonneg (μ := uniformSphereMeasure E) (s := B))]

variable {f : sphere (0 : E) 1 → ℝ} {K : ℝ≥0} {M : ℝ}

/-- The concentration bound for functions with an arbitrary Lipschitz constant. -/
private theorem exp_div {t : ℝ} {n : ℕ} :
    2 * Real.exp (-(t / K) ^ 2 * n / 4) = 2 * Real.exp (-t ^ 2 * n / (4 * K ^ 2)) := by
  congr 2
  rcases eq_or_ne (K : ℝ) 0 with hK | hK
  · simp [hK]
  · field_simp

/-- **Lévy's lemma**, upper tail (J. Matoušek, *Lectures on Discrete Geometry*, Theorem 14.3.2). Let
`f` be a function on the unit sphere of an `n`-dimensional space with the Lipschitz constant `K`. If
`f ≤ M` with probability at least `1 / 2`, then `f ≥ M + t` with probability at most
`2 exp (-n t² / (4 K²))`. -/
theorem uniformSphereMeasure_add_le (hf : LipschitzWith K f)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | f x ≤ M}) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | M + t ≤ f x} ≤
      2 * Real.exp (-t ^ 2 * finrank ℝ E / (4 * K ^ 2)) := by
  rcases K.2.eq_or_lt with hK | hK
  · have hK' : K = 0 := NNReal.eq hK.symm
    rcases subsingleton_or_nontrivial E with hE | hE
    · have := isEmpty_sphere (E := E)
      simp [Set.eq_empty_of_isEmpty {x | f x ≤ M}] at hM
      norm_num at hM
    · exact measureReal_le_one.trans (by simp [hK'])
  have h := hasConcentration_uniformSphereMeasure.measureReal_add_mul_le hf
    (by exact_mod_cast hK) hM (t := t / K) (by positivity)
  rwa [mul_div_cancel₀ _ (show (K : ℝ) ≠ 0 from hK.ne'), exp_div] at h

/-- **Lévy's lemma**, lower tail (J. Matoušek, *Lectures on Discrete Geometry*, Theorem 14.3.2). If
`f ≥ M` with probability at least `1 / 2`, then `f ≤ M - t` with probability at most
`2 exp (-n t² / (4 K²))`. -/
theorem uniformSphereMeasure_le_sub (hf : LipschitzWith K f)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | M ≤ f x}) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | f x ≤ M - t} ≤
      2 * Real.exp (-t ^ 2 * finrank ℝ E / (4 * K ^ 2)) := by
  have h1 := uniformSphereMeasure_add_le hf.neg (M := -M) (by simpa using hM) ht
  refine le_of_eq_of_le (congrArg _ (Set.ext fun x => ?_)) h1
  simp only [Set.mem_ofPred_eq, Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- **Lévy's lemma**, both tails: `|f - M| ≥ t` with probability at most `4 exp (-n t² / (4 K²))`,
for every median `M` of `f`. -/
theorem uniformSphereMeasure_le_abs_sub (hf : LipschitzWith K f)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | f x ≤ M})
    (hM' : 1 / 2 ≤ (uniformSphereMeasure E).real {x | M ≤ f x}) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {x | t ≤ |f x - M|} ≤
      4 * Real.exp (-t ^ 2 * finrank ℝ E / (4 * K ^ 2)) := by
  have h1 : {x | t ≤ |f x - M|} ⊆ {x | M + t ≤ f x} ∪ {x | f x ≤ M - t} := by
    intro x hx
    rcases le_abs.1 (show t ≤ |f x - M| from hx) with h | h
    · exact .inl (by simp only [Set.mem_ofPred_eq]; linarith)
    · exact .inr (by simp only [Set.mem_ofPred_eq]; linarith)
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  linarith [uniformSphereMeasure_add_le hf hM ht, uniformSphereMeasure_le_sub hf hM' ht]

/-- **Median and mean on the sphere** (J. Matoušek, *Lectures on Discrete Geometry*,
Proposition 14.3.3). The mean of a function with Lipschitz constant `K` on the unit sphere of an
`n`-dimensional space differs from every median by at most `4 K √(π / n)`. -/
theorem abs_integral_uniformSphereMeasure_sub_le [Nontrivial E] (hf : LipschitzWith K f)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | f x ≤ M})
    (hM' : 1 / 2 ≤ (uniformSphereMeasure E).real {x | M ≤ f x}) :
    |∫ x, f x ∂uniformSphereMeasure E - M| ≤ 4 * K * √(Real.pi / finrank ℝ E) := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  have hc : HasConcentration (uniformSphereMeasure E)
      fun t => 2 * Real.exp (-t ^ 2 / (4 / finrank ℝ E)) :=
    hasConcentration_uniformSphereMeasure.mono fun t _ => le_of_eq (by congr 2; field_simp)
  have key : ∀ L : ℝ≥0, 0 < L → K ≤ L →
      |∫ x, f x ∂uniformSphereMeasure E - M| ≤ 4 * L * √(Real.pi / finrank ℝ E) := by
    intro L hL hKL
    refine (hc.abs_integral_sub_le two_pos (by positivity) (hf.weaken hKL) hL hM hM').2.trans
      (le_of_eq ?_)
    rw [show Real.pi * (4 / (finrank ℝ E : ℝ)) = 2 ^ 2 * (Real.pi / finrank ℝ E) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    ring
  have hlim : Filter.Tendsto (fun L : ℝ≥0 => 4 * (L : ℝ) * √(Real.pi / finrank ℝ E))
      (nhdsWithin K (Set.Ioi K)) (nhds (4 * K * √(Real.pi / finrank ℝ E))) :=
    (Continuous.tendsto (by fun_prop) K).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  exact key L (pos_of_gt hL) (le_of_lt hL)

end TopComb
