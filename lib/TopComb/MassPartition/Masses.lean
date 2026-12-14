module

public import TopComb.MassPartition.HalfSpace
public import TopComb.MassPartition.TwoHyperplanes

/-!
# Equipartitions of masses by `k` hyperplanes and the number `Δ(j, k)`

A *mass* on `ℝ^d` is a finite Borel measure for which every affine hyperplane is null
(`IsMass`). Affine hyperplanes `⟪uᵢ, y⟫ = aᵢ` (`uᵢ ≠ 0`, `i < k`) *equipartition* a mass if all
`2^k` open orthants `affineOrthant u a β` have the same measure (`IsEquipartitionK`).
`MassEquipartPropK j k d` says that any `j` masses on `ℝ^d` have a common equipartition by `k`
hyperplanes, and `massDelta j k` is the least such `d`, the number `Δ(j, k)` of the
Grünbaum–Hadwiger–Ramos problem.

The library's equipartition properties `EquipartPropK` (`MomentCurve/AvisRamos.lean`) and
`EquipartProp` (`Defs.lean`) are stated for absolutely continuous probability measures. For
`j ≥ 1` they are equivalent to `MassEquipartPropK` (`massEquipartPropK_iff_equipartPropK`,
`massEquipartPropK_two_iff`): a mass is approximated by the absolutely continuous measures
`smoothMeasure ν n`, the law of `y + z` with `y ∼ ν` and `z` uniform in a ball of radius
`1/(n + 1)`, and a limit of their equipartitions (by compactness of `(S^d)^k`) equipartitions the
mass (`exists_orthant_eq_of_equipartPropK`).

* `ramosBound j k = ⌈j (2^k − 1)/k⌉` and the lower bound of Avis and Ramos,
  `ramosBound_le_massDelta` (from `avis_ramos_measure`);
* `massEquipartPropK_mlvz`: the bound `Δ(2^t + r, k) ≤ 2^{t+k−1} + r` of Mani-Levitska, Vrećica
  and Živaljević, so `massDelta j k` is attained (`massEquipartPropK_massDelta`); `massDelta_zero`:
  `Δ(0, k) = 0`;
* `MassEquipartPropK.mono`: the property is monotone in the dimension, so `massDelta j k` is a
  threshold (`massEquipartPropK_iff_massDelta_le`);
* `massDelta_one`: `Δ(j, 1) = j` (the ham sandwich theorem with the lower bound);
* `massDelta_two_eq_delta2`: `Δ(j, 2)` is the library's `delta2 j`, with the exact values
  `massDelta_two_pow_sub_one`, `massDelta_two_pow`, `massDelta_two_pow_add_one` for
  `j = 2^t − 1, 2^t, 2^t + 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Products

variable {d k : ℕ}

/-! ### Masses and equipartitions -/

/-- A *mass* on `ℝ^d`: a finite Borel measure for which every affine hyperplane is null. -/
def IsMass (μ : Measure (E d)) : Prop :=
  IsFiniteMeasure μ ∧ ∀ u : E d, u ≠ 0 → ∀ a : ℝ, μ {y | inner ℝ u y = a} = 0

/-- The open orthant of the affine hyperplanes `⟪uᵢ, y⟫ = aᵢ` on the side `(-1)^{βᵢ}` of each:
`(-1)^{βᵢ} (⟪uᵢ, y⟫ − aᵢ) > 0` for all `i`. -/
def affineOrthant (u : Fin k → E d) (a : Fin k → ℝ) (β : Fin k → ZMod 2) : Set (E d) :=
  {y | ∀ i, 0 < walshSign (β i) * (inner ℝ (u i) y - a i)}

/-- The affine hyperplanes `⟪uᵢ, y⟫ = aᵢ` (with `uᵢ ≠ 0`) are an *equipartition* of `μ`: all `2^k`
orthants have the same measure. -/
def IsEquipartitionK (μ : Measure (E d)) (u : Fin k → E d) (a : Fin k → ℝ) : Prop :=
  (∀ i, u i ≠ 0) ∧ ∀ β γ, μ (affineOrthant u a β) = μ (affineOrthant u a γ)

/-- Any `j` masses on `ℝ^d` have a common equipartition by `k` affine hyperplanes. -/
def MassEquipartPropK (j k d : ℕ) : Prop :=
  ∀ μ : Fin j → Measure (E d), (∀ l, IsMass (μ l)) →
    ∃ (u : Fin k → E d) (a : Fin k → ℝ), ∀ l, IsEquipartitionK (μ l) u a

/-- `Δ(j, k)`: the least dimension `d` in which any `j` masses have a common equipartition by `k`
affine hyperplanes. Such a dimension exists (`massEquipartPropK_massDelta`). -/
def massDelta (j k : ℕ) : ℕ := sInf {d | MassEquipartPropK j k d}

/-- The lower bound `⌈j (2^k − 1)/k⌉` of Avis and Ramos, conjectured by Ramos to be `Δ(j, k)`. -/
def ramosBound (j k : ℕ) : ℕ := ⌈((j * (2 ^ k - 1) : ℕ) : ℚ) / k⌉₊

/-- For `k ≥ 1`, `⌈j (2^k − 1)/k⌉ ≤ d` exactly when `(2^k − 1) j ≤ k d`. -/
theorem ramosBound_le_iff {j k d : ℕ} (hk : 1 ≤ k) :
    ramosBound j k ≤ d ↔ (2 ^ k - 1) * j ≤ k * d := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rw [ramosBound, Nat.ceil_le, div_le_iff₀ hk', mul_comm (d : ℚ), mul_comm (2 ^ k - 1)]
  exact_mod_cast Iff.rfl

theorem affineOrthant_eq_orthant (u : Fin k → E d) (a : Fin k → ℝ) (β : Fin k → ZMod 2) :
    affineOrthant u a β = orthant (fun i => hypPoint (u i) (a i)) β := by
  ext y
  simp [affineOrthant, orthant, hypValue_hypPoint]

/-- The orthants of `k` oriented hyperplanes do not change when each is scaled by a positive
factor. -/
theorem orthant_smul (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (β : Fin k → ZMod 2) :
    orthant (fun i => c i • x i) β = orthant x β := by
  ext y
  simp only [orthant, mem_ofPred_eq, hypValue_smul]
  refine forall_congr' fun i => ?_
  rw [mul_left_comm, mul_pos_iff_of_pos_left (hc i)]

/-- For a mass, the boundary of an oriented hyperplane of `S^d` (at infinity or not) is null. -/
theorem IsMass.measure_hypValue_eq_zero {μ : Measure (E d)} (hμ : IsMass μ)
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ≠ 0) :
    μ {y | hypValue p y = 0} = 0 := by
  by_cases h0 : hypNormal p = 0
  · have ha : p (Fin.last d) ≠ 0 := (hypNormal_ne_zero_or hp).resolve_left (by simpa using h0)
    rw [show {y | hypValue p y = 0} = ∅ by
      ext y
      simp [hypValue, h0, ha]]
    exact measure_empty
  · convert hμ.2 _ h0 (p (Fin.last d)) using 2
    ext y
    simp [hypValue, sub_eq_zero]

/-- An absolutely continuous finite measure is a mass. -/
theorem isMass_of_absolutelyContinuous {μ : Measure (E d)} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) : IsMass μ :=
  ⟨inferInstance, fun _ hu a => hμ (volume_setOf_inner_eq hu a)⟩

/-! ### The sphere parameters of `HalfSpace.lean`

`HalfSpace.lean` writes a point `u` of `S^d` as the normal `sphereNormal u` and the offset
`sphereOffset u`, and a mass condition as `NullHyperplanes`. These are `hypNormal`, the last
coordinate and `IsMass` of this file, up to the order in `inner`. -/

theorem sphereNormal_eq_hypNormal (u : TopComb.Examples.Sphere d) :
    sphereNormal u = hypNormal (u : EuclideanSpace ℝ (Fin (d + 1))) := by
  ext i
  simp [sphereNormal, hypNormal]

theorem sphereOffset_eq_last (u : TopComb.Examples.Sphere d) :
    sphereOffset u = (u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) := rfl

/-- The positive half-space of a sphere parameter is where `hypValue` is nonnegative. -/
theorem upperHalf_sphere_eq (u : TopComb.Examples.Sphere d) :
    upperHalf (sphereNormal u) (sphereOffset u) = {y | 0 ≤ hypValue (u : E (d + 1)) y} := by
  ext y
  simp [upperHalf, hypValue, sphereNormal_eq_hypNormal, sphereOffset_eq_last, real_inner_comm]

/-- `IsMass` is a finite measure with `NullHyperplanes`. -/
theorem isMass_iff_nullHyperplanes (μ : Measure (E d)) :
    IsMass μ ↔ IsFiniteMeasure μ ∧ NullHyperplanes μ := by
  have h : ∀ (u : E d) (a : ℝ), {y : E d | inner ℝ u y = a} = {y | inner ℝ y u = a} :=
    fun u a => by ext y; simp [real_inner_comm]
  refine and_congr Iff.rfl ⟨fun hμ z hz b => ?_, fun hμ u hu a => ?_⟩
  · rw [← h]; exact hμ z hz b
  · rw [h]; exact hμ u hu a

/-! ### Approximating a mass by absolutely continuous measures -/

/-- The law of `y + z` with `y ∼ ν` and `z` uniform in the ball of radius `1/(n + 1)` around the
origin of `ℝ^d`. -/
def smoothMeasure (ν : Measure (E d)) (n : ℕ) : Measure (E d) :=
  (ν.prod (cond volume (Metric.ball (0 : E d) ((n : ℝ) + 1)⁻¹))).map fun p => p.1 + p.2

theorem measurable_add_pair : Measurable fun p : E d × E d => p.1 + p.2 :=
  (continuous_fst.add continuous_snd).measurable

instance isProbabilityMeasure_smoothMeasure (ν : Measure (E d)) [IsProbabilityMeasure ν]
    (n : ℕ) : IsProbabilityMeasure (smoothMeasure ν n) := by
  unfold smoothMeasure
  infer_instance

theorem smoothMeasure_apply (ν : Measure (E d)) [SFinite ν] (n : ℕ) {A : Set (E d)}
    (hA : MeasurableSet A) :
    smoothMeasure ν n A = ∫⁻ y, cond volume (Metric.ball (0 : E d) ((n : ℝ) + 1)⁻¹)
      {z | y + z ∈ A} ∂ν := by
  rw [smoothMeasure, Measure.map_apply measurable_add_pair hA,
    Measure.prod_apply (measurable_add_pair hA)]
  rfl

theorem smoothMeasure_absolutelyContinuous (ν : Measure (E d)) [SFinite ν] (n : ℕ) :
    smoothMeasure ν n ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [smoothMeasure_apply ν n hA]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  refine cond_absolutelyContinuous ?_
  change volume ((fun z => y + z) ⁻¹' A) = 0
  rw [measure_preimage_add, h0]

/-- If any `j` absolutely continuous probability measures on `ℝ^d` have a common equipartition by
`k` hyperplanes, so do any `j` probability measures for which the hyperplanes are null: a limit of
equipartitions of the smoothed measures `smoothMeasure (ν l) n` works. -/
theorem exists_orthant_eq_of_equipartPropK {j : ℕ} (h : EquipartPropK j k d)
    (ν : Fin j → Measure (E d)) [∀ l, IsProbabilityMeasure (ν l)]
    (hν : ∀ l (p : EuclideanSpace ℝ (Fin (d + 1))), p ≠ 0 → ν l {y | hypValue p y = 0} = 0) :
    ∃ x : Fin k → Examples.Sphere d, ∀ l β,
      ν l (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) = (2 ^ k)⁻¹ := by
  classical
  choose x hx using fun n : ℕ => h (fun l => smoothMeasure (ν l) n) fun l =>
    ⟨inferInstance, smoothMeasure_absolutelyContinuous _ n⟩
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ => trivial
  refine ⟨x₀, fun l β => ?_⟩
  have hx₀ : ∀ i, (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun i h0 => by
    simpa [h0] using (x₀ i).2
  set O := orthant (fun i => (x₀ i : EuclideanSpace ℝ (Fin (d + 1)))) β
  have hconv : Tendsto (fun n => smoothMeasure (ν l) (φ n)
      (orthant (fun i => (x (φ n) i : EuclideanSpace ℝ (Fin (d + 1)))) β)) atTop
      (𝓝 (∫⁻ y, O.indicator 1 y ∂(ν l))) := by
    simp_rw [smoothMeasure_apply _ _ (measurableSet_orthant _ β)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (fun n => ae_of_all _ fun t => prob_le_one) (by simp) ?_
    · exact measurable_measure_prodMk_left (measurable_add_pair (measurableSet_orthant _ β))
    · have hae : ∀ᵐ y ∂(ν l), ∀ i, hypValue (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) y ≠ 0 := by
        rw [ae_all_iff]
        intro i
        exact measure_mono_null (fun y hy => by simpa using hy) (hν l _ (hx₀ i))
      filter_upwards [hae] with y hy
      exact tendsto_cond_ball_orthant hlim hφ.tendsto_atTop hy β
  rw [lintegral_indicator_one (measurableSet_orthant _ β)] at hconv
  exact tendsto_nhds_unique hconv (by simp_rw [hx]; exact tendsto_const_nhds)

/-! ### Equivalence with the properties for absolutely continuous probability measures -/

/-- A common equipartition by `k` hyperplanes of `j` masses gives one, in the language of oriented
hyperplanes of `S^d`, of any `j` absolutely continuous probability measures. -/
theorem MassEquipartPropK.equipartPropK {j : ℕ} (h : MassEquipartPropK j k d) :
    EquipartPropK j k d := by
  intro μ hμ
  have := fun l => (hμ l).1
  obtain ⟨u, a, hua⟩ := h μ fun l => isMass_of_absolutelyContinuous (hμ l).2
  rcases isEmpty_or_nonempty (Fin j) with hj | ⟨⟨l₀⟩⟩
  · refine ⟨fun _ => ⟨EuclideanSpace.single 0 1, by simp⟩, fun l => (IsEmpty.false l).elim⟩
  have hu := (hua l₀).1
  let P : Fin k → EuclideanSpace ℝ (Fin (d + 1)) := fun i => hypPoint (u i) (a i)
  have hP : ∀ i, P i ≠ 0 := fun i h0 => hu i (by
    ext m
    have := congrArg (fun p : EuclideanSpace ℝ (Fin (d + 1)) => p (Fin.castSucc m)) h0
    simpa [P, hypPoint] using this)
  have hpos : ∀ i, 0 < ‖P i‖⁻¹ := fun i => inv_pos.mpr (norm_pos_iff.mpr (hP i))
  refine ⟨fun i => ⟨‖P i‖⁻¹ • P i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hP i))]⟩, fun l β => ?_⟩
  rw [orthant_smul P hpos β, ← affineOrthant_eq_orthant]
  -- all orthants have the same mass `c`, and the masses sum to one
  have hsum : ∑ γ, (μ l).real (affineOrthant u a γ) = 1 := by
    simp_rw [affineOrthant_eq_orthant]
    exact sum_measureReal_orthant (μ := μ l) _ fun i => measure_hypValue_eq_zero (hμ l).2 (hP i)
  have heq : ∀ γ, (μ l).real (affineOrthant u a γ) = (μ l).real (affineOrthant u a β) :=
    fun γ => by rw [measureReal_def, measureReal_def, (hua l).2 γ β]
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hc : (μ l).real (affineOrthant u a β) = ((2 : ℝ) ^ k)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by push_cast at hsum; linarith)
  rw [← ofReal_measureReal (measure_ne_top _ _), hc, ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

/-- Conversely, for `j ≥ 1`, common equipartitions of `j` absolutely continuous probability
measures give common equipartitions of `j` masses. -/
theorem EquipartPropK.massEquipartPropK {j : ℕ} (hj : 1 ≤ j) (h : EquipartPropK j k d) :
    MassEquipartPropK j k d := by
  classical
  intro μ hμ
  have hfin := fun l => (hμ l).1
  -- normalize the masses; a null mass is replaced by the uniform measure on the unit ball
  let ν : Fin j → Measure (E d) := fun l =>
    if μ l univ = 0 then cond volume (Metric.ball (0 : E d) ((0 : ℕ) + 1)⁻¹)
    else (μ l univ)⁻¹ • μ l
  have hν : ∀ l, IsProbabilityMeasure (ν l) := fun l => by
    by_cases h0 : μ l univ = 0
    · simp only [ν, h0, ite_true]; infer_instance
    · simp only [ν, h0, ite_false]
      exact ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0
        (measure_ne_top _ _)]⟩
  have hνnull : ∀ l (p : EuclideanSpace ℝ (Fin (d + 1))), p ≠ 0 →
      ν l {y | hypValue p y = 0} = 0 := fun l p hp => by
    by_cases h0 : μ l univ = 0
    · simp only [ν, h0, ite_true]
      exact measure_hypValue_eq_zero (cond_absolutelyContinuous) hp
    · simp only [ν, h0, ite_false, smul_apply, smul_eq_mul,
        (hμ l).measure_hypValue_eq_zero hp, mul_zero]
  obtain ⟨x, hx⟩ := exists_orthant_eq_of_equipartPropK h ν hνnull
  -- no hyperplane is at infinity: every orthant of the probability measure `ν 0` is nonempty
  have hnorm : ∀ i, hypNormal (x i : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
    intro i h0
    have hx0 : (x i : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun h' => by
      simpa [h'] using (x i).2
    have ha := (hypNormal_ne_zero_or hx0).resolve_left (by simpa using h0)
    -- the side of `x i` containing nothing
    let b : ZMod 2 := if 0 < (x i : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) then 0 else 1
    have hempty : orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) (Pi.single i b) = ∅ :=
      by
      ext y
      simp only [orthant, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      refine ⟨i, ?_⟩
      simp only [Pi.single_eq_same, hypValue, h0, inner_zero_left, zero_sub, b]
      split_ifs with hpos
      · rw [walshSign_zero]; linarith
      · rw [walshSign_one]
        have : (x i : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) ha
        linarith
    have := hx ⟨0, hj⟩ (Pi.single i b)
    rw [hempty, measure_empty] at this
    exact (ENNReal.inv_ne_zero.mpr (by simp)) this.symm
  refine ⟨fun i => hypNormal (x i : EuclideanSpace ℝ (Fin (d + 1))),
    fun i => (x i : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d), fun l => ⟨hnorm, fun β γ => ?_⟩⟩
  have hO : ∀ β, affineOrthant (fun i => hypNormal (x i : EuclideanSpace ℝ (Fin (d + 1))))
      (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) β =
      orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β := fun β => by
    ext y
    simp [affineOrthant, orthant, hypValue]
  rw [hO, hO]
  by_cases h0 : μ l univ = 0
  · rw [measure_mono_null (subset_univ _) h0, measure_mono_null (subset_univ _) h0]
  · have hμl : μ l = μ l univ • ν l := by
      simp only [ν, h0, ite_false, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _),
        one_smul]
    rw [hμl, smul_apply, smul_apply, hx l β, hx l γ]

/-- For `j ≥ 1`, the equipartition property for masses is that for absolutely continuous
probability measures. -/
theorem massEquipartPropK_iff_equipartPropK {j : ℕ} (hj : 1 ≤ j) :
    MassEquipartPropK j k d ↔ EquipartPropK j k d :=
  ⟨MassEquipartPropK.equipartPropK, EquipartPropK.massEquipartPropK hj⟩

/-- For two hyperplanes and `j ≥ 1`, the equipartition property for masses is the library's
`EquipartProp`. -/
theorem massEquipartPropK_two_iff {j : ℕ} (hj : 1 ≤ j) :
    MassEquipartPropK j 2 d ↔ EquipartProp j d :=
  (massEquipartPropK_iff_equipartPropK hj).trans equipartPropK_two_iff

/-! ### Monotonicity in the dimension -/

/-- The first `d` coordinates of a point of `ℝ^{d+m}`. -/
def firstCoords (d m : ℕ) (x : E (d + m)) : E d :=
  WithLp.toLp 2 fun i : Fin d => x (Fin.castAdd m i)

/-- A vector of `ℝ^d` extended by `m` zeros. -/
def padZero (m : ℕ) (u : E d) : E (d + m) :=
  WithLp.toLp 2 (Fin.append u.ofLp fun _ : Fin m => (0 : ℝ))

theorem inner_padZero {m : ℕ} (u : E d) (x : E (d + m)) :
    inner ℝ (padZero m u) x = inner ℝ u (firstCoords d m x) := by
  simp [padZero, firstCoords, PiLp.inner_apply, Fin.sum_univ_add]

theorem padZero_ne_zero {m : ℕ} {u : E d} (hu : u ≠ 0) : padZero m u ≠ 0 := by
  intro h
  apply hu
  ext i
  have hi := congrArg (fun x : E (d + m) => x (Fin.castAdd m i)) h
  simpa [padZero] using hi

theorem measurable_firstCoords (d m : ℕ) : Measurable (firstCoords d m) := by
  unfold firstCoords; fun_prop

/-- The image of a mass under the projection to the first coordinates is a mass. -/
theorem IsMass.map_firstCoords {m : ℕ} {μ : Measure (E (d + m))} (hμ : IsMass μ) :
    IsMass (μ.map (firstCoords d m)) := by
  have := hμ.1
  refine ⟨inferInstance, fun u hu a => ?_⟩
  rw [Measure.map_apply (measurable_firstCoords d m)
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  convert hμ.2 (padZero m u) (padZero_ne_zero hu) a using 2
  ext x
  simp [inner_padZero]

/-- The equipartition property for masses is monotone in the dimension: project to the first `d`
coordinates and lift the hyperplanes. -/
theorem MassEquipartPropK.mono {j D : ℕ} (h : MassEquipartPropK j k d) (hdD : d ≤ D) :
    MassEquipartPropK j k D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdD
  intro μ hμ
  obtain ⟨u, a, hua⟩ := h (fun l => (μ l).map (firstCoords d m)) fun l => (hμ l).map_firstCoords
  have hpre : ∀ β, firstCoords d m ⁻¹' affineOrthant u a β =
      affineOrthant (fun i => padZero m (u i)) a β := fun β => by
    ext x
    simp [affineOrthant, inner_padZero]
  have hmeas : ∀ β, MeasurableSet (affineOrthant u a β) := fun β => by
    rw [affineOrthant_eq_orthant]; exact measurableSet_orthant _ β
  refine ⟨fun i => padZero m (u i), a, fun l => ⟨fun i => padZero_ne_zero ((hua l).1 i),
    fun β γ => ?_⟩⟩
  have := (hua l).2 β γ
  rwa [Measure.map_apply (measurable_firstCoords d m) (hmeas β),
    Measure.map_apply (measurable_firstCoords d m) (hmeas γ), hpre, hpre] at this

/-! ### Existence of `Δ(j, k)` and the lower bound -/

/-- **The bound of Mani-Levitska, Vrećica and Živaljević for masses** (arXiv:math/0310377;
Theorem 3.2 of arXiv:1502.02975): any `2^t + r` masses on `ℝ^{2^{t+k−1}+r}`, `r < 2^t`, have a
common equipartition by `k` hyperplanes. -/
theorem massEquipartPropK_mlvz {t r : ℕ} (hr : r < 2 ^ t) :
    MassEquipartPropK (2 ^ t + r) k (2 ^ (t + k - 1) + r) :=
  EquipartPropK.massEquipartPropK (by have := Nat.one_le_two_pow (n := t); omega)
    fun μ hμ => exists_orthant_equipartition_mlvz hr μ hμ

/-- For `j ≥ 1`, any `j` masses on `ℝ^d`, `d = j + (2^{k−1} − 1) 2^{⌊log₂ j⌋}`, have a common
equipartition by `k` hyperplanes; in particular `Δ(j, k)` exists. -/
theorem exists_massEquipartPropK {j : ℕ} (hj : 1 ≤ j) : ∃ d, MassEquipartPropK j k d := by
  have h1 := Nat.pow_log_le_self 2 (show j ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) j
  have hr : j - 2 ^ Nat.log 2 j < 2 ^ Nat.log 2 j := by rw [pow_succ] at h2; omega
  have := massEquipartPropK_mlvz (k := k) hr
  rw [show 2 ^ Nat.log 2 j + (j - 2 ^ Nat.log 2 j) = j by omega] at this
  exact ⟨_, this⟩

/-- For `j ≥ 1` the equipartition property holds in dimension `Δ(j, k)`. -/
theorem massEquipartPropK_massDelta {j : ℕ} (hj : 1 ≤ j) :
    MassEquipartPropK j k (massDelta j k) :=
  Nat.sInf_mem (s := {d | MassEquipartPropK j k d}) (exists_massEquipartPropK hj)

/-- `Δ(j, k)` is a threshold: for `j ≥ 1`, the equipartition property holds in dimension `d`
exactly when `d ≥ Δ(j, k)`. -/
theorem massEquipartPropK_iff_massDelta_le {j : ℕ} (hj : 1 ≤ j) :
    MassEquipartPropK j k d ↔ massDelta j k ≤ d :=
  ⟨fun h => Nat.sInf_le h, fun h => (massEquipartPropK_massDelta hj).mono h⟩

/-- With no masses the equipartition property holds in every dimension. -/
theorem massEquipartPropK_zero (k d : ℕ) : MassEquipartPropK 0 k d :=
  fun _ _ => ⟨0, 0, fun l => l.elim0⟩

/-- `Δ(0, k) = 0`. -/
theorem massDelta_zero (k : ℕ) : massDelta 0 k = 0 :=
  Nat.le_zero.mp (Nat.sInf_le (massEquipartPropK_zero k 0))

/-- **The lower bound of Avis and Ramos** for masses: if any `j` masses on `ℝ^d` have a common
equipartition by `k` hyperplanes, then `(2^k − 1) j ≤ k d`. -/
theorem MassEquipartPropK.avis_ramos {j : ℕ} (h : MassEquipartPropK j k d) :
    (2 ^ k - 1) * j ≤ k * d :=
  avis_ramos_measure h.equipartPropK

/-- **The lower bound of Avis and Ramos**, `Δ(j, k) ≥ ⌈j (2^k − 1)/k⌉` for `k ≥ 1`. -/
theorem ramosBound_le_massDelta (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ramosBound j k ≤ massDelta j k := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [ramosBound]
  · exact (ramosBound_le_iff hk).mpr (massEquipartPropK_massDelta hj).avis_ramos

/-- `massDelta j k` equals `v` as soon as the property holds in dimension `v` and `v` is at most the
bound of Avis and Ramos. -/
theorem massDelta_eq_of_le_ramosBound {j k v : ℕ} (hk : 1 ≤ k) (h : MassEquipartPropK j k v)
    (hv : v ≤ ramosBound j k) : massDelta j k = v :=
  le_antisymm (Nat.sInf_le h) (hv.trans (ramosBound_le_massDelta j hk))

/-! ### One hyperplane -/

/-- **The ham sandwich theorem** for masses: any `j` masses on `ℝ^j` are bisected by one affine
hyperplane. -/
theorem massEquipartPropK_ham_sandwich {j : ℕ} (hj : 1 ≤ j) : MassEquipartPropK j 1 j := by
  have h1 := Nat.pow_log_le_self 2 (show j ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) j
  have hr : j - 2 ^ Nat.log 2 j < 2 ^ Nat.log 2 j := by rw [pow_succ] at h2; omega
  have := massEquipartPropK_mlvz (k := 1) hr
  rwa [Nat.add_sub_cancel, show 2 ^ Nat.log 2 j + (j - 2 ^ Nat.log 2 j) = j by omega] at this

/-- `Δ(j, 1) = j` for `j ≥ 1`. -/
theorem massDelta_one {j : ℕ} (hj : 1 ≤ j) : massDelta j 1 = j :=
  massDelta_eq_of_le_ramosBound le_rfl (massEquipartPropK_ham_sandwich hj) (by simp [ramosBound])

/-! ### Two hyperplanes -/

/-- For `j ≥ 1`, `Δ(j, 2)` is the library's `delta2 j`. -/
theorem massDelta_two_eq_delta2 {j : ℕ} (hj : 1 ≤ j) : massDelta j 2 = delta2 j := by
  unfold massDelta delta2
  congr 1
  ext d
  exact massEquipartPropK_two_iff hj

theorem ramosBound_two (j : ℕ) : ramosBound j 2 = (3 * j + 1) / 2 := by
  refine le_antisymm ((ramosBound_le_iff (by norm_num)).mpr (by omega)) ?_
  by_contra hlt
  push Not at hlt
  have := (ramosBound_le_iff (j := j) (d := ramosBound j 2) (by norm_num)).mp le_rfl
  omega

/-- `Δ(2^t, 2) = ⌈3·2^t/2⌉`, for every `t` (Theorem 1.5(ii) of arXiv:1509.02959 for `t ≥ 1`, the
bound of Mani-Levitska, Vrećica and Živaljević for `t = 0`). -/
theorem massDelta_two_pow (t : ℕ) : massDelta (2 ^ t) 2 = ramosBound (2 ^ t) 2 := by
  rw [massDelta_two_eq_delta2 Nat.one_le_two_pow, ramosBound_two]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine le_antisymm (Nat.sInf_le (equipartProp_mlvz le_rfl)) ?_
    have := three_mul_le_delta2 (m := 1) le_rfl
    simp only [pow_zero]
    omega
  · rw [delta2_two_pow ht]
    have hp : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
    omega

/-- `Δ(2^t + 1, 2) = ⌈3(2^t + 1)/2⌉`, for every `t` (Theorem 1.5(iii) of arXiv:1509.02959 for
`t ≥ 2`, the bound of Mani-Levitska, Vrećica and Živaljević for `t ≤ 1`). -/
theorem massDelta_two_pow_add_one (t : ℕ) : massDelta (2 ^ t + 1) 2 = ramosBound (2 ^ t + 1) 2 := by
  rw [massDelta_two_eq_delta2 (Nat.le_add_left 1 _), ramosBound_two]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have := massDelta_two_pow 1
    rw [massDelta_two_eq_delta2 (by norm_num), ramosBound_two] at this
    simpa using this
  · rw [delta2_two_pow_add_one ht]
    have hp : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
    omega

/-- `Δ(2^t − 1, 2) = ⌈3(2^t − 1)/2⌉` for `t ≥ 1` (the bound of Mani-Levitska, Vrećica and
Živaljević, arXiv:math/0310377, Theorem 39). -/
theorem massDelta_two_pow_sub_one {t : ℕ} (ht : 1 ≤ t) :
    massDelta (2 ^ t - 1) 2 = ramosBound (2 ^ t - 1) 2 := by
  have hp : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
  rw [massDelta_two_eq_delta2 (by omega), ramosBound_two, delta2_two_pow_sub_one ht]
  omega

end TopComb.MassPartition
