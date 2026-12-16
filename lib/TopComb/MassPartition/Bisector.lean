module

public import TopComb.MassPartition.Scheme
public import TopComb.MassPartition.StandardGaussian

/-!
# Bisecting hyperplanes of a mass in a given direction

The affine hyperplane `⟪y, u⟫ = a` *bisects* a measure `μ` on `ℝ^d` if its two closed half-spaces
have the same mass (`IsBisector`, that is `halfDiff μ u a = 0`). For a mass `μ` and a direction
`u ≠ 0`:

* bisecting hyperplanes exist (`IsMass.exists_isBisector`, by the intermediate value theorem),
  and `bisector μ u` is the offset of one of them (`IsMass.isBisector_bisector`); the bisectors
  with normal `-u` are those with normal `u` and opposite offset (`isBisector_neg_iff`);
* if every direction has a unique bisector (`HasUniqueBisectors`), the offset `bisector μ u` is
  odd in `u` (`HasUniqueBisectors.bisector_neg`) and depends continuously on `u ≠ 0`
  (`HasUniqueBisectors.continuousOn_bisector`);
* a mass plus a positive multiple of the standard Gaussian has unique bisectors
  (`hasUniqueBisectors_add_smul_stdGaussian`). Hence, if any `j` masses on `ℝ^d` whose first mass
  has unique bisectors have a common equipartition by `k` hyperplanes, then any `j` masses do
  (`massEquipartPropK_of_hasUniqueBisectors`): a limit of equipartitions of the perturbed masses
  works.

Used for Section 7 of arXiv:1502.02975 (`papers/1502.02975`), where the configuration space of
Ramos uses the unique bisector of the first mass in every direction.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace TopComb.MassPartition

open TopComb.Gaussian

variable {d : ℕ}

/-! ### Bisecting hyperplanes -/

/-- The affine hyperplane `⟪y, u⟫ = a` *bisects* `μ`: its two closed half-spaces have the same
mass. -/
def IsBisector (μ : Measure (E d)) (u : E d) (a : ℝ) : Prop :=
  halfDiff μ u a = 0

/-- `μ` has a unique bisecting hyperplane with normal `u` for every direction `u ≠ 0`. -/
def HasUniqueBisectors (μ : Measure (E d)) : Prop :=
  ∀ u : E d, u ≠ 0 → ∃! a, IsBisector μ u a

/-- The offset `a` of a bisecting hyperplane `⟪y, u⟫ = a` of `μ` (a choice; for a mass and
`u ≠ 0` it bisects, `IsMass.isBisector_bisector`). -/
def bisector (μ : Measure (E d)) (u : E d) : ℝ :=
  Classical.epsilon (IsBisector μ u)

theorem isBisector_neg_iff {μ : Measure (E d)} {u : E d} {a : ℝ} :
    IsBisector μ (-u) (-a) ↔ IsBisector μ u a := by
  simp [IsBisector, halfDiff_neg]

/-- The difference of the two half-space masses decreases with the offset. -/
theorem antitone_halfDiff (μ : Measure (E d)) [IsFiniteMeasure μ] (u : E d) :
    Antitone (halfDiff μ u) := by
  intro a b hab
  have h₁ : μ.real (upperHalf u b) ≤ μ.real (upperHalf u a) :=
    measureReal_mono fun x hx => by
      simp only [upperHalf, mem_ofPred_eq] at hx ⊢
      linarith
  have h₂ : μ.real (lowerHalf u a) ≤ μ.real (lowerHalf u b) :=
    measureReal_mono fun x hx => by
      simp only [lowerHalf, mem_ofPred_eq] at hx ⊢
      linarith
  simp only [halfDiff]
  linarith

/-- For a mass, the difference of the two half-space masses is jointly continuous in the normal
`u ≠ 0` and the offset. -/
theorem IsMass.continuousOn_halfDiff {μ : Measure (E d)} (hμ : IsMass μ) :
    ContinuousOn (fun p : E d × ℝ => halfDiff μ p.1 p.2) {p | p.1 ≠ 0} := by
  have := hμ.1
  have hnull := ((isMass_iff_nullHyperplanes μ).1 hμ).2
  rw [continuousOn_iff_continuous_domRestrict]
  have hup := continuous_measureReal_setOf_forall_nonneg μ (ι := Unit)
    (fun _ (p : {p : E d × ℝ | p.1 ≠ 0}) x => inner ℝ x p.1.1 - p.1.2)
    (fun _ => by
      change Continuous fun q : {p : E d × ℝ | p.1 ≠ 0} × E d => inner ℝ q.2 q.1.1.1 - q.1.1.2
      fun_prop)
    (fun p _ => hnull.null_inner_sub _ _ (Or.inl p.2))
  have hlow := continuous_measureReal_setOf_forall_nonneg μ (ι := Unit)
    (fun _ (p : {p : E d × ℝ | p.1 ≠ 0}) x => p.1.2 - inner ℝ x p.1.1)
    (fun _ => by
      change Continuous fun q : {p : E d × ℝ | p.1 ≠ 0} × E d => q.1.1.2 - inner ℝ q.2 q.1.1.1
      fun_prop)
    (fun p _ => by
      refine measure_mono_null (fun x hx => ?_) (hnull.null_inner_sub p.1.1 p.1.2 (Or.inl p.2))
      simp only [mem_ofPred_eq] at hx ⊢
      linarith)
  refine (hup.sub hlow).congr fun p => ?_
  simp [halfDiff, upperHalf, lowerHalf, sub_nonneg]

/-- For a mass and `u ≠ 0`, the difference of the two half-space masses is continuous in the
offset. -/
theorem IsMass.continuous_halfDiff_offset {μ : Measure (E d)} (hμ : IsMass μ) {u : E d}
    (hu : u ≠ 0) : Continuous (halfDiff μ u) :=
  hμ.continuousOn_halfDiff.comp_continuous (Continuous.prodMk_right u) fun _ => hu

/-- Far enough in the direction `-u`, the upper half-space carries at least half of a mass. -/
theorem IsMass.exists_halfDiff_nonneg {μ : Measure (E d)} (hμ : IsMass μ) {u : E d}
    (hu : u ≠ 0) : ∃ a, 0 ≤ halfDiff μ u a := by
  have := hμ.1
  have hnull := ((isMass_iff_nullHyperplanes μ).1 hμ).2
  by_cases h0 : μ univ = 0
  · refine ⟨0, ?_⟩
    simp [halfDiff, measureReal_def, measure_mono_null (subset_univ _) h0]
  have hmono : Monotone fun n : ℕ => upperHalf u (-(n : ℝ)) := fun m n hmn x hx => by
    simp only [upperHalf, mem_ofPred_eq] at hx ⊢
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    linarith
  have hU : (⋃ n : ℕ, upperHalf u (-(n : ℝ))) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (-inner ℝ x u)
    exact ⟨n, by simp only [upperHalf, mem_ofPred_eq]; linarith⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at ht
  have hlt : μ univ / 2 < μ univ := ENNReal.half_lt_self h0 (measure_ne_top _ _)
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
  refine ⟨-(n : ℝ), ?_⟩
  rw [halfDiff_eq_twice_centered hnull (Or.inl hu)]
  have hr := (ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _)).2 hn
  rw [ENNReal.toReal_div] at hr
  simp only [ENNReal.toReal_ofNat] at hr
  rw [measureReal_def, measureReal_def]
  linarith

/-- **Bisecting hyperplanes exist**: a mass has a bisecting hyperplane with any normal `u ≠ 0`. -/
theorem IsMass.exists_isBisector {μ : Measure (E d)} (hμ : IsMass μ) {u : E d} (hu : u ≠ 0) :
    ∃ a, IsBisector μ u a := by
  obtain ⟨a₁, h₁⟩ := hμ.exists_halfDiff_nonneg hu
  obtain ⟨a₂, h₂⟩ := hμ.exists_halfDiff_nonneg (neg_ne_zero.2 hu)
  have h₂' : halfDiff μ u (-a₂) ≤ 0 := by
    have := halfDiff_neg μ (-u) a₂
    rw [neg_neg] at this
    linarith
  obtain ⟨a, ha⟩ := intermediate_value_univ (-a₂) a₁ (hμ.continuous_halfDiff_offset hu)
    ⟨h₂', h₁⟩
  exact ⟨a, ha⟩

theorem IsMass.isBisector_bisector {μ : Measure (E d)} (hμ : IsMass μ) {u : E d} (hu : u ≠ 0) :
    IsBisector μ u (bisector μ u) :=
  Classical.epsilon_spec (hμ.exists_isBisector hu)

/-! ### Unique bisectors -/

section Unique

variable {μ : Measure (E d)}

theorem HasUniqueBisectors.eq_bisector (h : HasUniqueBisectors μ) (hμ : IsMass μ) {u : E d}
    (hu : u ≠ 0) {a : ℝ} (ha : IsBisector μ u a) : a = bisector μ u :=
  (h u hu).unique ha (hμ.isBisector_bisector hu)

/-- With unique bisectors, the bisector with normal `-u` is that with normal `u`, with opposite
orientation. -/
theorem HasUniqueBisectors.bisector_neg (h : HasUniqueBisectors μ) (hμ : IsMass μ) {u : E d}
    (hu : u ≠ 0) : bisector μ (-u) = -bisector μ u :=
  ((h.eq_bisector hμ (neg_ne_zero.2 hu)
    (isBisector_neg_iff.2 (hμ.isBisector_bisector hu)))).symm

/-- **Continuity of the bisector**: if a mass has a unique bisecting hyperplane in every
direction, its offset depends continuously on the normal `u ≠ 0`. -/
theorem HasUniqueBisectors.continuousOn_bisector (h : HasUniqueBisectors μ) (hμ : IsMass μ) :
    ContinuousOn (bisector μ) {u | u ≠ 0} := by
  have := hμ.1
  intro u₀ hu₀
  have hS : ∀ c : ℝ, ContinuousWithinAt (fun u => halfDiff μ u c) {u | u ≠ 0} u₀ := fun c =>
    (hμ.continuousOn_halfDiff.comp (Continuous.prodMk_left c).continuousOn
      fun _ hu => hu) u₀ hu₀
  have h0 : halfDiff μ u₀ (bisector μ u₀) = 0 := hμ.isBisector_bisector hu₀
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hpos : 0 < halfDiff μ u₀ c := by
      refine lt_of_le_of_ne (h0 ▸ antitone_halfDiff μ u₀ hc.le) fun he => hc.ne ?_
      exact h.eq_bisector hμ hu₀ he.symm
    filter_upwards [(hS c).eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with u hu hu0
    by_contra hle
    have h1 : halfDiff μ u (bisector μ u) = 0 := hμ.isBisector_bisector hu0
    have := antitone_halfDiff μ u (not_lt.1 hle)
    linarith
  · have hneg : halfDiff μ u₀ c < 0 := by
      refine lt_of_le_of_ne (h0 ▸ antitone_halfDiff μ u₀ hc.le) fun he => hc.ne' ?_
      exact h.eq_bisector hμ hu₀ he
    filter_upwards [(hS c).eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with u hu hu0
    by_contra hle
    have h1 : halfDiff μ u (bisector μ u) = 0 := hμ.isBisector_bisector hu0
    have := antitone_halfDiff μ u (not_lt.1 hle)
    linarith

end Unique

/-! ### Perturbation by the standard Gaussian -/

/-- The difference of the two half-space masses of the standard Gaussian, through the standard
normal distribution function. -/
theorem halfDiff_stdGaussian {u : E d} (hu : u ≠ 0) (a : ℝ) :
    halfDiff (stdGaussian (E d)) u a = 1 - 2 * cdf (gaussianReal 0 1) (a / ‖u‖) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnull : NullHyperplanes (stdGaussian (E d)) := fun z hz b => by
    convert stdGaussian_hyperplane_null hz b using 2
    ext x
    simp [real_inner_comm]
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hset : lowerHalf u a = (fun x => inner ℝ e x) ⁻¹' Iic (a / ‖u‖) := by
    ext x
    simp only [lowerHalf, mem_ofPred_eq, mem_preimage, mem_Iic, e, real_inner_smul_left,
      real_inner_comm u x]
    rw [show ‖u‖⁻¹ * inner ℝ u x = inner ℝ u x / ‖u‖ by rw [div_eq_mul_inv, mul_comm],
      div_le_div_iff_of_pos_right hn]
  have hlow : (stdGaussian (E d)).real (lowerHalf u a) = cdf (gaussianReal 0 1) (a / ‖u‖) := by
    rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, stdGaussian_map_inner he,
      cdf_eq_real]
  have hsum := measure_upperHalf_add_lowerHalf hnull (b := a) (Or.inl hu)
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hsum hlow ⊢
  simp only [halfDiff, measureReal_def]
  linarith

/-- For the standard Gaussian, the difference of the two half-space masses is strictly
decreasing in the offset. -/
theorem strictAnti_halfDiff_stdGaussian {u : E d} (hu : u ≠ 0) :
    StrictAnti (halfDiff (stdGaussian (E d)) u) := by
  intro a b hab
  rw [halfDiff_stdGaussian hu, halfDiff_stdGaussian hu]
  have := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right hab (norm_pos_iff.mpr hu))
  linarith

/-- A mass plus a multiple of the standard Gaussian is a mass. -/
theorem IsMass.add_smul_stdGaussian {ν : Measure (E d)} (hν : IsMass ν) (c : ℝ≥0) :
    IsMass (ν + c • stdGaussian (E d)) := by
  have := hν.1
  refine ⟨inferInstance, fun u hu a => ?_⟩
  simp [hν.2 u hu a, stdGaussian_hyperplane_null hu a]

theorem measureReal_add_smul_stdGaussian (ν : Measure (E d)) [IsFiniteMeasure ν] (c : ℝ≥0)
    (s : Set (E d)) :
    (ν + c • stdGaussian (E d)).real s = ν.real s + c * (stdGaussian (E d)).real s := by
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_nnreal_smul_apply]

/-- **Unique bisectors after perturbation**: a mass plus a positive multiple of the standard
Gaussian has a unique bisecting hyperplane in every direction. -/
theorem hasUniqueBisectors_add_smul_stdGaussian {ν : Measure (E d)} (hν : IsMass ν) {c : ℝ≥0}
    (hc : c ≠ 0) : HasUniqueBisectors (ν + c • stdGaussian (E d)) := by
  have := hν.1
  intro u hu
  obtain ⟨a, ha⟩ := (hν.add_smul_stdGaussian c).exists_isBisector hu
  refine ⟨a, ha, fun b hb => ?_⟩
  have hsum : ∀ t, halfDiff (ν + c • stdGaussian (E d)) u t =
      halfDiff ν u t + c * halfDiff (stdGaussian (E d)) u t := fun t => by
    simp only [halfDiff, measureReal_add_smul_stdGaussian]
    ring
  have hc' : (0 : ℝ) < c := by positivity
  have hsa : StrictAnti (halfDiff (ν + c • stdGaussian (E d)) u) := by
    intro s t hst
    rw [hsum, hsum]
    have h1 := antitone_halfDiff ν u hst.le
    have h2 := strictAnti_halfDiff_stdGaussian hu hst
    nlinarith
  exact hsa.injective (hb.trans ha.symm)

/-- **Reduction to unique bisectors.** For `d ≥ 1` and `j ≥ 1`: if any `j` masses on `ℝ^d` whose
first mass has a unique bisecting hyperplane in every direction have a common equipartition by `k`
hyperplanes, then any `j` masses on `ℝ^d` do. Add `(n + 1)⁻¹` times the standard Gaussian to the
first mass and take a limit of the equipartitions in `(S^d)^k`. -/
theorem massEquipartPropK_of_hasUniqueBisectors {j k : ℕ} [NeZero j] (hd : 1 ≤ d)
    (h : ∀ μ : Fin j → Measure (E d), (∀ l, IsMass (μ l)) → HasUniqueBisectors (μ 0) →
      ∃ (u : Fin k → E d) (a : Fin k → ℝ), ∀ l, IsEquipartitionK (μ l) u a) :
    MassEquipartPropK j k d := by
  intro μ hμ
  have := fun l => (hμ l).1
  set γ := stdGaussian (E d)
  set c : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹ with hcdef
  have hc : ∀ n, c n ≠ 0 := fun n => by simp [c]
  have hν : ∀ n l, IsMass (Function.update μ 0 (μ 0 + c n • γ) l) := fun n l => by
    rcases eq_or_ne l 0 with rfl | hl
    · simpa using (hμ 0).add_smul_stdGaussian (c n)
    · simpa [Function.update_of_ne hl] using hμ l
  have hx : ∀ n, ∃ x : Fin k → Examples.Sphere d,
      testMap (Function.update μ 0 (μ 0 + c n • γ)) x = 0 := fun n => by
    obtain ⟨u, a, hua⟩ := h _ (hν n)
      (by simpa using hasUniqueBisectors_add_smul_stdGaussian (hμ 0) (hc n))
    exact exists_testMap_eq_zero_of_isEquipartitionK (hν n) (hua 0).1 hua
  choose x hx using hx
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ => trivial
  have h1 : Tendsto (fun n => testMap μ (x (φ n))) atTop (𝓝 (testMap μ x₀)) :=
    ((continuousOn_univ.1 (isWkMapOn_testMap (k := k) hμ).continuousOn).tendsto x₀).comp hlim
  have h2 : Tendsto (fun n => testMap μ (x (φ n))) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun β => ?_
    rcases eq_or_ne l 0 with rfl | hl
    · have hval : ∀ n, testMap μ (x n) 0 β = -(c n : ℝ) *
          (γ.real (orthant (fun i => (x n i : EuclideanSpace ℝ (Fin (d + 1)))) β) -
            γ.real univ / 2 ^ k) := fun n => by
        have := congrFun (congrFun (hx n) 0) β
        simp only [testMap, Function.update_self, γ, measureReal_add_smul_stdGaussian,
          Pi.zero_apply] at this ⊢
        linear_combination this
      have hbound : ∀ n, ‖testMap μ (x n) 0 β‖ ≤ (c n : ℝ) := fun n => by
        have hO1 : γ.real (orthant (fun i => (x n i : EuclideanSpace ℝ (Fin (d + 1)))) β) ≤ 1 :=
          measureReal_le_one
        have hO0 : 0 ≤ γ.real (orthant (fun i => (x n i : EuclideanSpace ℝ (Fin (d + 1)))) β) :=
          measureReal_nonneg
        have hu1 : γ.real univ = 1 := by simp [measureReal_def]
        have hk : (1 : ℝ) / 2 ^ k ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact one_le_pow₀ (by norm_num)
        have hk0 : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
        rw [hval, Real.norm_eq_abs, abs_mul, abs_neg, NNReal.abs_eq, hu1]
        refine mul_le_of_le_one_right (c n).2 (abs_le.2 ⟨by linarith, by linarith⟩)
      have hc0 : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        refine this.congr fun n => ?_
        simp [c, one_div]
      exact squeeze_zero_norm (fun n => hbound (φ n)) (hc0.comp hφ.tendsto_atTop)
    · have hz : ∀ n, testMap μ (x n) l β = 0 := fun n => by
        have := congrFun (congrFun (hx n) l) β
        simpa [testMap, Function.update_of_ne hl] using this
      simp only [hz]
      exact tendsto_const_nhds
  exact exists_isEquipartitionK_of_testMap_eq_zero hd hμ (tendsto_nhds_unique h1 h2)

end TopComb.MassPartition
