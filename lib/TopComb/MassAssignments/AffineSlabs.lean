module

public import TopComb.MassAssignments.AffineSlabFunctions
public import TopComb.MassAssignments.WedgeSubspaces

/-!
# Equipartitions by pairs of parallel hyperplanes

Let `A` be a Euclidean space of dimension `d ≥ 1`. For a unit vector `e` and `a ≤ b`, possibly
infinite, let `slab e a b` be the closed region `{x | a ≤ ⟪x, e⟫ ≤ b}` between two hyperplanes with
the normal `e`.

* `TopComb.MassAssignments.exists_slab_setIntegral_eq`: for at most `d + 1` integrable functions on
  `A` some region between two parallel hyperplanes, or half space, contains half of each integral;
* `TopComb.MassAssignments.exists_parallel_hyperplanes`: for at most `d + 1` integrable functions
  with compact support there are two distinct parallel hyperplanes such that the region between them
  contains half of each integral;
* `TopComb.MassAssignments.exists_slab_measure_eq`: the theorem of Soberón and Takahashi, for at
  most `d + 1` finite measures on `A` such that all hyperplanes are null sets;
  `TopComb.MassAssignments.exists_slab_measure_le` is a form for arbitrary finite measures;
* `TopComb.MassAssignments.exists_slabs_setIntegral_eq`,
  `TopComb.MassAssignments.exists_slabs_measure_le`: the same for `k` pairs of parallel hyperplanes
  and `j ≤ ι_k(d + 2, …, d + 2)` functions or measures; in
  `TopComb.MassAssignments.exists_slabs_two_pow_add` the condition is `j = 2 ^ t + r`, `r < 2 ^ t`,
  and `d + 1 ≥ 2 ^ (t + k - 1) + r`.

Without compact supports a half space can be necessary, for instance on the line for the uniform
density on `[0, 1]` and a density that is positive everywhere and has half of its integral over
`(1 / 2, ∞)` and less than half of its integral over `[0, 1]`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Section 9.
* P. Soberón, Y. Takahashi, *Lifting methods in mass partition problems*, Int. Math. Res. Not. IMRN.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module Function
open scoped RealInnerProductSpace ENNReal

namespace TopComb.MassAssignments

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {k j : ℕ}

omit [FiniteDimensional ℝ A] in
theorem measurableSet_slab (e : A) (a b : EReal) : MeasurableSet (slab e a b) :=
  have h : Measurable fun x : A => ((⟪x, e⟫ : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp (continuous_id.inner continuous_const).measurable
  (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)

omit [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
/-- The part of a closed region that is not in the open region lies on two hyperplanes. -/
theorem ae_mem_openSlab_iff [MeasurableSpace A] {ν : Measure A} {e : A}
    (hν : ∀ c : ℝ, ν {x | ⟪x, e⟫ = c} = 0) (a b : EReal) :
    ∀ᵐ x ∂ν, x ∈ openSlab e a b ↔ x ∈ slab e a b := by
  have h (c : EReal) : ∀ᵐ x ∂ν, ((⟪x, e⟫ : ℝ) : EReal) ≠ c := by
    rw [ae_iff]
    simp only [not_not]
    induction c with
    | bot => simp
    | top => simp
    | coe c => simpa only [EReal.coe_eq_coe_iff] using hν c
  filter_upwards [h a, h b] with x h1 h2
  refine ⟨fun hx => openSlab_subset_slab e a b hx, fun hx => ?_⟩
  by_contra h3
  exact (eq_or_eq_of_mem_slab hx h3).elim h1 h2

/-- Affine hyperplanes are null sets of the Lebesgue measure. -/
theorem volume_setOf_inner_left_eq {e : A} (he : e ≠ 0) (c : ℝ) :
    volume {x : A | ⟪x, e⟫ = c} = 0 := by
  have h1 : (volume : Measure A) ((ℝ ∙ e)ᗮ : Submodule ℝ A) = 0 :=
    Measure.addHaar_submodule _ _ fun h => by
      have h2 : e ∈ (ℝ ∙ e)ᗮ := h ▸ Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_self_eq_zero] at h2
      exact he h2
  rcases Set.eq_empty_or_nonempty {x : A | ⟪x, e⟫ = c} with h | ⟨x₀, hx₀⟩
  · rw [h, measure_empty]
  rw [← h1, ← measure_preimage_add_right volume x₀]
  congr 1
  ext x
  have hx₀' : ⟪x₀, e⟫ = c := hx₀
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, mem_preimage,
    mem_ofPred_eq, inner_add_left, hx₀', add_eq_right]

/-! ### Regions defined by several pairs of parallel hyperplanes -/

omit [MeasurableSpace A] [BorelSpace A] in
/-- The hypotheses on the subspaces `0 ⊕ ℝ` of `A ⊕ ℝ`. -/
theorem verticalLine_ne_top (hd : 0 < finrank ℝ A) : verticalLine A ≠ ⊤ := fun h => by
  have h1 := finrank_verticalLine A
  rw [h, finrank_top, finrank_withLp_prod_real] at h1
  omega

omit [MeasurableSpace A] [BorelSpace A] in
theorem eulerPowNotMem_of_le_iota (hk : 0 < k) (hj : j ≤ iota fun _ : Fin k => finrank ℝ A + 2) :
    EulerPowNotMem (fun _ : Fin k => finrank ℝ (WithLp 2 (A × ℝ)) + 1) j := by
  rw [finrank_withLp_prod_real]
  exact (eulerPowNotMem_iff_le_iota hk fun _ => Nat.succ_pos _).2 hj

/-- The case of finite measures of `exists_slabs_setIntegral_eq`. -/
theorem exists_slabs_setIntegral_eq_of_isFiniteMeasure (hk : 0 < k) (hd : 0 < finrank ℝ A)
    (hj : j ≤ iota fun _ : Fin k => finrank ℝ A + 2) {ν : Measure A} [IsFiniteMeasure ν]
    (hν : ∀ e : A, e ≠ 0 → ∀ c : ℝ, ν {x | ⟪x, e⟫ = c} = 0) {ψ : Fin j → A → ℝ}
    (hψ : ∀ i, Integrable (ψ i) ν) :
    ∃ (e : Fin k → A) (a b : Fin k → EReal),
      (∀ r, ‖e r‖ = 1 ∧ a r ≤ b r ∧ a r ≠ ⊤ ∧ b r ≠ ⊥) ∧ ∀ i (T : Set (Fin k)),
        ∫ x in {x | ∀ r, x ∈ slab (e r) (a r) (b r) ↔ r ∈ T}, ψ i x ∂ν =
          1 / 2 ^ k * ∫ x, ψ i x ∂ν := by
  have hne {v : WithLp 2 (ℝ × WithLp 2 (A × ℝ))} (hv : ‖v‖ = 1) : v ≠ 0 := fun h => by
    rw [h, norm_zero] at hv
    exact zero_ne_one hv
  have he0 {e : A} (he : ‖e‖ = 1) : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  obtain ⟨U, v, hU, hφ⟩ := exists_setIntegral_wedges_eq (μ := ν) continuous_affinePoint
    (fun _ : Fin k => verticalLine A) (fun _ => verticalLine_ne_top hd)
    (fun r U v hU h2 hv hv1 => by
      rw [finrank_verticalLine] at h2
      obtain ⟨e, he, a, b, -, -, -, σ, h3, h4⟩ := exists_slab_of_wedgeFun hU h2 hv (hne hv1)
      filter_upwards [ae_mem_openSlab_iff (hν e (he0 he)) a b] with x hx h0
      by_cases h : x ∈ slab e a b
      · have := h3 x (hx.2 h)
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this
      · have := h4 x h
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this)
    (eulerPowNotMem_of_le_iota hk hj) hψ
  choose e he a b hab ha hb σ h3 h4 using fun r =>
    exists_slab_of_wedgeFun (hU r).1 (by rw [(hU r).2.1, finrank_verticalLine]) (hU r).2.2.1
      (hne (hU r).2.2.2)
  refine ⟨e, a, b, fun r => ⟨he r, hab r, ha r, hb r⟩, fun i T => ?_⟩
  classical
  rw [← hφ i fun r => if r ∈ T then σ r else -σ r]
  refine setIntegral_congr_set ?_
  filter_upwards [ae_all_iff.2 fun r => ae_mem_openSlab_iff (hν (e r) (he0 (he r))) (a r) (b r)]
    with x hx
  refine forall_congr' fun r => ?_
  by_cases h : x ∈ slab (e r) (a r) (b r)
  · have h5 := h3 r x ((hx r).2 h)
    by_cases hr : r ∈ T
    · simp only [h, hr, ite_true]
      exact iff_of_true trivial h5
    · simp only [h, hr, ite_false, iff_false, not_true_eq_false, false_iff, not_lt]
      rw [Units.val_neg, Int.cast_neg, neg_mul]
      linarith
  · have h5 := h4 r x h
    by_cases hr : r ∈ T
    · simp only [h, hr, ite_true, iff_true, false_iff, not_lt]
      exact h5.le
    · simp only [h, hr, ite_false, iff_self, true_iff]
      rw [Units.val_neg, Int.cast_neg, neg_mul]
      linarith

/-- **Several pairs of parallel hyperplanes.** Let `A` be a Euclidean space of dimension `d ≥ 1`
with a measure `ν` such that all affine hyperplanes are null sets, for instance the Lebesgue
measure. Let `k ≥ 1` and `j ≤ ι_k(d + 2, …, d + 2)`. For `j` integrable functions on `A` there are
unit vectors `e 1, …, e k` and `a r ≤ b r`, possibly infinite, such that for each function the
integrals over the `2 ^ k` sets that are defined by the closed regions `{x | a r ≤ ⟪x, e r⟫ ≤ b r}`
and their complements are equal.

This is the affine form of the theorem on wedges in Section 9 of P. V. M. Blagojević, M. C. Crabb,
*Many partitions of mass assignments*, Doc. Math. 30 (2025). -/
theorem exists_slabs_setIntegral_eq (hk : 0 < k) (hd : 0 < finrank ℝ A)
    (hj : j ≤ iota fun _ : Fin k => finrank ℝ A + 2) {ν : Measure A}
    (hν : ∀ e : A, e ≠ 0 → ∀ c : ℝ, ν {x | ⟪x, e⟫ = c} = 0) {ψ : Fin j → A → ℝ}
    (hψ : ∀ i, Integrable (ψ i) ν) :
    ∃ (e : Fin k → A) (a b : Fin k → EReal),
      (∀ r, ‖e r‖ = 1 ∧ a r ≤ b r ∧ a r ≠ ⊤ ∧ b r ≠ ⊥) ∧ ∀ i (T : Set (Fin k)),
        ∫ x in {x | ∀ r, x ∈ slab (e r) (a r) (b r) ↔ r ∈ T}, ψ i x ∂ν =
          1 / 2 ^ k * ∫ x, ψ i x ∂ν := by
  -- The finite measure with the density `f = ∑ |ψ i|`.
  let ψ' (i : Fin j) : A → ℝ := (hψ i).1.mk (ψ i)
  have hψ'm (i) : Measurable (ψ' i) := (hψ i).1.stronglyMeasurable_mk.measurable
  have hψ' (i) : ψ i =ᵐ[ν] ψ' i := (hψ i).1.ae_eq_mk
  let f (x : A) : NNReal := ∑ i, ‖ψ' i x‖₊
  have hf : Measurable f := Finset.measurable_sum _ fun i _ => (hψ'm i).nnNorm
  let μ : Measure A := ν.withDensity fun x => (f x : ℝ≥0∞)
  have hfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    simp only [f, ENNReal.ofNNReal_finsetSum]
    rw [lintegral_finsetSum _ fun i _ => (hψ'm i).nnNorm.coe_nnreal_ennreal]
    exact ENNReal.sum_ne_top.2 fun i _ => ((integrable_congr (hψ' i)).1 (hψ i)).2.ne
  let Φ (i : Fin j) (x : A) : ℝ := ψ' i x / f x
  have hΦf (i : Fin j) (x : A) : f x • Φ i x = ψ' i x := by
    change (f x : ℝ) * (ψ' i x / f x) = ψ' i x
    by_cases h : (f x : ℝ) = 0
    · have h1 : ‖ψ' i x‖₊ ≤ f x := Finset.single_le_sum (f := fun i => ‖ψ' i x‖₊)
        (fun _ _ => zero_le) (Finset.mem_univ i)
      have h2 : ‖ψ' i x‖₊ = 0 := le_antisymm (h1.trans (NNReal.coe_eq_zero.1 h).le) zero_le
      rw [nnNorm_eq_zero.1 h2, zero_div, mul_zero]
    · exact mul_div_cancel₀ _ h
  have hΦ (i : Fin j) : Integrable (Φ i) μ := by
    rw [integrable_withDensity_iff_integrable_smul hf]
    simp only [hΦf]
    exact (integrable_congr (hψ' i)).1 (hψ i)
  have hint (i : Fin j) {S : Set A} (hS : MeasurableSet S) :
      ∫ x in S, Φ i x ∂μ = ∫ x in S, ψ i x ∂ν := by
    rw [setIntegral_withDensity_eq_setIntegral_smul hf _ hS]
    simp only [hΦf]
    exact (setIntegral_congr_ae hS ((hψ' i).mono fun x hx _ => hx)).symm
  obtain ⟨e, a, b, he, h⟩ := exists_slabs_setIntegral_eq_of_isFiniteMeasure hk hd hj (ν := μ)
    (fun e he c => withDensity_absolutelyContinuous _ _ (hν e he c)) hΦ
  refine ⟨e, a, b, he, fun i T => ?_⟩
  have hm : MeasurableSet {x | ∀ r, x ∈ slab (e r) (a r) (b r) ↔ r ∈ T} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun r => ?_
    by_cases hr : r ∈ T
    · simp only [hr, iff_true]
      exact measurableSet_slab _ _ _
    · simp only [hr, iff_false]
      exact (measurableSet_slab _ _ _).compl
  have h1 := h i T
  rw [hint i hm, ← setIntegral_univ (f := Φ i), hint i MeasurableSet.univ, setIntegral_univ] at h1
  exact h1

/-- **Several pairs of parallel hyperplanes and finite measures.** Let `A` be a Euclidean space of
dimension `d ≥ 1`, let `k ≥ 1` and `j ≤ ι_k(d + 2, …, d + 2)`. For `j` finite Borel measures on `A`
there are unit vectors `e 1, …, e k` and `a r ≤ b r`, possibly infinite, such that for each measure
the `2 ^ k` sets that are defined by the open regions `{x | a r < ⟪x, e r⟫ < b r}` and the
complements of the closed regions have at most the part `2 ^ (-k)` of the measure of `A`. -/
theorem exists_slabs_measure_le (hk : 0 < k) (hd : 0 < finrank ℝ A)
    (hj : j ≤ iota fun _ : Fin k => finrank ℝ A + 2) (μ : Fin j → Measure A)
    [∀ i, IsFiniteMeasure (μ i)] :
    ∃ (e : Fin k → A) (a b : Fin k → EReal),
      (∀ r, ‖e r‖ = 1 ∧ a r ≤ b r ∧ a r ≠ ⊤ ∧ b r ≠ ⊥) ∧ ∀ i (T : Set (Fin k)),
        μ i {x | ∀ r, (r ∈ T → x ∈ openSlab (e r) (a r) (b r)) ∧
          (r ∉ T → x ∉ slab (e r) (a r) (b r))} ≤ μ i univ / 2 ^ k := by
  obtain ⟨U, v, hU, hφ⟩ := exists_measure_wedges_le μ continuous_affinePoint
    (fun _ : Fin k => verticalLine A) (fun _ => verticalLine_ne_top hd)
    (eulerPowNotMem_of_le_iota hk hj)
  choose e he a b hab ha hb σ h3 h4 using fun r =>
    exists_slab_of_wedgeFun (hU r).1 (by rw [(hU r).2.1, finrank_verticalLine]) (hU r).2.2.1
      (fun h => by
        have := (hU r).2.2.2
        rw [h, norm_zero] at this
        exact zero_ne_one this)
  refine ⟨e, a, b, fun r => ⟨he r, hab r, ha r, hb r⟩, fun i T => ?_⟩
  classical
  refine (measure_mono ?_).trans (hφ i fun r => if r ∈ T then σ r else -σ r)
  intro x hx r
  by_cases hr : r ∈ T
  · simp only [hr, ite_true]
    exact h3 r x ((hx r).1 hr)
  · simp only [hr, ite_false]
    have h5 := h4 r x ((hx r).2 hr)
    rw [Units.val_neg, Int.cast_neg, neg_mul]
    linarith

/-- **`k` pairs of parallel hyperplanes for `2 ^ t + r` functions.** Let `A` be a Euclidean space of
dimension `d ≥ 1` with a measure such that all affine hyperplanes are null sets, let `k ≥ 1`,
`0 ≤ r < 2 ^ t` and `d + 1 ≥ 2 ^ (t + k - 1) + r`. For `2 ^ t + r` integrable functions on `A` there
are `k` closed regions between parallel hyperplanes, or half spaces, such that for each function the
integrals over the `2 ^ k` sets defined by these regions and their complements are equal. -/
theorem exists_slabs_two_pow_add {t r : ℕ} (hk : 0 < k) (hd : 0 < finrank ℝ A) (hr : r < 2 ^ t)
    (h : 2 ^ (t + k - 1) + r ≤ finrank ℝ A + 1) {ν : Measure A}
    (hν : ∀ e : A, e ≠ 0 → ∀ c : ℝ, ν {x | ⟪x, e⟫ = c} = 0) {ψ : Fin (2 ^ t + r) → A → ℝ}
    (hψ : ∀ i, Integrable (ψ i) ν) :
    ∃ (e : Fin k → A) (a b : Fin k → EReal),
      (∀ r, ‖e r‖ = 1 ∧ a r ≤ b r ∧ a r ≠ ⊤ ∧ b r ≠ ⊥) ∧ ∀ i (T : Set (Fin k)),
        ∫ x in {x | ∀ r, x ∈ slab (e r) (a r) (b r) ↔ r ∈ T}, ψ i x ∂ν =
          1 / 2 ^ k * ∫ x, ψ i x ∂ν :=
  exists_slabs_setIntegral_eq hk hd (two_pow_add_le_iota hk hr fun _ => by omega) hν hψ

/-! ### One pair of parallel hyperplanes -/

omit [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
theorem le_iota_one (hj : j ≤ finrank ℝ A + 1) :
    j ≤ iota fun _ : Fin 1 => finrank ℝ A + 2 := by
  rwa [iota_one (Nat.succ_pos _)]

/-- **One pair of parallel hyperplanes.** Let `A` be a Euclidean space of dimension `d ≥ 1` with a
measure `ν` such that all affine hyperplanes are null sets, for instance the Lebesgue measure. For
at most `d + 1` integrable functions on `A` there are a unit vector `e` and `a ≤ b`, possibly
infinite, such that for each function the integral over `{x | a ≤ ⟪x, e⟫ ≤ b}` is half of the
integral over `A`. If one of the integrals over `A` is not zero, then `a < b`, and the region is not
the whole space. -/
theorem exists_slab_setIntegral_eq (hd : 0 < finrank ℝ A) (hj : j ≤ finrank ℝ A + 1)
    {ν : Measure A} (hν : ∀ e : A, e ≠ 0 → ∀ c : ℝ, ν {x | ⟪x, e⟫ = c} = 0)
    {ψ : Fin j → A → ℝ} (hψ : ∀ i, Integrable (ψ i) ν) :
    ∃ (e : A) (a b : EReal), ‖e‖ = 1 ∧ a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧
      (∀ i, ∫ x in slab e a b, ψ i x ∂ν = 1 / 2 * ∫ x, ψ i x ∂ν) ∧
        ((∃ i, ∫ x, ψ i x ∂ν ≠ 0) → a < b ∧ ¬ (a = ⊥ ∧ b = ⊤)) := by
  obtain ⟨e, a, b, he, h⟩ := exists_slabs_setIntegral_eq one_pos hd (le_iota_one hj) hν hψ
  obtain ⟨he, hab, ha, hb⟩ := he 0
  have key (i : Fin j) : ∫ x in slab (e 0) (a 0) (b 0), ψ i x ∂ν = 1 / 2 * ∫ x, ψ i x ∂ν := by
    have h1 := h i univ
    rw [pow_one] at h1
    rw [← h1]
    congr 2
    ext x
    simp
  refine ⟨e 0, a 0, b 0, he, hab, ha, hb, key, fun ⟨i, hi⟩ => ⟨lt_of_le_of_ne hab fun h1 => hi ?_,
    fun ⟨h1, h2⟩ => hi ?_⟩⟩
  · -- For `a = b` the region is a hyperplane.
    have h2 : ν (slab (e 0) (a 0) (b 0)) = 0 := by
      refine measure_mono_null (fun x hx => ?_)
        (hν (e 0) (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)) (a 0).toReal)
      have h3 : ((⟪x, e 0⟫ : ℝ) : EReal) = a 0 := le_antisymm (h1 ▸ hx.2) hx.1
      rw [mem_ofPred_eq, ← h3, EReal.toReal_coe]
    have h3 := key i
    rw [setIntegral_measure_zero _ h2] at h3
    linarith
  · have h2 : slab (e 0) (a 0) (b 0) = univ := by
      ext x
      simp [mem_slab, h1, h2]
    have h3 := key i
    rw [h2, setIntegral_univ] at h3
    linarith

/-- **Two parallel hyperplanes** (P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass
assignments*, Doc. Math. 30 (2025), Section 9; P. Soberón, Y. Takahashi, *Lifting methods in mass
partition problems*). Let `A` be a Euclidean space of dimension `d ≥ 1` with a measure `ν` such that
all affine hyperplanes are null sets, for instance the Lebesgue measure. For at most `d + 1`
integrable functions on `A` with compact supports there are a unit vector `e` and real numbers
`a < b` such that for each function the integral over the closed region between the hyperplanes
`⟪x, e⟫ = a` and `⟪x, e⟫ = b` is half of the integral over `A`. -/
theorem exists_parallel_hyperplanes (hd : 0 < finrank ℝ A) (hj : j ≤ finrank ℝ A + 1)
    {ν : Measure A} (hν : ∀ e : A, e ≠ 0 → ∀ c : ℝ, ν {x | ⟪x, e⟫ = c} = 0)
    {ψ : Fin j → A → ℝ} (hψ : ∀ i, Integrable (ψ i) ν) (hc : ∀ i, HasCompactSupport (ψ i)) :
    ∃ (e : A) (a b : ℝ), ‖e‖ = 1 ∧ a < b ∧
      ∀ i, ∫ x in {x | a ≤ ⟪x, e⟫ ∧ ⟪x, e⟫ ≤ b}, ψ i x ∂ν = 1 / 2 * ∫ x, ψ i x ∂ν := by
  obtain ⟨e, a, b, he, -, ha, hb, h, h'⟩ := exists_slab_setIntegral_eq hd hj hν hψ
  -- A bound for the values of `⟪x, e⟫` on the supports.
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i x, ψ i x ≠ 0 → |⟪x, e⟫| ≤ R := by
    have h1 (i : Fin j) : ∃ R : ℝ, ∀ x, ψ i x ≠ 0 → |⟪x, e⟫| ≤ R := by
      obtain ⟨R, hR⟩ := (hc i).isBounded.exists_norm_le
      refine ⟨R, fun x hx => (abs_real_inner_le_norm x e).trans ?_⟩
      rw [he, mul_one]
      exact hR x (subset_tsupport _ hx)
    choose R hR using h1
    refine ⟨∑ i, |R i|, fun i x hx => ((hR i x hx).trans (le_abs_self _)).trans ?_⟩
    exact Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hsub (x : A) (i : Fin j) (hx : ψ i x ≠ 0) : -R ≤ ⟪x, e⟫ ∧ ⟪x, e⟫ ≤ R := abs_le.1 (hR i x hx)
  -- Regions that agree on the supports.
  have hcongr (i : Fin j) {S S' : Set A} (hS : MeasurableSet S) (hS' : MeasurableSet S')
      (hSS : ∀ x, ψ i x ≠ 0 → (x ∈ S ↔ x ∈ S')) :
      ∫ x in S, ψ i x ∂ν = ∫ x in S', ψ i x ∂ν := by
    classical
    rw [← integral_indicator hS, ← integral_indicator hS']
    refine congrArg _ (funext fun x => ?_)
    by_cases hx : ψ i x = 0
    · simp [indicator_apply, hx]
    · simp only [indicator_apply, hSS x hx]
  by_cases h0 : ∃ i, ∫ x, ψ i x ∂ν ≠ 0
  · obtain ⟨hab, hne⟩ := h' h0
    -- Infinite endpoints are replaced by real numbers outside of `[-R, R]`.
    obtain ⟨a', b', hab', hS⟩ : ∃ a' b' : ℝ, a' < b' ∧ ∀ ξ : ℝ, -R ≤ ξ → ξ ≤ R →
        ((a ≤ ξ ∧ (ξ : EReal) ≤ b) ↔ (a' ≤ ξ ∧ ξ ≤ b')) := by
      induction a with
      | top => exact absurd rfl ha
      | bot =>
        induction b with
        | bot => exact absurd rfl hb
        | top => exact absurd ⟨rfl, rfl⟩ hne
        | coe b =>
          refine ⟨min (b - 1) (-R), b, (min_le_left _ _).trans_lt (by linarith),
            fun ξ h1 h2 => ?_⟩
          rw [EReal.coe_le_coe_iff]
          exact ⟨fun h3 => ⟨(min_le_right _ _).trans h1, h3.2⟩, fun h3 => ⟨bot_le, h3.2⟩⟩
      | coe a =>
        induction b with
        | bot => exact absurd rfl hb
        | top =>
          refine ⟨a, max (a + 1) R, lt_of_lt_of_le (by linarith) (le_max_left _ _),
            fun ξ h1 h2 => ?_⟩
          rw [EReal.coe_le_coe_iff]
          exact ⟨fun h3 => ⟨h3.1, h2.trans (le_max_right _ _)⟩, fun h3 => ⟨h3.1, le_top⟩⟩
        | coe b =>
          refine ⟨a, b, EReal.coe_lt_coe_iff.1 hab, fun ξ _ _ => ?_⟩
          rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    refine ⟨e, a', b', he, hab', fun i => ?_⟩
    rw [← h i, ← slab_coe]
    refine hcongr i (measurableSet_slab _ _ _) (measurableSet_slab _ _ _) fun x hx => ?_
    rw [slab_coe]
    exact (hS _ (hsub x i hx).1 (hsub x i hx).2).symm
  · -- All integrals are zero: a region that does not meet the supports.
    push Not at h0
    refine ⟨e, R + 1, R + 2, he, by linarith, fun i => ?_⟩
    rw [h0 i, mul_zero, ← slab_coe, hcongr i (measurableSet_slab _ _ _) MeasurableSet.empty
      fun x hx => ?_, setIntegral_empty]
    rw [slab_coe]
    refine iff_of_false (fun h1 => ?_) (notMem_empty x)
    have := h1.1
    have := (hsub x i hx).2
    linarith

/-- **Two parallel hyperplanes, for continuous functions with compact support**, in the form of
Section 9 of P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30
(2025): for `n ≥ 2` and `n` such functions on a Euclidean space of dimension `n - 1` there are two
distinct parallel hyperplanes such that the closed region between them contains half of the
integral of each function. -/
theorem exists_parallel_hyperplanes_of_continuous {n : ℕ} (hn : 2 ≤ n) (hA : finrank ℝ A = n - 1)
    {ψ : Fin n → A → ℝ} (hψ : ∀ i, Continuous (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i)) :
    ∃ (e : A) (a b : ℝ), ‖e‖ = 1 ∧ a < b ∧
      ∀ i, ∫ x in {x | a ≤ ⟪x, e⟫ ∧ ⟪x, e⟫ ≤ b}, ψ i x = 1 / 2 * ∫ x, ψ i x :=
  exists_parallel_hyperplanes (by omega) (by omega) (fun _ he c => volume_setOf_inner_left_eq he c)
    (fun i => (hψ i).integrable_of_hasCompactSupport (hc i)) hc

/-- **Arbitrary finite measures and two parallel hyperplanes.** Let `A` be a Euclidean space of
dimension `d ≥ 1`. For at most `d + 1` finite Borel measures on `A` there are a unit vector `e` and
`a ≤ b`, possibly infinite, such that for each measure the open region `{x | a < ⟪x, e⟫ < b}` and
the complement of the closed region `{x | a ≤ ⟪x, e⟫ ≤ b}` have at most half of the measure
of `A`. -/
theorem exists_slab_measure_le (hd : 0 < finrank ℝ A) (hj : j ≤ finrank ℝ A + 1)
    (μ : Fin j → Measure A) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ (e : A) (a b : EReal), ‖e‖ = 1 ∧ a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧
      ∀ i, μ i (openSlab e a b) ≤ μ i univ / 2 ∧ μ i (slab e a b)ᶜ ≤ μ i univ / 2 := by
  obtain ⟨e, a, b, he, h⟩ := exists_slabs_measure_le one_pos hd (le_iota_one hj) μ
  obtain ⟨he, hab, ha, hb⟩ := he 0
  refine ⟨e 0, a 0, b 0, he, hab, ha, hb, fun i => ⟨?_, ?_⟩⟩
  · rw [← pow_one (2 : ℝ≥0∞)]
    refine (measure_mono ?_).trans (h i univ)
    intro x hx r
    rw [Subsingleton.elim r 0]
    exact ⟨fun _ => hx, fun h1 => absurd (mem_univ _) h1⟩
  · rw [← pow_one (2 : ℝ≥0∞)]
    refine (measure_mono ?_).trans (h i ∅)
    intro x hx r
    rw [Subsingleton.elim r 0]
    exact ⟨fun h1 => absurd h1 (notMem_empty _), fun _ => hx⟩

/-- **The theorem of Soberón and Takahashi** (P. Soberón, Y. Takahashi, *Lifting methods in mass
partition problems*; P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc.
Math. 30 (2025), Section 9). Let `A` be a Euclidean space of dimension `d ≥ 1`. For at most `d + 1`
finite Borel measures on `A` such that all affine hyperplanes are null sets, there are a unit vector
`e` and `a ≤ b`, possibly infinite, such that the region `{x | a ≤ ⟪x, e⟫ ≤ b}` has exactly half of
each measure. If one of the measures is not zero, then `a < b`, and the region is not the whole
space. -/
theorem exists_slab_measure_eq (hd : 0 < finrank ℝ A) (hj : j ≤ finrank ℝ A + 1)
    (μ : Fin j → Measure A) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i, ∀ e : A, e ≠ 0 → ∀ c : ℝ, μ i {x | ⟪x, e⟫ = c} = 0) :
    ∃ (e : A) (a b : EReal), ‖e‖ = 1 ∧ a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧
      (∀ i, μ i (slab e a b) = μ i univ / 2) ∧ ((∃ i, μ i ≠ 0) → a < b ∧ ¬ (a = ⊥ ∧ b = ⊤)) := by
  obtain ⟨e, a, b, he, hab, ha, hb, h⟩ := exists_slab_measure_le hd hj μ
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  have h1 (i) : μ i (slab e a b) = μ i univ / 2 := by
    have h2 : μ i (slab e a b) ≤ μ i univ / 2 := by
      rw [← measure_congr (Filter.eventuallyEqSet_iff.2 (ae_mem_openSlab_iff (hμ i e he0) a b))]
      exact (h i).1
    refine le_antisymm h2 ?_
    have h3 := measure_add_measure_compl (μ := μ i) (measurableSet_slab e a b)
    by_contra h4
    have h5 : μ i univ < μ i univ / 2 + μ i univ / 2 := by
      conv_lhs => rw [← h3]
      exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) (not_le.1 h4) (h i).2
    rw [ENNReal.add_halves] at h5
    exact lt_irrefl _ h5
  have h0 {i} (hi : μ i ≠ 0) : μ i univ / 2 ≠ 0 := by
    simpa using Measure.measure_univ_ne_zero.2 hi
  refine ⟨e, a, b, he, hab, ha, hb, h1, fun ⟨i, hi⟩ => ⟨lt_of_le_of_ne hab fun h2 => h0 hi ?_,
    fun ⟨h2, h3⟩ => ?_⟩⟩
  · rw [← h1 i]
    refine measure_mono_null (fun x hx => ?_) (hμ i e he0 a.toReal)
    have h3 : ((⟪x, e⟫ : ℝ) : EReal) = a := le_antisymm (h2 ▸ hx.2) hx.1
    rw [mem_ofPred_eq, ← h3, EReal.toReal_coe]
  · have h4 : slab e a b = univ := by
      ext x
      simp [mem_slab, h2, h3]
    have h5 := h1 i
    rw [h4] at h5
    exact (ENNReal.half_lt_self (Measure.measure_univ_ne_zero.2 hi) (measure_ne_top _ _)).ne' h5

end TopComb.MassAssignments
