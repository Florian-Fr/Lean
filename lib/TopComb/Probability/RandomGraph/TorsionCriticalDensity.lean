module

public import TopComb.Probability.RandomGraph.TorsionPentagonDimensionTwo
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Torsion away from the critical density of the homology in the top degree

Let `d ≥ 2`. The critical density `c_d^*` for the appearance of large homology in degree `d` in the
random complex `Y_d(n, c / n)` is `-log t / (1 - t)^d`, where `t` is the unique root in `(0, 1)` of
`(d + 1) (1 - t) + (1 + d t) log t = 0`. Łuczak and Peled (*Integral homology of random simplicial
complexes*, Section 4) conjectured that `H_{d-1}(Y_d(n, p); ℤ)` is torsion-free with high
probability whenever `n p` stays away from `c_d^*`.

* `existsUnique_criticalRoot`: the root exists and is unique; `criticalRoot_lt`: it is smaller than
  `1 / d²`;
* `criticalDensity_le`: `c_d^* ≤ 4 (d + 1) / 3`, and hence `c_d^* < 5 (d² - 1)`;
  `criticalDensity_two_lt`: `c_2^* < 100`;
* `not_torsionConfinement`: this statement does not hold in any dimension `d ≥ 2`; the sequences
  `p = c / n` with fixed `c > 5 (d² - 1)` are counterexamples (`not_tendsto_torsionFree`);
* `tendsto_torsionFree_zero`: for `d ≥ 3` and `n p → ∞` with `n p ≤ a log n`, `a < (d - 2) / 5`, the
  probability that the group is torsion-free tends to zero.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology TopComb.Expansion TopComb.RandomGraph

namespace TopComb.LinialMeshulam

/-- The equation `(d + 1) (1 - t) + (1 + d t) log t = 0` for a number `t` in `(0, 1)`. -/
def IsCriticalRoot (d : ℕ) (t : ℝ) : Prop :=
  t ∈ Set.Ioo (0 : ℝ) 1 ∧ (d + 1) * (1 - t) + (1 + d * t) * Real.log t = 0

/-- The unique root `t_d^*` in `(0, 1)` of `(d + 1) (1 - t) + (1 + d t) log t = 0`, for `d ≥ 2`; see
`existsUnique_criticalRoot`. -/
def criticalRoot (d : ℕ) : ℝ := sInf {t | IsCriticalRoot d t}

/-- The critical density `c_d^* = -log t / (1 - t)^d`, where `t` is the critical root. -/
def criticalDensity (d : ℕ) : ℝ := -Real.log (criticalRoot d) / (1 - criticalRoot d) ^ d

section Root

variable {d : ℕ}

/-- The critical equation, divided by `1 + d t`. -/
private def rootFun (d : ℕ) (t : ℝ) : ℝ := (d + 1) * (1 - t) / (1 + d * t) + Real.log t

private theorem isCriticalRoot_iff {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    IsCriticalRoot d t ↔ rootFun d t = 0 := by
  have h : 0 < 1 + (d : ℝ) * t := by have := ht.1; positivity
  have h1 : (d + 1) * (1 - t) + (1 + d * t) * Real.log t = (1 + d * t) * rootFun d t := by
    rw [rootFun, mul_add, mul_div_cancel₀ _ h.ne']
  rw [IsCriticalRoot, and_iff_right ht, h1, mul_eq_zero, or_iff_right h.ne']

private theorem hasDerivAt_rootFun {t : ℝ} (ht : 0 < t) :
    HasDerivAt (rootFun d) ((1 - t) * (1 - d ^ 2 * t) / (t * (1 + d * t) ^ 2)) t := by
  have h : 1 + (d : ℝ) * t ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (d + 1) * (1 - t)) ((d + 1) * -1) t :=
    ((hasDerivAt_id t).const_sub 1).const_mul _
  have h2 : HasDerivAt (fun t : ℝ => 1 + d * t) (d * 1) t :=
    ((hasDerivAt_id t).const_mul _).const_add 1
  refine ((h1.div h2 h).add (Real.hasDerivAt_log ht.ne')).congr_deriv ?_
  field_simp
  ring

private theorem continuousOn_rootFun {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t) :
    ContinuousOn (rootFun d) s := fun t ht =>
  (hasDerivAt_rootFun (hs t ht)).continuousAt.continuousWithinAt

private theorem rootFun_strictMonoOn (hd : 2 ≤ d) :
    StrictMonoOn (rootFun d) (Set.Ioc 0 (1 / (d : ℝ) ^ 2)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (continuousOn_rootFun fun t ht => ht.1)
    fun t ht => ?_
  rw [interior_Ioc] at ht
  rw [(hasDerivAt_rootFun ht.1).deriv]
  have h0 := ht.1
  have h1 : (d : ℝ) ^ 2 * t < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < d ^ 2)).1 ht.2
    linarith
  have h2 : t < 1 := by nlinarith
  have h3 : 0 < (1 - t) * (1 - d ^ 2 * t) := mul_pos (by linarith) (by linarith)
  positivity

private theorem rootFun_strictAntiOn (hd : 2 ≤ d) :
    StrictAntiOn (rootFun d) (Set.Icc (1 / (d : ℝ) ^ 2) 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 1 / (d : ℝ) ^ 2 := by positivity
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuousOn_rootFun fun t ht => hpos.trans_le ht.1) fun t ht => ?_
  rw [interior_Icc] at ht
  have h0 := hpos.trans ht.1
  rw [(hasDerivAt_rootFun h0).deriv]
  have h1 : 1 < (d : ℝ) ^ 2 * t := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < d ^ 2)).1 ht.1
    linarith
  have h3 : (1 - t) * (1 - d ^ 2 * t) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [ht.2]) (by linarith)
  exact div_neg_of_neg_of_pos h3 (by positivity)

private theorem rootFun_pos (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Set.Ico (1 / (d : ℝ) ^ 2) 1) :
    0 < rootFun d t := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 / (d : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h := rootFun_strictAntiOn hd ⟨ht.1, ht.2.le⟩ ⟨h1, le_rfl⟩ ht.2
  simpa [rootFun] using h

/-- For `d ≥ 2` the equation `(d + 1) (1 - t) + (1 + d t) log t = 0` has exactly one root in the
interval `(0, 1)`. -/
theorem existsUnique_criticalRoot (hd : 2 ≤ d) : ∃! t, IsCriticalRoot d t := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have h1 : 1 / (d : ℝ) ^ 2 < 1 := by
    rw [div_lt_one hsq]; nlinarith
  have hroot {t : ℝ} (ht : IsCriticalRoot d t) : t ∈ Set.Ioc 0 (1 / (d : ℝ) ^ 2) := by
    refine ⟨ht.1.1, ?_⟩
    by_contra h
    exact (rootFun_pos hd ⟨(not_le.1 h).le, ht.1.2⟩).ne' ((isCriticalRoot_iff ht.1).1 ht)
  let s : ℝ := min (Real.exp (-(d + 1))) (1 / (d : ℝ) ^ 2)
  have hs0 : 0 < s := lt_min (Real.exp_pos _) (by positivity)
  have hs1 : s < 1 := (min_le_right _ _).trans_lt h1
  have hs : rootFun d s < 0 := by
    have h2 : Real.log s ≤ -(d + 1) := by
      rw [Real.log_le_iff_le_exp hs0]; exact min_le_left _ _
    have h3 : (d + 1) * (1 - s) / (1 + d * s) < d + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have h4 : 0 < (d : ℝ) * s := by positivity
      nlinarith
    rw [rootFun]
    linarith
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (min_le_right _ _ : s ≤ 1 / (d : ℝ) ^ 2)
    (continuousOn_rootFun (d := d) fun t ht => hs0.trans_le ht.1)
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hs.le, (rootFun_pos hd ⟨le_rfl, h1⟩).le⟩)
  have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0.trans_le ht.1, ht.2.trans_lt h1⟩
  refine ⟨t, (isCriticalRoot_iff ht1).2 ht0, fun u hu => ?_⟩
  exact (rootFun_strictMonoOn hd).injOn (hroot hu) ⟨ht1.1, ht.2⟩
    (((isCriticalRoot_iff hu.1).1 hu).trans ht0.symm)

theorem isCriticalRoot_criticalRoot (hd : 2 ≤ d) : IsCriticalRoot d (criticalRoot d) := by
  obtain ⟨t, ht, huniq⟩ := existsUnique_criticalRoot hd
  have h : {t | IsCriticalRoot d t} = {t} := Set.eq_singleton_iff_unique_mem.2 ⟨ht, huniq⟩
  rw [criticalRoot, h, csInf_singleton]
  exact ht

theorem criticalRoot_lt (hd : 2 ≤ d) : criticalRoot d < 1 / (d : ℝ) ^ 2 := by
  have h := isCriticalRoot_criticalRoot hd
  by_contra h1
  exact (rootFun_pos hd ⟨not_lt.1 h1, h.1.2⟩).ne' ((isCriticalRoot_iff h.1).1 h)

theorem criticalDensity_pos (hd : 2 ≤ d) : 0 < criticalDensity d := by
  have h := (isCriticalRoot_criticalRoot hd).1
  exact div_pos (neg_pos.2 (Real.log_neg h.1 h.2)) (pow_pos (sub_pos.2 h.2) _)

/-- The critical density satisfies `c_d^* ≤ 4 (d + 1) / 3`. -/
theorem criticalDensity_le (hd : 2 ≤ d) : criticalDensity d ≤ 4 * (d + 1) / 3 := by
  have h := isCriticalRoot_criticalRoot hd
  have hlt := criticalRoot_lt hd
  rw [criticalDensity]
  generalize criticalRoot d = t at h hlt
  obtain ⟨⟨h0, h1⟩, he⟩ := h
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have h2 : 0 < 1 - t := by linarith
  have h3 : -Real.log t ≤ (d + 1) * (1 - t) := by
    have h4 : (1 + d * t) * -Real.log t = (d + 1) * (1 - t) := by linarith
    have h5 : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos h0.le h1.le)
    have h6 : 0 ≤ (d : ℝ) * t * -Real.log t := by positivity
    linarith
  have h4 : (3 / 4 : ℝ) ≤ (1 - t) ^ (d - 1) := by
    have h5 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) (d - 1)
    have h6 : (d : ℝ) ^ 2 * t < 1 := by
      have := (lt_div_iff₀ hsq).1 hlt
      linarith
    have h7 : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h7, ← sub_eq_add_neg] at h5
    have h8 : 4 * ((d : ℝ) - 1) * t ≤ (d : ℝ) ^ 2 * t :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((d : ℝ) - 2)]) h0.le
    linarith
  have h5 : (1 - t) ^ d = (1 - t) ^ (d - 1) * (1 - t) := by
    rw [← pow_succ]; congr 1; omega
  rw [h5, div_le_iff₀ (by positivity)]
  have h6 : (d + 1) * (1 - t) ≤ 4 * (d + 1) / 3 * ((3 / 4) * (1 - t)) := le_of_eq (by ring)
  refine h3.trans (h6.trans ?_)
  gcongr

/-- The densities `c > 5 (d² - 1)` lie above the critical density. -/
theorem criticalDensity_lt (hd : 2 ≤ d) : criticalDensity d < 5 * ((d : ℝ) ^ 2 - 1) := by
  have h := criticalDensity_le hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- **The critical density in dimension two is smaller than `100`.** In fact it is at most `4`. -/
theorem criticalDensity_two_lt : criticalDensity 2 < 100 := by
  have h := criticalDensity_le (d := 2) le_rfl
  norm_num at h
  linarith

end Root

section Confinement

/-- Two disjoint events have total probability at most one. -/
theorem linialMeshulam_real_add_le_one {V : Type} [Fintype V] (d : ℕ) (p : unitInterval)
    {A B : Set (Set (Finset V))} (h : Disjoint A B) :
    (linialMeshulam V d p).real A + (linialMeshulam V d p).real B ≤ 1 := by
  classical
  rw [linialMeshulam_real_eq, linialMeshulam_real_eq, bernoulliEventProb_setOf,
    bernoulliEventProb_setOf, ← Finset.sum_union,
    ← sum_bernoulliSubsetWeight (ι := SizeFaces V (d + 1)) (p : ℝ)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun X _ _ => bernoulliSubsetWeight_nonneg p.2.1 p.2.2 X
  · exact Finset.disjoint_filter.2 fun X _ h1 h2 => Set.disjoint_left.1 h h1 h2

/-- The statement of the conjecture of Łuczak and Peled in dimension `d`: for every sequence of
probabilities `p` such that `|n p - c_d^*|` is bounded away from zero, the group
`H_{d-1}(Y_d(n, p); ℤ)` is torsion-free with probability tending to one. -/
def TorsionConfinement (d : ℕ) : Prop :=
  ∀ p : ℕ → unitInterval, (∃ ε > 0, ∀ n : ℕ, ε ≤ |(n : ℝ) * p n - criticalDensity d|) →
    Tendsto (fun n : ℕ => (linialMeshulam (Fin n) d (p n)).real (torsionFree (Fin n) d))
      atTop (𝓝 1)

/-- **Torsion at every fixed large density, in every dimension.** For `d ≥ 2` and fixed
`c > 5 (d² - 1)` there is `ρ > 0` such that `H_{d-1}(Y_d(n, c / n); ℤ)` has an element of order two
with probability at least `ρ` for all large `n`. -/
theorem exists_pos_le_hasOrder_two {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 5 * ((d : ℝ) ^ 2 - 1) < c)
    (p : ℕ → unitInterval) (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c / n) :
    ∃ ρ > 0, ∀ᶠ n : ℕ in atTop,
      ρ ≤ (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d 2) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 < c := by nlinarith
  obtain ⟨x, hx, h⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ liminf (fun n : ℕ =>
      (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d 2)) atTop := by
    rcases hd.eq_or_lt with rfl | hd3
    · norm_num at hc
      have h1 : 0 < 1 - 15 / c := sub_pos.2 ((div_lt_one hc0).2 hc)
      exact ⟨_, by positivity, sq_mul_le_liminf_hasOrder_two hc p hp⟩
    · have h1 : 0 < 1 - 5 * ((d : ℝ) ^ 2 - 1) / c := sub_pos.2 ((div_lt_one hc0).2 hc)
      exact ⟨_, by positivity, sq_le_liminf_hasOrder_two hd3 hc p hp⟩
  refine ⟨x / 2, by positivity, ?_⟩
  have h2 := eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith : x / 2 < x) h)
    (isBoundedUnder_of ⟨0, fun n => measureReal_nonneg⟩)
  exact h2.mono fun n hn => hn.le

/-- For `d ≥ 2` and `p = c / n` with fixed `c > 5 (d² - 1)` the probability that
`H_{d-1}(Y_d(n, p); ℤ)` is torsion-free does not tend to one. -/
theorem not_tendsto_torsionFree {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 5 * ((d : ℝ) ^ 2 - 1) < c)
    (p : ℕ → unitInterval) (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c / n) :
    ¬ Tendsto (fun n : ℕ => (linialMeshulam (Fin n) d (p n)).real (torsionFree (Fin n) d))
      atTop (𝓝 1) := by
  intro h
  obtain ⟨ρ, hρ, h1⟩ := exists_pos_le_hasOrder_two hd hc p hp
  obtain ⟨n, h2, h3⟩ := (h1.and (h.eventually_const_lt (by linarith : 1 - ρ < 1))).exists
  have h4 := linialMeshulam_real_add_le_one d (p n)
    (disjoint_hasOrder_torsionFree (Fin n) d (ℓ := 2) (by norm_num))
  linarith

/-- **The density `100` in dimension two.** The density `100` lies above the critical density
`c_2^*`, and for `p = 100 / n` the probability that `H_1(Y_2(n, p); ℤ)` is torsion-free does not
tend to one. -/
theorem criticalDensity_two_lt_and_not_tendsto_torsionFree (p : ℕ → unitInterval)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = 100 / n) :
    criticalDensity 2 < 100 ∧ ¬ Tendsto (fun n : ℕ =>
      (linialMeshulam (Fin n) 2 (p n)).real (torsionFree (Fin n) 2)) atTop (𝓝 1) :=
  ⟨criticalDensity_two_lt, not_tendsto_torsionFree le_rfl (by norm_num) p hp⟩

/-- **The conjecture of Łuczak and Peled does not hold in any dimension `d ≥ 2`.** -/
theorem not_torsionConfinement {d : ℕ} (hd : 2 ≤ d) : ¬ TorsionConfinement d := by
  intro h
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let c : ℝ := 5 * ((d : ℝ) ^ 2 - 1) + 1
  have hc : 5 * ((d : ℝ) ^ 2 - 1) < c := by simp only [c]; linarith
  have hc0 : 0 < c := by simp only [c]; nlinarith
  have hcrit := criticalDensity_lt hd
  let p : ℕ → unitInterval := fun n =>
    if hn : c ≤ n then ⟨c / n, div_nonneg hc0.le (Nat.cast_nonneg _),
      div_le_one_of_le₀ hn (Nat.cast_nonneg _)⟩ else 0
  have hp (n : ℕ) (hn : c ≤ n) : (p n : ℝ) = c / n := by simp only [p, dite_eq_left hn]
  have hp' (n : ℕ) (hn : ¬ c ≤ n) : (p n : ℝ) = 0 := by simp only [p, dite_eq_right hn]; rfl
  refine not_tendsto_torsionFree hd hc p ?_ (h p ⟨min 1 (criticalDensity d),
    lt_min one_pos (criticalDensity_pos hd), fun n => ?_⟩)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop c] with n hn
    exact hp n hn
  · by_cases hn : c ≤ n
    · have hn0 : (n : ℝ) ≠ 0 := (hc0.trans_le hn).ne'
      rw [hp n hn, mul_div_cancel₀ _ hn0]
      refine (min_le_left _ _).trans (le_trans ?_ (le_abs_self _))
      simp only [c]
      linarith
    · rw [hp' n hn, mul_zero, zero_sub, abs_neg]
      exact (min_le_right _ _).trans (le_abs_self _)

/-- For `d ≥ 3`, `0 < a < (d - 2) / 5`, `n p → ∞` and `n p ≤ a log n`, the probability that
`H_{d-1}(Y_d(n, p); ℤ)` is torsion-free tends to zero. -/
theorem tendsto_torsionFree_zero {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a)
    (had : a < (d - 2) / 5) (p : ℕ → unitInterval)
    (htop : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop)
    (hlog : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n) :
    Tendsto (fun n : ℕ => (linialMeshulam (Fin n) d (p n)).real (torsionFree (Fin n) d))
      atTop (𝓝 0) := by
  have h := (tendsto_hasOrder_two hd ha had p htop hlog).const_sub 1
  rw [sub_self] at h
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h
  have h4 := linialMeshulam_real_add_le_one d (p n)
    (disjoint_hasOrder_torsionFree (Fin n) d (ℓ := 2) (by norm_num))
  linarith

end Confinement

end TopComb.LinialMeshulam
