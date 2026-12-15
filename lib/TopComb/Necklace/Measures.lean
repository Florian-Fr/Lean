module

public import TopComb.Necklace.Alon
public import Mathlib.Probability.CDF

/-!
# Necklace splitting and the Hobby–Rice theorem for continuous measures

The continuous necklace theorem `TopComb.Necklace.splits` splits functions that are continuous on
`[0, 1]`. For a continuous probability measure on `ℝ` (every point has measure `0`,
`NullSingletonClass`) the cumulative distribution function is continuous, and the measure of a
closed interval `[a, b]` is the increment of that function on `[a, b]`. This gives:
* `necklace_measures`, `necklace_unitInterval`: Alon's necklace theorem for `q` thieves and `d`
  continuous probability measures on `[0, 1]`, with `d (q - 1)` cuts (Theorem 6.6.1 of
  J. Matoušek, *Using the Borsuk–Ulam Theorem*, Universitext, 2003);
* `hobby_rice_measures`, `hobby_rice_unitInterval`: the Hobby–Rice theorem for `d` continuous
  probability measures, with `d` cuts and signs (Theorem 3.2.3 of the same book).

The pieces of a partition are the closed intervals `[t_j, t_{j+1}]`; they overlap only at the
cuts, which carry no mass.
-/

@[expose] public section

noncomputable section

open Set Finset MeasureTheory ProbabilityTheory

namespace TopComb.Necklace

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- The cumulative distribution function of a probability measure without point masses is
continuous. -/
theorem continuous_cdf_of_nullSingleton : Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h := (cdf μ).measure_singleton a
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h
  have hle := (cdf μ).mono.leftLim_le (le_refl a)
  linarith

/-- The measure of a closed interval is the increment of the distribution function. -/
theorem measureReal_Icc_eq_cdf_sub {a b : ℝ} (hab : a ≤ b) :
    μ.real (Icc a b) = cdf μ b - cdf μ a := by
  have h := (cdf μ).measure_Ioc a b
  rw [measure_cdf] at h
  rw [measureReal_def, ← measure_congr (Ioc_ae_eq_Icc (μ := μ)), h, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr ((cdf μ).mono hab)

variable {μ} in
/-- The total measure of the pieces of a class is the class increment of the distribution
function. -/
theorem sum_measureReal_pieces {n r : ℕ} {t : Fin (n + 2) → ℝ} (ht : IsCutSeq t)
    (T : Fin (n + 1) → Fin r) (k : Fin r) :
    ∑ j ∈ univ.filter (fun j => T j = k), μ.real (Icc (t j.castSucc) (t j.succ)) =
      classIncr (cdf μ) t T k := by
  unfold classIncr
  refine Finset.sum_congr rfl fun j _ => ?_
  exact measureReal_Icc_eq_cdf_sub μ (ht.1 Fin.castSucc_lt_succ.le)

/-- **Necklace splitting for continuous measures** (Alon; Theorem 6.6.1 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*): `d` continuous probability measures on `[0, 1]` can be divided among `q ≥ 1`
thieves with `d (q - 1)` cuts. The cut sequence `t` (repetitions allowed) gives the pieces
`[t_j, t_{j+1}]`, and `T` assigns each piece to a thief; each thief receives `1 / q` of every
measure. -/
theorem necklace_measures {q d : ℕ} (hq : 1 ≤ q) (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hμ : ∀ i, μ i (Icc 0 1) = 1) :
    ∃ t : Fin ((q - 1) * d + 2) → ℝ, IsCutSeq t ∧ ∃ T : Fin ((q - 1) * d + 1) → Fin q,
      ∀ i k, ∑ j ∈ univ.filter (fun j => T j = k), (μ i).real (Icc (t j.castSucc) (t j.succ)) =
        1 / q := by
  obtain ⟨t, ht, T, hT⟩ :=
    splits hq d (fun i => cdf (μ i)) fun i => (continuous_cdf_of_nullSingleton (μ i)).continuousOn
  refine ⟨t, ht, T, fun i k => ?_⟩
  rw [sum_measureReal_pieces ht, classIncr_eq_div hq _ t ht T (hT i) k,
    ← measureReal_Icc_eq_cdf_sub _ zero_le_one, measureReal_def, hμ i]
  simp

/-- **Hobby–Rice theorem for continuous measures** (Theorem 3.2.3 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*): for `d` continuous probability measures there are `d` cuts
`0 = t_0 ≤ t_1 ≤ ⋯ ≤ t_d ≤ t_{d+1} = 1` and signs `ε_j = ±1` such that
`∑_j ε_j μ_i [t_j, t_{j+1}] = 0` for every `i`. -/
theorem hobby_rice_measures {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∃ t : Fin (d + 2) → ℝ, IsCutSeq t ∧ ∃ ε : Fin (d + 1) → ℤˣ,
      ∀ i, ∑ j, (ε j : ℝ) * (μ i).real (Icc (t j.castSucc) (t j.succ)) = 0 := by
  have h := splits (le_refl 1 |>.trans one_le_two) d (fun i => cdf (μ i))
    fun i => (continuous_cdf_of_nullSingleton (μ i)).continuousOn
  rw [show (2 - 1) * d = d by omega] at h
  obtain ⟨t, ht, T, hT⟩ := h
  refine ⟨t, ht, fun j => if T j = 0 then 1 else -1, fun i => ?_⟩
  have h0 := sum_measureReal_pieces (μ := μ i) ht T 0
  have h1 := sum_measureReal_pieces (μ := μ i) ht T 1
  rw [hT i 0 1] at h0
  have hsplit : ∀ j, ((if T j = 0 then 1 else -1 : ℤˣ) : ℝ) *
      (μ i).real (Icc (t j.castSucc) (t j.succ)) =
      (if T j = 0 then (μ i).real (Icc (t j.castSucc) (t j.succ)) else 0) -
      (if T j = 1 then (μ i).real (Icc (t j.castSucc) (t j.succ)) else 0) := by
    intro j
    rcases Fin.exists_fin_two.mp ⟨T j, rfl⟩ with h | h <;> simp [h]
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter]
  linarith

/-! ### Measures on the unit interval -/

section UnitInterval

open unitInterval

variable (μ : Measure I) [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- A measure on `[0, 1]` as a measure on `ℝ`. -/
abbrev toReal : Measure ℝ := μ.map Subtype.val

instance : NullSingletonClass (toReal μ) where
  measure_singleton x := by
    rw [toReal, Measure.map_apply measurable_subtype_coe (measurableSet_singleton x)]
    by_cases hx : x ∈ I
    · have : (Subtype.val : I → ℝ) ⁻¹' {x} = {⟨x, hx⟩} := by
        ext y
        simp [Subtype.ext_iff]
      rw [this, measure_singleton]
    · have : (Subtype.val : I → ℝ) ⁻¹' {x} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h => hx (h ▸ y.2)
      rw [this, measure_empty]

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
/-- Closed intervals of `[0, 1]` have the measure of the corresponding real intervals. -/
theorem toReal_real_Icc (a b : I) : (toReal μ).real (Icc (a : ℝ) b) = μ.real (Icc a b) := by
  rw [measureReal_def, measureReal_def, toReal,
    Measure.map_apply measurable_subtype_coe measurableSet_Icc]
  rfl

end UnitInterval

/-- A cut sequence of `[0, 1]` as a real cut sequence lifts to `[0, 1]`. -/
def IsCutSeq.toI {n : ℕ} {t : Fin (n + 2) → ℝ} (ht : IsCutSeq t) : Fin (n + 2) → unitInterval :=
  fun i => ⟨t i, ht.mem_Icc i⟩

theorem IsCutSeq.toI_spec {n : ℕ} {t : Fin (n + 2) → ℝ} (ht : IsCutSeq t) :
    Monotone ht.toI ∧ ht.toI 0 = 0 ∧ ht.toI (Fin.last (n + 1)) = 1 :=
  ⟨fun _ _ hij => ht.1 hij, Subtype.ext ht.2.1, Subtype.ext ht.2.2⟩

/-- **Necklace splitting for continuous measures on `[0, 1]`** (Theorem 6.6.1 of J. Matoušek,
*Using the Borsuk–Ulam Theorem*): `d` probability measures on `[0, 1]` without atoms can be divided
among `q ≥ 1` thieves with `d (q - 1)` cuts `0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_{N+1} = 1`; the pieces are the
intervals `[t_j, t_{j+1}]` and `T` assigns them to the thieves. -/
theorem necklace_unitInterval {q d : ℕ} (hq : 1 ≤ q) (μ : Fin d → Measure unitInterval)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∃ t : Fin ((q - 1) * d + 2) → unitInterval,
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧ ∃ T : Fin ((q - 1) * d + 1) → Fin q,
        ∀ i k, ∑ j ∈ univ.filter (fun j => T j = k),
          (μ i).real (Icc (t j.castSucc) (t j.succ)) = 1 / q := by
  obtain ⟨t, ht, T, hT⟩ := necklace_measures hq (fun i => toReal (μ i)) fun i => by
    rw [toReal, Measure.map_apply measurable_subtype_coe measurableSet_Icc]
    simp
  refine ⟨ht.toI, ht.toI_spec.1, ht.toI_spec.2.1, ht.toI_spec.2.2, T, fun i k => ?_⟩
  rw [← hT i k]
  exact Finset.sum_congr rfl fun j _ => (toReal_real_Icc (μ i) _ _).symm

/-- **Hobby–Rice theorem for continuous measures on `[0, 1]`** (Theorem 3.2.3 of J. Matoušek,
*Using the Borsuk–Ulam Theorem*): for `d` probability measures on `[0, 1]` without atoms there
are `d` cuts `0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_d ≤ t_{d+1} = 1` and signs `ε_j = ±1` with
`∑_j ε_j μ_i [t_j, t_{j+1}] = 0` for every `i`. -/
theorem hobby_rice_unitInterval {d : ℕ} (μ : Fin d → Measure unitInterval)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∃ t : Fin (d + 2) → unitInterval, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∃ ε : Fin (d + 1) → ℤˣ,
        ∀ i, ∑ j, (ε j : ℝ) * (μ i).real (Icc (t j.castSucc) (t j.succ)) = 0 := by
  obtain ⟨t, ht, ε, hε⟩ := hobby_rice_measures fun i => toReal (μ i)
  refine ⟨ht.toI, ht.toI_spec.1, ht.toI_spec.2.1, ht.toI_spec.2.2, ε, fun i => ?_⟩
  rw [← hε i]
  exact Finset.sum_congr rfl fun j _ => by rw [← toReal_real_Icc (μ i)]; rfl

end TopComb.Necklace
