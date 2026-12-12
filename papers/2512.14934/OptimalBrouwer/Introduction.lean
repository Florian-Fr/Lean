module

public import OptimalBrouwer.Main

@[expose] public section

/-!
# The introduction: the modulus of discontinuity and the constants `R_n`

* `modulusOfDiscontinuity f`: the modulus of discontinuity
  `δ(f) = inf {δ ≥ 0 | every x has a neighborhood U with diam f(U) ≤ δ}`, with values in `[0, ∞]`.
  If `f` is `ε`-continuous then `δ(f) ≤ ε` (`modulusOfDiscontinuity_le`); if `δ(f) ≤ ε` then `f` is
  `ε'`-continuous for every `ε' > ε` (`isEpsContinuous_of_modulusOfDiscontinuity_le`).
* `R 2 = √3`, `R 3 = √(8/3)` (`R 1 = 2` is `R_one`); `R n` decreases strictly
  (`R_succ_lt`) and tends to `√2` (`tendsto_R`).
* Every self-map of the unit ball is `2`-continuous (`isEpsContinuous_two`).
* The Main Theorem with the modulus of discontinuity as hypothesis (`main_theorem_of_modulus`).
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace OptimalBrouwer

/-- The **modulus of discontinuity** `δ(f)`: the infimum of the `δ ≥ 0` such that every point has
a neighborhood whose image has diameter at most `δ`. It is `∞` if there is no such `δ`. -/
def modulusOfDiscontinuity {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) : ENNReal :=
  ⨅ δ ∈ {δ : ENNReal | ∀ x, ∃ U ∈ 𝓝 x, Metric.ediam (f '' U) ≤ δ}, δ

/-- If `f` is `ε`-continuous, then `δ(f) ≤ ε`. -/
theorem modulusOfDiscontinuity_le {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]
    {ε : ℝ} {f : X → Y} (hf : IsEpsContinuous ε f) :
    modulusOfDiscontinuity f ≤ ENNReal.ofReal ε :=
  iInf₂_le (ENNReal.ofReal ε) hf

/-- If `δ(f) ≤ ε`, then `f` is `ε'`-continuous for every `ε' > ε`. -/
theorem isEpsContinuous_of_modulusOfDiscontinuity_le {X Y : Type*} [TopologicalSpace X]
    [PseudoEMetricSpace Y] {ε ε' : ℝ} (hε : 0 ≤ ε) {f : X → Y}
    (hf : modulusOfDiscontinuity f ≤ ENNReal.ofReal ε) (hε' : ε < ε') :
    IsEpsContinuous ε' f := by
  have hlt : modulusOfDiscontinuity f < ENNReal.ofReal ε' :=
    hf.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hε.trans_lt hε')).2 hε')
  obtain ⟨δ, hlt'⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hδ, hδε⟩ := iInf_lt_iff.1 hlt'
  intro x
  obtain ⟨U, hU, hd⟩ := hδ x
  exact ⟨U, hU, hd.trans hδε.le⟩

/-- The **Main Theorem** with the modulus of discontinuity: if `δ(f) ≤ ε` for a self-map `f` of
the unit ball, then `f` has an `ε'`-fixed point for every `ε' > ε / R n`. -/
theorem main_theorem_of_modulus {n : ℕ} (hn : 1 ≤ n) {ε ε' : ℝ} (hε : 0 ≤ ε)
    {f : Ball n → Ball n} (hf : modulusOfDiscontinuity f ≤ ENNReal.ofReal ε)
    (hε' : ε / R n < ε') : ∃ x : Ball n, dist x (f x) ≤ ε' := by
  have hR := R_pos hn
  have hlt : ε < ε' * R n := by rwa [div_lt_iff₀ hR] at hε'
  refine main_theorem hn (by linarith) (isEpsContinuous_of_modulusOfDiscontinuity_le hε hf
    (ε' := (ε + ε' * R n) / 2) (by linarith)) ?_
  rw [div_lt_iff₀ hR]
  linarith

/-- `R₂ = √3`. -/
theorem R_two : R 2 = Real.sqrt 3 := by
  norm_num [R]

/-- `R₃ = √(8/3)`. -/
theorem R_three : R 3 = Real.sqrt (8 / 3) := by
  norm_num [R]

/-- `R_n` decreases strictly. -/
theorem R_succ_lt {n : ℕ} (hn : 1 ≤ n) : R (n + 1) < R n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold R
  apply Real.sqrt_lt_sqrt (by positivity)
  push_cast
  rw [div_lt_div_iff₀ (by positivity) hn']
  nlinarith

/-- `R_n` tends to `√2`. -/
theorem tendsto_R : Tendsto R atTop (𝓝 (Real.sqrt 2)) := by
  have h : Tendsto (fun n : ℕ => 2 + 2 / (n : ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 2
  have heq : ∀ᶠ n : ℕ in atTop, 2 + 2 / (n : ℝ) = 2 * ((n : ℝ) + 1) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  exact ((h.congr' heq).sqrt)

/-- `R_n > √2`: the limit is not attained. -/
theorem sqrt_two_lt_R {n : ℕ} (hn : 1 ≤ n) : Real.sqrt 2 < R n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold R
  apply Real.sqrt_lt_sqrt (by norm_num)
  rw [lt_div_iff₀ hn']
  linarith

/-- Every self-map of the unit ball `Bⁿ` is `2`-continuous. -/
theorem isEpsContinuous_two {n : ℕ} (f : Ball n → Ball n) : IsEpsContinuous 2 f := by
  refine isEpsContinuous_of_dist_le fun x y => ?_
  rw [Subtype.dist_eq]
  calc dist (f x : EuclideanSpace ℝ (Fin n)) (f y) ≤ ‖(f x : EuclideanSpace ℝ (Fin n))‖ +
        ‖(f y : EuclideanSpace ℝ (Fin n))‖ := dist_le_norm_add_norm _ _
    _ ≤ 1 + 1 := add_le_add (norm_coe_le_one _) (norm_coe_le_one _)
    _ = 2 := by norm_num

end OptimalBrouwer
