module

public import TopComb.MW.R2.Disjunction

@[expose] public section

/-!
# Auxiliary constructions for local realization

* `TopComb.MW.R2.pconcat`: concatenation of parameter paths, with continuity, and
  `TopComb.MW.R2.comp_pconcat`: a family `Ω` evaluated along a concatenated path is the concatenation of
  the boundary homotopies (`TopComb.MW.R2.concat`).
* `TopComb.MW.R2.str`: for a pair `w = (a, b)` of distinct points of a normed space, the straight line
  (parameter `l ∈ [0,1]`) from `(a, b)` to `(−u/2, u/2)`, `u = (b − a)/‖b − a‖`. The difference of
  the two points stays a positive multiple of `b − a`, so the pair stays off the diagonal. This
  converts statements about the 2-point *difference* map back into statements about the 2-point
  *pair* map (the last step of local realization).
-/

namespace TopComb.MW

namespace R2

open Set Metric

/-! ### Concatenation of parameter paths -/

/-- Concatenation of paths `ℝ → V` at speed two. -/
noncomputable def pconcat {V : Type*} (a b : ℝ → V) : ℝ → V :=
  fun t => if t ≤ 1 / 2 then a (2 * t) else b (2 * t - 1)

theorem comp_pconcat {V α β : Type*} (Ω : V → α → β) (a b : ℝ → V) :
    (fun t => Ω (pconcat a b t)) = concat (fun t => Ω (a t)) (fun t => Ω (b t)) := by
  funext t
  unfold pconcat concat
  split_ifs <;> rfl

theorem pconcat_zero {V : Type*} (a b : ℝ → V) : pconcat a b 0 = a 0 := by
  simp [pconcat]

theorem pconcat_one {V : Type*} (a b : ℝ → V) : pconcat a b 1 = b 1 := by
  simp only [pconcat, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ite_false]
  norm_num

theorem mapsTo_pconcat {V : Type*} {P : Set V} {a b : ℝ → V} (ha : MapsTo a (Icc 0 1) P)
    (hb : MapsTo b (Icc 0 1) P) : MapsTo (pconcat a b) (Icc 0 1) P := by
  intro t ht
  unfold pconcat
  split_ifs with h
  · exact ha ⟨by linarith [ht.1], by linarith⟩
  · exact hb ⟨by linarith, by linarith [ht.2]⟩

theorem continuousOn_pconcat {V : Type*} [TopologicalSpace V] {a b : ℝ → V}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) (hab : a 1 = b 0) :
    ContinuousOn (pconcat a b) (Icc 0 1) := by
  have hI : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hI]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have : ContinuousOn (fun t : ℝ => a (2 * t)) (Icc 0 (1 / 2)) :=
      ha.comp (by fun_prop : Continuous fun t : ℝ => 2 * t).continuousOn fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine this.congr fun t ht => ?_
    simp only [pconcat, ht.2, ite_true]
  · have : ContinuousOn (fun t : ℝ => b (2 * t - 1)) (Icc (1 / 2) 1) :=
      hb.comp (by fun_prop : Continuous fun t : ℝ => 2 * t - 1).continuousOn fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine this.congr fun t ht => ?_
    rcases ht.1.lt_or_eq with h | h
    · simp only [pconcat, not_le.2 h, ite_false]
    · simp only [pconcat, ← h, le_refl, ite_true]
      norm_num
      exact hab

/-! ### Straightening a pair of distinct points -/

section Str

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The unit vector `v / ‖v‖`. -/
noncomputable def unitVec (v : M) : M := ‖v‖⁻¹ • v

/-- The straight line from `(a, b)` to `(−u/2, u/2)`, `u = unitVec (b − a)`. -/
noncomputable def str (l : ℝ) (w : M × M) : M × M :=
  ((1 - l) • w.1 - (l / 2) • unitVec (w.2 - w.1), (1 - l) • w.2 + (l / 2) • unitVec (w.2 - w.1))

@[simp] theorem str_zero (w : M × M) : str 0 w = w := by
  simp [str]

theorem str_sub (l : ℝ) (w : M × M) :
    (str l w).2 - (str l w).1 = ((1 - l) * ‖w.2 - w.1‖ + l) • unitVec (w.2 - w.1) := by
  by_cases h : w.2 - w.1 = 0
  · simp only [str, h, unitVec, smul_zero, sub_zero, add_zero, norm_zero, mul_zero, zero_add]
    rw [← smul_sub, h, smul_zero]
  · have hn : ‖w.2 - w.1‖ ≠ 0 := norm_ne_zero_iff.2 h
    simp only [str, unitVec]
    rw [show (1 - l) • w.2 + (l / 2) • (‖w.2 - w.1‖⁻¹ • (w.2 - w.1)) -
        ((1 - l) • w.1 - (l / 2) • (‖w.2 - w.1‖⁻¹ • (w.2 - w.1))) =
        (1 - l) • (w.2 - w.1) + l • (‖w.2 - w.1‖⁻¹ • (w.2 - w.1)) by
      rw [smul_sub]; module]
    rw [add_smul, mul_smul, smul_smul ‖w.2 - w.1‖ ‖w.2 - w.1‖⁻¹, mul_inv_cancel₀ hn, one_smul]

/-- For `l ∈ [0, 1]` and `a ≠ b`, the straightened points are distinct. -/
theorem str_ne {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {w : M × M} (hw : w.1 ≠ w.2) :
    (str l w).1 ≠ (str l w).2 := by
  intro h
  have h0 : (str l w).2 - (str l w).1 = 0 := by rw [h, sub_self]
  rw [str_sub] at h0
  have hv : w.2 - w.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have hpos : 0 < (1 - l) * ‖w.2 - w.1‖ + l := by
    rcases hl.1.lt_or_eq with hl0 | hl0
    · nlinarith [norm_nonneg (w.2 - w.1), hl.2]
    · rw [← hl0]; simp [norm_pos_iff.2 hv]
  have hu : unitVec (w.2 - w.1) ≠ 0 :=
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hv)) hv
  exact smul_ne_zero hpos.ne' hu h0

theorem norm_unitVec_le (v : M) : ‖unitVec v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [unitVec, h]
  · rw [unitVec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- The straightened points stay in the closed unit ball. -/
theorem str_mem {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {w : M × M} (h1 : w.1 ∈ closedBall (0 : M) 1)
    (h2 : w.2 ∈ closedBall (0 : M) 1) :
    (str l w).1 ∈ closedBall (0 : M) 1 ∧ (str l w).2 ∈ closedBall (0 : M) 1 := by
  rw [mem_closedBall_zero_iff] at h1 h2 ⊢
  rw [mem_closedBall_zero_iff]
  have hu := norm_unitVec_le (w.2 - w.1)
  have hl0 : 0 ≤ 1 - l := by linarith [hl.2]
  have hl1 : 0 ≤ l / 2 := by linarith [hl.1]
  constructor
  · calc ‖(1 - l) • w.1 - (l / 2) • unitVec (w.2 - w.1)‖
        ≤ ‖(1 - l) • w.1‖ + ‖(l / 2) • unitVec (w.2 - w.1)‖ := norm_sub_le _ _
      _ = (1 - l) * ‖w.1‖ + l / 2 * ‖unitVec (w.2 - w.1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
            abs_of_nonneg hl1]
      _ ≤ (1 - l) * 1 + l / 2 * 1 := by gcongr
      _ ≤ 1 := by linarith [hl.1]
  · calc ‖(1 - l) • w.2 + (l / 2) • unitVec (w.2 - w.1)‖
        ≤ ‖(1 - l) • w.2‖ + ‖(l / 2) • unitVec (w.2 - w.1)‖ := norm_add_le _ _
      _ = (1 - l) * ‖w.2‖ + l / 2 * ‖unitVec (w.2 - w.1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
            abs_of_nonneg hl1]
      _ ≤ (1 - l) * 1 + l / 2 * 1 := by gcongr
      _ ≤ 1 := by linarith [hl.1]

theorem continuousOn_unitVec : ContinuousOn (unitVec : M → M) {0}ᶜ :=
  (continuous_norm.continuousOn.inv₀ fun _ hv => norm_ne_zero_iff.2 hv).smul
    continuous_id.continuousOn

/-- Joint continuity of `str` away from the diagonal. -/
theorem continuousOn_str :
    ContinuousOn (fun q : ℝ × (M × M) => str q.1 q.2) (univ ×ˢ {w : M × M | w.1 ≠ w.2}) := by
  have hu : ContinuousOn (fun q : ℝ × (M × M) => unitVec (q.2.2 - q.2.1))
      (univ ×ˢ {w : M × M | w.1 ≠ w.2}) :=
    continuousOn_unitVec.comp (by fun_prop : Continuous fun q : ℝ × (M × M) =>
      q.2.2 - q.2.1).continuousOn fun q hq => sub_ne_zero.2 (Ne.symm hq.2)
  refine ContinuousOn.prodMk ?_ ?_
  · exact ((by fun_prop : Continuous fun q : ℝ × (M × M) => (1 - q.1) • q.2.1).continuousOn).sub
      ((by fun_prop : Continuous fun q : ℝ × (M × M) => q.1 / 2).continuousOn.smul hu)
  · exact ((by fun_prop : Continuous fun q : ℝ × (M × M) => (1 - q.1) • q.2.2).continuousOn).add
      ((by fun_prop : Continuous fun q : ℝ × (M × M) => q.1 / 2).continuousOn.smul hu)

end Str

end R2

end TopComb.MW
