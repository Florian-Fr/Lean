module

public import TopComb.TransformationGroups.SmoothKnots.GramTheta

/-!
# Rotations in the plane of a pair of vectors

Let `z = u + iv ∈ ℂⁿ` be a pair of linearly independent vectors of `ℝⁿ`. The rotation by the angle
`β` in the plane of `u` and `v`, oriented by `(u, v)`, maps `z` to
`(cos β) z + (sin β) i (r z - w z̄)/√(r² - |w|²)`, up to the sign of `β`, where `(r, w)` is the Gram
matrix of `z` (compare G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic
Press, 1972, Section V.10).

* `TopComb.pairTurn`: this map;
* `TopComb.pairTurn_frameRight`: in coordinates of the plane it is a multiplication by `e^{iβ}`;
* `TopComb.gramTheta_pairTurn`, `TopComb.pairTurn_smul`: it is an equivariant map over the orbit
  space;
* `TopComb.continuous_pairTurn_comp`: continuity, for angles that vanish on the dependent pairs.
-/

@[expose] public section

noncomputable section

open Set Function Matrix MulAction Topology Filter Complex

open scoped ComplexConjugate

namespace TopComb

variable {n : ℕ}

/-- **The rotation of a pair of vectors in its plane** by the angle `β`. -/
def pairTurn (β : ℝ) (z : FramePair n) : FramePair n :=
  frameRight (Real.cos β + (Real.sin β * ((pairGram z).1 / √(gramTheta z).1) : ℝ) * I)
    ((Real.sin β / √(gramTheta z).1 : ℝ) * I * (pairGram z).2) z

theorem pairTurn_smul (β : ℝ) (g : orthogonalGroup (Fin n) ℝ) (z : FramePair n) :
    pairTurn β (g • z) = g • pairTurn β z := by
  rw [pairTurn, pairTurn, pairGram_smul, gramTheta_smul, frameRight_smul]

theorem pairTurn_zero (z : FramePair n) : pairTurn 0 z = z := by
  simp [pairTurn, frameRight_one]

/-- The Gram matrix of `(e₀, e₁) ∘ (z ↦ a z + b z̄)`. -/
theorem pairGram_frameRight_basePair (hn : 2 ≤ n) (a b : ℂ) :
    pairGram (frameRight a b (basePair hn)) = (2 * (normSq a + normSq b), 4 * conj a * b) := by
  rw [pairGram_frameRight, pairGram_basePair]
  refine Prod.ext (by simp) ?_
  simp only [map_zero, zero_mul, add_zero]
  push_cast
  ring

theorem gramTheta_frameRight_fst (hn : 2 ≤ n) (a b : ℂ) :
    (gramTheta (frameRight a b (basePair hn))).1 = (2 * (normSq a - normSq b)) ^ 2 := by
  rw [gramTheta_fst, pairGram_frameRight_basePair, map_mul, map_mul, normSq_conj,
    show normSq 4 = 16 by simp; norm_num]
  ring

/-- **The rotation in coordinates**: it is the multiplication of the coefficients by `e^{iβ}`. -/
theorem pairTurn_frameRight (hn : 2 ≤ n) {a b : ℂ} (h : normSq b < normSq a) (β : ℝ) :
    pairTurn β (frameRight a b (basePair hn)) =
      frameRight (Circle.exp β * a) (Circle.exp β * b) (basePair hn) := by
  have hδ : 0 < normSq a - normSq b := sub_pos.2 h
  have hsq : √(gramTheta (frameRight a b (basePair hn))).1 = 2 * (normSq a - normSq b) := by
    rw [gramTheta_frameRight_fst, Real.sqrt_sq (by positivity)]
  have hδ' : ((normSq a : ℂ) - normSq b) ≠ 0 := by
    rw [← ofReal_sub]
    exact ofReal_ne_zero.2 hδ.ne'
  have hexp : (Circle.exp β : ℂ) = Real.cos β + Real.sin β * I := by
    rw [Circle.coe_exp, exp_mul_I, ofReal_cos, ofReal_sin]
  rw [pairTurn, frameRight_frameRight, hsq, pairGram_frameRight_basePair, hexp]
  have ha := mul_conj a
  have hb := mul_conj b
  congr 1
  · simp only [map_mul, conj_ofReal, conj_I, conj_conj, map_ofNat]
    push_cast
    field_simp
    linear_combination (-4 * Complex.sin β * a * I) * hb
  · simp only [map_add, map_mul, conj_ofReal, conj_I]
    push_cast
    field_simp
    linear_combination (4 * Complex.sin β * b * I) * ha

/-- Every pair of vectors is a transform of `(e₀, e₁) ∘ (z ↦ a z + b z̄)` with `a ≥ 0` and
`|b| ≤ a`. -/
theorem exists_smul_frameRight_basePair (hn : 2 ≤ n) (z : FramePair n) :
    ∃ (g : orthogonalGroup (Fin n) ℝ) (a b : ℂ), z = g • frameRight a b (basePair hn) ∧
      normSq b ≤ normSq a := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq
    (pairGram_gramSection hn (pairGram_mem z))
  refine ⟨g, _, _, hg.symm, ?_⟩
  rcases (pairGram_fst_nonneg z).eq_or_lt with h0 | h0
  · have h1 : (pairGram z).2 = 0 := norm_le_zero_iff.1 (h0 ▸ pairGram_mem z)
    rw [rootB, h1, zero_div, map_zero]
    exact normSq_nonneg _
  · have h1 := four_mul_rootA_sq (pairGram_mem z)
    have h2 := four_mul_normSq_rootB (pairGram_mem z) h0
    have h3 := Real.sqrt_nonneg ((pairGram z).1 ^ 2 - ‖(pairGram z).2‖ ^ 2)
    rw [normSq_ofReal]
    nlinarith

/-- An independent pair is a transform of `(e₀, e₁) ∘ (z ↦ a z + b z̄)` with `|b| < |a|`. -/
theorem exists_smul_frameRight_basePair_lt (hn : 2 ≤ n) {z : FramePair n}
    (hz : 0 < (gramTheta z).1) :
    ∃ (g : orthogonalGroup (Fin n) ℝ) (a b : ℂ), z = g • frameRight a b (basePair hn) ∧
      normSq b < normSq a := by
  obtain ⟨g, a, b, rfl, h⟩ := exists_smul_frameRight_basePair hn z
  refine ⟨g, a, b, rfl, lt_of_le_of_ne h fun h1 ↦ ?_⟩
  rw [gramTheta_smul, gramTheta_frameRight_fst, h1, sub_self] at hz
  norm_num at hz

/-- **Rotations preserve the Gram matrix.** -/
theorem gramTheta_pairTurn (hn : 2 ≤ n) {β : ℝ} {z : FramePair n}
    (h : (gramTheta z).1 = 0 → β = 0) : gramTheta (pairTurn β z) = gramTheta z := by
  rcases (gramTheta_nonneg z).eq_or_lt with h0 | h0
  · rw [h h0.symm, pairTurn_zero]
  · obtain ⟨g, a, b, rfl, hab⟩ := exists_smul_frameRight_basePair_lt hn h0
    rw [pairTurn_smul, gramTheta_smul, gramTheta_smul, pairTurn_frameRight hn hab,
      gramTheta_eq_iff_pairGram, pairGram_frameRight_basePair, pairGram_frameRight_basePair,
      map_mul, map_mul, Circle.normSq_coe, one_mul, one_mul, map_mul]
    refine Prod.ext rfl ?_
    have h1 : conj (Circle.exp β : ℂ) * (Circle.exp β : ℂ) = 1 := by
      rw [mul_comm, mul_conj, Circle.normSq_coe, ofReal_one]
    linear_combination (4 * conj a * b) * h1

/-- **The displacement of a rotation.** -/
theorem pairGram_pairTurn_sub (hn : 2 ≤ n) {β : ℝ} {z : FramePair n}
    (h : (gramTheta z).1 = 0 → β = 0) :
    (pairGram (pairTurn β z - z)).1 = normSq ((Circle.exp β : ℂ) - 1) * (pairGram z).1 := by
  rcases (gramTheta_nonneg z).eq_or_lt with h0 | h0
  · rw [h h0.symm, pairTurn_zero, sub_self, Circle.exp_zero, Circle.coe_one, sub_self, map_zero,
      zero_mul]
    simp [pairGram]
  · obtain ⟨g, a, b, rfl, hab⟩ := exists_smul_frameRight_basePair_lt hn h0
    have h1 : frameRight (Circle.exp β * a) (Circle.exp β * b) (basePair hn) -
        frameRight a b (basePair hn) =
          frameRight (((Circle.exp β : ℂ) - 1) * a) (((Circle.exp β : ℂ) - 1) * b)
            (basePair hn) := by
      rw [sub_mul, sub_mul, one_mul, one_mul]
      generalize (Circle.exp β : ℂ) * a = A
      generalize (Circle.exp β : ℂ) * b = B
      refine Prod.ext ?_ ?_ <;>
      · simp only [frameRight, Prod.fst_sub, Prod.snd_sub, sub_re, sub_im]
        module
    rw [pairTurn_smul, pairTurn_frameRight hn hab, ← smul_sub, h1, pairGram_smul, pairGram_smul,
      pairGram_frameRight_basePair, pairGram_frameRight_basePair, map_mul, map_mul]
    ring

theorem norm_sq_le_pairGram_fst (z : FramePair n) : ‖z‖ ^ 2 ≤ (pairGram z).1 := by
  rw [pairGram_fst, Prod.norm_def]
  rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem continuousAt_frameRight {Y : Type*} [TopologicalSpace Y] {a b : Y → ℂ}
    {z : Y → FramePair n} {y : Y} (ha : ContinuousAt a y) (hb : ContinuousAt b y)
    (hz : ContinuousAt z y) : ContinuousAt (fun y ↦ frameRight (a y) (b y) (z y)) y := by
  have h : ContinuousAt (fun y ↦ ((a y, b y), z y)) y := (ha.prodMk hb).prodMk hz
  exact continuous_frameRight.continuousAt.comp h

/-- **Continuity of rotations.** Let `β` be a function of the points `y` of a space, `z` a
continuous family of pairs, such that `β` is continuous at the points with `z(y) ≠ 0` and vanishes
at the points with dependent `z(y)`. Then `y ↦ pairTurn β(y) z(y)` is continuous. -/
theorem continuous_pairTurn_comp (hn : 2 ≤ n) {Y : Type*} [TopologicalSpace Y] {β : Y → ℝ}
    {z : Y → FramePair n} (hz : Continuous z) (hβ : ∀ y, z y ≠ 0 → ContinuousAt β y)
    (h0 : ∀ y, (gramTheta (z y)).1 = 0 → β y = 0) : Continuous fun y ↦ pairTurn (β y) (z y) := by
  have hθ : Continuous fun y ↦ gramTheta (z y) := contDiff_gramTheta.continuous.comp hz
  have hP : Continuous fun y ↦ pairGram (z y) := continuous_pairGram.comp hz
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  rcases (gramTheta_nonneg (z y)).eq_or_lt with hy | hy
  · -- The displacement tends to zero.
    have h1 : Tendsto (fun y ↦ normSq ((Circle.exp (β y) : ℂ) - 1) * (pairGram (z y)).1) (𝓝 y)
        (𝓝 0) := by
      by_cases hzy : z y = 0
      · have h2 : Tendsto (fun y ↦ 4 * (pairGram (z y)).1) (𝓝 y) (𝓝 0) := by
          have h3 := (continuous_const (y := (4 : ℝ))).mul (continuous_fst.comp hP)
          refine h3.tendsto' _ _ ?_
          change 4 * (pairGram (z y)).1 = 0
          rw [hzy]
          simp [pairGram]
        refine squeeze_zero (fun y ↦ mul_nonneg (normSq_nonneg _) (pairGram_fst_nonneg _))
          (fun y ↦ mul_le_mul_of_nonneg_right ?_ (pairGram_fst_nonneg _)) h2
        have h4 : ‖(Circle.exp (β y) : ℂ) - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [Circle.norm_coe, norm_one]
          norm_num
        rw [normSq_eq_norm_sq]
        nlinarith [norm_nonneg ((Circle.exp (β y) : ℂ) - 1)]
      · have h2 : ContinuousAt (fun y ↦ normSq ((Circle.exp (β y) : ℂ) - 1) *
            (pairGram (z y)).1) y := by
          have h3 : ContinuousAt (fun y ↦ (Circle.exp (β y) : ℂ)) y :=
            (continuous_subtype_val.comp Circle.exp.continuous).continuousAt.comp (hβ y hzy)
          exact (continuous_normSq.continuousAt.comp (h3.sub continuousAt_const)).mul
            (continuous_fst.comp hP).continuousAt
        rw [ContinuousAt, h0 y hy.symm] at h2
        simpa using h2
    have h2 : Tendsto (fun y ↦ ‖pairTurn (β y) (z y) - z y‖) (𝓝 y) (𝓝 0) := by
      have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h3
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ Real.le_sqrt_of_sq_le ?_) h3
      rw [← pairGram_pairTurn_sub hn (h0 y)]
      exact norm_sq_le_pairGram_fst _
    have h3 := (tendsto_zero_iff_norm_tendsto_zero.2 h2).add hz.continuousAt
    rw [ContinuousAt, h0 y hy.symm, pairTurn_zero]
    simpa using h3
  · have hzy : z y ≠ 0 := fun h ↦ by
      rw [h, gramTheta_eq_zero_iff.2 rfl] at hy
      exact lt_irrefl _ hy
    have hβy := hβ y hzy
    have hs : ContinuousAt (fun y ↦ √(gramTheta (z y)).1) y :=
      (Real.continuous_sqrt.comp (continuous_fst.comp hθ)).continuousAt
    have hs0 : √(gramTheta (z y)).1 ≠ 0 := (Real.sqrt_pos.2 hy).ne'
    have hsin : ContinuousAt (fun y ↦ Real.sin (β y)) y :=
      Real.continuous_sin.continuousAt.comp hβy
    have hcos : ContinuousAt (fun y ↦ Real.cos (β y)) y :=
      Real.continuous_cos.continuousAt.comp hβy
    have hr : ContinuousAt (fun y ↦ (pairGram (z y)).1) y := (continuous_fst.comp hP).continuousAt
    have hw : ContinuousAt (fun y ↦ (pairGram (z y)).2) y := (continuous_snd.comp hP).continuousAt
    have hre : ∀ {f : Y → ℝ}, ContinuousAt f y → ContinuousAt (fun y ↦ (f y : ℂ)) y := fun hf ↦
      continuous_ofReal.continuousAt.comp hf
    have h1 : ContinuousAt
        (fun y ↦ Real.sin (β y) * ((pairGram (z y)).1 / √(gramTheta (z y)).1)) y :=
      hsin.mul (hr.div hs hs0)
    have h2 : ContinuousAt (fun y ↦ Real.sin (β y) / √(gramTheta (z y)).1) y := hsin.div hs hs0
    have hA : ContinuousAt (fun y ↦ (Real.cos (β y) +
        (Real.sin (β y) * ((pairGram (z y)).1 / √(gramTheta (z y)).1) : ℝ) * I : ℂ)) y :=
      (hre hcos).add ((hre h1).mul continuousAt_const)
    have hB : ContinuousAt (fun y ↦ ((Real.sin (β y) / √(gramTheta (z y)).1 : ℝ) * I *
        (pairGram (z y)).2 : ℂ)) y := ((hre h2).mul continuousAt_const).mul hw
    exact continuousAt_frameRight hA hB hz.continuousAt

end TopComb
