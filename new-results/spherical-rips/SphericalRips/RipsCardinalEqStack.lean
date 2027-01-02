import SphericalRips.RipsStack

/-!
# Rigidity of the triangular stack (Lemma `lem:stack`)

Manuscript, Lemma `lem:stack`: "The set `Σ` is stationary and rigid at the closed bound
`r_9`." Stationarity is `stack_posStressed` (`RipsStack`). Here we prove rigidity: a unit
vector of `ℝ³` at inner product at least `-a₉` with all seven points of the stack is one of
them (`stack_rigid`).

The proof follows the manuscript. Write `y = t z + (horizontal part of norm ρ)`, `ρ² = 1 - t²`,
and `aᵢ = ⟪y, eᵢ⟫` for the three horizontal directions, so `∑ aᵢ = 0`, `∑ aᵢ² = 3ρ²/2`; some
`i` has `aᵢ ≤ -ρ/2`. Compatibility with `vᵢ` gives `t ≤ h` (via `R_u R_v / 2 = a (1 - h)`),
and compatibility with `uᵢ` gives `g(t) = 4 (a + h t)² - (1 - h²)(1 - t²) ≥ 0`, where
`g(t) = (1 + 3h²)(t + a)(t - h)`; together with `t ≥ -a` this forces `t ∈ {-a, h}`, with
equality throughout, hence `aᵢ = -ρ/2`, and then another `aⱼ = ρ`, i.e. the azimuth of `y` is
`eⱼ`. (The manuscript phrases the last step through strict convexity of `g`; we use its
factorization.)
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

theorem stackH_rel : stackH * (3 * aP 9 + 1) = aP 9 * (1 - aP 9) := by
  obtain ⟨h1, h2⟩ := a9_bounds
  have hm := stackH_mul
  have hc := aP_nine_cubic
  have : (stackH * (3 * aP 9 + 1) - aP 9 * (1 - aP 9)) * (6 * aP 9 ^ 2) = 0 := by
    linear_combination (3 * aP 9 + 1) * hm + (2 * aP 9 + 1) * hc
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h (by positivity)

theorem stackRu_pos : 0 < stackRu := by
  have h1 := a9_bounds.1; have h0 := stackH_pos; have := stackH_lt
  have : stackH < 1 := by nlinarith [a9_bounds.2]
  unfold stackRu; have := stackRv_pos; positivity

/-- `g(t) = (1 + 3h²)(t + a)(t - h)`. -/
theorem stack_g_factor (t : ℝ) :
    4 * (aP 9 + stackH * t) ^ 2 - (1 - stackH ^ 2) * (1 - t ^ 2) =
      (1 + 3 * stackH ^ 2) * (t + aP 9) * (t - stackH) := by
  have hs := stackH_sq
  have hr := stackH_rel
  linear_combination (aP 9 * stackH - aP 9 * t + 2 * aP 9 + stackH * t + 1) * hs
    + 2 * (t - stackH) * hr

/-- `(1 + h)(1 - a²) = 4a²(1 - h)`, from `R_u R_v = 2a(1 - h)`. -/
theorem stack_h_identity : (1 + stackH) * (1 - aP 9 ^ 2) = 4 * aP 9 ^ 2 * (1 - stackH) := by
  have hR := stackRu_mul_Rv
  have hu := stackRu_sq
  have hv := stackRv_sq
  have h0 := stackH_pos
  have hlt : stackH < 1 := by nlinarith [stackH_lt, a9_bounds.2, a9_bounds.1]
  have e : (stackRu * stackRv) ^ 2 = (2 * aP 9 * (1 - stackH)) ^ 2 := by rw [hR]
  have : ((1 + stackH) * (1 - aP 9 ^ 2) - 4 * aP 9 ^ 2 * (1 - stackH)) * (1 - stackH) = 0 := by
    have e2 : stackRu ^ 2 * stackRv ^ 2 = 4 * aP 9 ^ 2 * (1 - stackH) ^ 2 := by
      linear_combination e
    rw [hv, show stackRu ^ 2 = 1 - stackH ^ 2 by linarith] at e2
    linear_combination e2
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

theorem inner_triDir_sum (y : Eu 3) : ∑ i, ⟪y, triDir i⟫ = 0 := by
  rw [← inner_sum, sum_triDir, inner_zero_right]

theorem inner_eu3 (y : Eu 3) (a b c : ℝ) : ⟪y, !₂[a, b, c]⟫ = y 0 * a + y 1 * b + y 2 * c := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem norm_sq_eu3 (y : Eu 3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

/-- `∑ᵢ ⟪y, eᵢ⟫² = (3/2)(1 - ⟪y, z⟫²)` for a unit vector `y`. -/
theorem inner_triDir_sq_sum (y : Eu 3) (hy : ‖y‖ = 1) :
    ∑ i, ⟪y, triDir i⟫ ^ 2 = 3 / 2 * (1 - ⟪y, zN⟫ ^ 2) := by
  have hn := norm_sq_eu3 y
  rw [hy] at hn
  have h3 := sqrt3_sq
  rw [Fin.sum_univ_three, tri0, tri1, tri2, zN, inner_eu3, inner_eu3, inner_eu3, inner_eu3]
  nlinarith

theorem inner_stackPt_right (y : Eu 3) (p q : ℝ) (i : Fin 3) :
    ⟪y, stackPt p q i⟫ = p * ⟪y, triDir i⟫ + q * ⟪y, zN⟫ := by
  simp only [stackPt, inner_add_right, real_inner_smul_right]

theorem inner_stackPt_self (p q : ℝ) (i : Fin 3) :
    ⟪stackPt p q i, stackPt p q i⟫ = p ^ 2 + q ^ 2 := by
  rw [inner_stackPt]; simp; ring

/-- The reconstruction step: if `⟪y, eⱼ⟫ = ρ`, `⟪y, z⟫ = t` and `ρ² + t² = 1`, then
`y = ρ eⱼ + t z`. -/
theorem eq_stackPt_of (y : Eu 3) (hy : ‖y‖ = 1) {ρ t : ℝ} {j : Fin 3}
    (hj : ⟪y, triDir j⟫ = ρ) (ht : ⟪y, zN⟫ = t) (h1 : ρ ^ 2 + t ^ 2 = 1) :
    y = stackPt ρ t j := by
  have e1 : ⟪y, stackPt ρ t j⟫ = ρ * ρ + t * t := by rw [inner_stackPt_right, hj, ht]
  have e2 : ⟪stackPt ρ t j, y⟫ = ρ * ρ + t * t := by rw [real_inner_comm]; exact e1
  have : ⟪y - stackPt ρ t j, y - stackPt ρ t j⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, hy,
      e1, e2, inner_stackPt_self]
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp this)

/-- Some horizontal direction `eᵢ` makes an angle of at least `2π/3` with the horizontal part of
`y`: `aᵢ ≤ -ρ/2`. -/
theorem exists_triDir_le {a : Fin 3 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : ∑ i, a i = 0)
    (hq : ∑ i, a i ^ 2 = 3 / 2 * ρ ^ 2) : ∃ i, 2 * a i + ρ ≤ 0 := by
  rw [Fin.sum_univ_three] at hs hq
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0; have h1 := hcon 1; have h2 := hcon 2
  -- each `aᵢ ≤ ρ`
  have l0 : a 0 ≤ ρ := by nlinarith [sq_nonneg (a 1 - a 2)]
  have l1 : a 1 ≤ ρ := by nlinarith [sq_nonneg (a 0 - a 2)]
  have l2 : a 2 ≤ ρ := by nlinarith [sq_nonneg (a 0 - a 1)]
  have hsum : (2 * a 0 + ρ) * (ρ - a 0) + (2 * a 1 + ρ) * (ρ - a 1) +
      (2 * a 2 + ρ) * (ρ - a 2) = 0 := by nlinarith
  have p0 := mul_nonneg h0.le (sub_nonneg.mpr l0)
  have p1 := mul_nonneg h1.le (sub_nonneg.mpr l1)
  have p2 := mul_nonneg h2.le (sub_nonneg.mpr l2)
  have e0 : (2 * a 0 + ρ) * (ρ - a 0) = 0 := by linarith
  have e1 : (2 * a 1 + ρ) * (ρ - a 1) = 0 := by linarith
  have e2 : (2 * a 2 + ρ) * (ρ - a 2) = 0 := by linarith
  have f0 : a 0 = ρ := by
    rcases mul_eq_zero.mp e0 with h | h <;> [linarith; linarith]
  have f1 : a 1 = ρ := by
    rcases mul_eq_zero.mp e1 with h | h <;> [linarith; linarith]
  have f2 : a 2 = ρ := by
    rcases mul_eq_zero.mp e2 with h | h <;> [linarith; linarith]
  have : ρ = 0 := by linarith
  linarith [h0]

theorem sum_three_rot (a : Fin 3 → ℝ) (i : Fin 3) :
    ∑ l, a l = a i + a (i + 1) + a (i + 2) := by
  rw [Fin.sum_univ_three]; fin_cases i <;> simp <;> ring

/-- **Lemma `lem:stack`, rigidity.** A unit vector compatible with the triangular stack `Σ` at
the closed bound `r_9` is a point of `Σ`. -/
theorem stack_rigid : Rigid stack (aP 9) := by
  intro y hy hc
  obtain ⟨ha1, ha2⟩ := a9_bounds
  set a := aP 9 with ha
  set h := stackH with hh
  have h0 := stackH_pos
  have hhl := stackH_lt
  set t := ⟪y, zN⟫ with htdef
  set A : Fin 3 → ℝ := fun i => ⟪y, triDir i⟫ with hA
  have hsumA : ∑ i, A i = 0 := inner_triDir_sum y
  have hsqA : ∑ i, A i ^ 2 = 3 / 2 * (1 - t ^ 2) := inner_triDir_sq_sum y hy
  -- compatibility with `z`, `vᵢ`, `uᵢ`
  have cz : -a ≤ t := hc (.inr (.inr ()))
  have cv : ∀ i, -a ≤ stackRv * A i - a * t := fun i => by
    have := hc (.inr (.inl i))
    simp only [stack, inner_stackPt_right] at this; linarith
  have cu : ∀ i, -a ≤ stackRu * A i + h * t := fun i => by
    have := hc (.inl i)
    simp only [stack, inner_stackPt_right] at this; linarith
  have ht1 : t ^ 2 ≤ 1 := by
    have : 0 ≤ ∑ i, A i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    linarith
  set ρ := √(1 - t ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  obtain ⟨i, hi⟩ := exists_triDir_le hρ0 hsumA (by rw [hsqA, hρsq])
  by_cases htop : t = 1
  · -- `y = z`
    refine ⟨.inr (.inr ()), ?_⟩
    have hρ' : ρ = 0 := by
      have : ρ ^ 2 = 0 := by rw [hρsq, htop]; ring
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hA0 : ∀ l, A l = 0 := by
      intro l
      have : ∑ l, A l ^ 2 = 0 := by rw [hsqA, htop]; ring
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (A l)).mp this l (mem_univ l))
    have := eq_stackPt_of y hy (j := 0) (hA0 0) htdef.symm (by rw [htop]; ring)
    rw [this]; simp only [stack, stackPt, zero_smul, zero_add]; rw [htop, one_smul]
  have htlt : t < 1 := lt_of_le_of_ne (by nlinarith) htop
  have hRv := stackRv_pos
  have hRu := stackRu_pos
  -- `t ≤ h` from `vᵢ`
  have hvbound : stackRv * ρ ≤ 2 * a * (1 - t) := by
    have hm := mul_nonpos_of_nonneg_of_nonpos hRv.le hi
    have := cv i
    linarith [show stackRv * (2 * A i + ρ) = 2 * (stackRv * A i) + stackRv * ρ by ring]
  have htle : t ≤ h := by
    have hsq : stackRv ^ 2 * ρ ^ 2 ≤ (2 * a * (1 - t)) ^ 2 := by
      have : 0 ≤ stackRv * ρ := mul_nonneg hRv.le hρ0
      nlinarith
    rw [stackRv_sq, hρsq] at hsq
    have hid := stack_h_identity
    have h1t : 0 < 1 - t := by linarith
    have : (1 - a ^ 2) * (1 + t) ≤ 4 * a ^ 2 * (1 - t) := by
      have e : (1 - a ^ 2) * (1 - t ^ 2) = (1 - a ^ 2) * (1 + t) * (1 - t) := by ring
      have e' : (2 * a * (1 - t)) ^ 2 = 4 * a ^ 2 * (1 - t) * (1 - t) := by ring
      rw [e, e'] at hsq
      exact le_of_mul_le_mul_right hsq h1t
    nlinarith
  -- `g(t) ≥ 0` from `uᵢ`
  have hubound : stackRu * ρ ≤ 2 * (a + h * t) := by
    have hm := mul_nonpos_of_nonneg_of_nonpos hRu.le hi
    have := cu i
    linarith [show stackRu * (2 * A i + ρ) = 2 * (stackRu * A i) + stackRu * ρ by ring]
  have hg : 0 ≤ 4 * (a + h * t) ^ 2 - (1 - h ^ 2) * (1 - t ^ 2) := by
    have hsq : stackRu ^ 2 * ρ ^ 2 ≤ (2 * (a + h * t)) ^ 2 := by
      have : 0 ≤ stackRu * ρ := mul_nonneg hRu.le hρ0
      nlinarith
    rw [hρsq, show stackRu ^ 2 = 1 - h ^ 2 by linarith [stackRu_sq]] at hsq
    nlinarith
  rw [stack_g_factor] at hg
  have hfac : (t + a) * (t - h) = 0 := by
    have hpos : 0 < 1 + 3 * h ^ 2 := by positivity
    have : 0 ≤ (t + a) * (t - h) := by
      by_contra hneg; push Not at hneg
      have := mul_neg_of_pos_of_neg hpos hneg
      nlinarith
    have : (t + a) * (t - h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  -- equality throughout: `aᵢ = -ρ/2`
  have hgz : 4 * (a + h * t) ^ 2 = (1 - h ^ 2) * (1 - t ^ 2) := by
    have := stack_g_factor t
    rw [show (1 + 3 * stackH ^ 2) * (t + aP 9) * (t - stackH) =
      (1 + 3 * stackH ^ 2) * ((t + aP 9) * (t - stackH)) by ring, hfac, mul_zero] at this
    linarith
  have heqR : 2 * (a + h * t) = stackRu * ρ := by
    have hsq : (2 * (a + h * t)) ^ 2 = (stackRu * ρ) ^ 2 := by
      have e : (stackRu * ρ) ^ 2 = (1 - h ^ 2) * (1 - t ^ 2) := by
        rw [mul_pow, hρsq, show stackRu ^ 2 = 1 - h ^ 2 by linarith [stackRu_sq]]
      rw [e]; linarith
    have hnn : 0 ≤ 2 * (a + h * t) := le_trans (mul_nonneg hRu.le hρ0) hubound
    nlinarith [sq_nonneg (2 * (a + h * t) - stackRu * ρ), mul_nonneg hRu.le hρ0]
  have hAi : 2 * A i + ρ = 0 := by
    have := cu i
    have h2 : stackRu * 0 ≤ stackRu * (2 * A i + ρ) := by
      linarith [show stackRu * (2 * A i + ρ) = 2 * (stackRu * A i) + stackRu * ρ by ring]
    have := le_of_mul_le_mul_left h2 hRu
    linarith
  -- another direction has `aⱼ = ρ`
  have hrot := sum_three_rot A i
  rw [hsumA] at hrot
  have hrot2 : A i ^ 2 + A (i + 1) ^ 2 + A (i + 2) ^ 2 = 3 / 2 * ρ ^ 2 := by
    rw [← sum_three_rot (fun l => A l ^ 2) i, hsqA, hρsq]
  have hprod : (A (i + 1) - ρ) * (A (i + 2) - ρ) = 0 := by
    linear_combination (-A i / 2 - A (i + 1) - A (i + 2) + ρ / 4) * hAi
      + (-3 / 2 * A i - A (i + 1) / 2 - A (i + 2) / 2) * hrot - 1 / 2 * hrot2
  obtain ⟨j, hj⟩ : ∃ j, A j = ρ := by
    rcases mul_eq_zero.mp hprod with h' | h'
    · exact ⟨i + 1, by linarith⟩
    · exact ⟨i + 2, by linarith⟩
  have hy' := eq_stackPt_of y hy hj htdef.symm (by rw [hρsq]; ring)
  rcases mul_eq_zero.mp hfac with h' | h'
  · -- `t = -a`: a lower point
    have ht' : t = -a := by linarith
    have hρv : ρ = stackRv := by
      have : ρ ^ 2 = stackRv ^ 2 := by rw [hρsq, stackRv_sq, ht']; ring
      exact (sq_eq_sq₀ hρ0 hRv.le).mp this
    refine ⟨.inr (.inl j), ?_⟩
    rw [hy', hρv, ht']; rfl
  · -- `t = h`: an upper point
    have ht' : t = h := by linarith
    have hρu : ρ = stackRu := by
      have : ρ ^ 2 = stackRu ^ 2 := by rw [hρsq, ht']; linarith [stackRu_sq]
      exact (sq_eq_sq₀ hρ0 hRu.le).mp this
    refine ⟨.inl j, ?_⟩
    rw [hy', hρu, ht']; rfl

end SphericalRips
