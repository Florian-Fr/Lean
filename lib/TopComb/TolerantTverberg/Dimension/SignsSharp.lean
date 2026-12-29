module

public import TopComb.TolerantTverberg.Dimension.SignsEstimates
public import TopComb.TolerantTverberg.Dimension.SignsLocal

/-!
# Proposition B.5 with the bound `ℓ ^ 8`

With `s = (r - 1) k` and `ℓ = s (s + 1)^{r - 1}`, Proposition B.5 holds for simplices with at least
`ℓ ^ 8` vertices (`signsStmt_pow_eight`), for all `r, k ≥ 2` with `k ≥ 3` or `r ≥ 3`. The parameters
of `exists_signs_of_bounds` are chosen as follows, `n` is the number of vertices, `L = log n` and
`h = (s + 1)^{r - 1}`.

* `signsStmt_of_eq_two`: `r = 2`, with `b = 1` and `T = h`.
* `signsStmt_three_four`: `r = 3` and `k = 2`, with `b = 1` and `T = h`.
* `signsStmt_of_three_le`: `r ≥ 3` and `s ≥ 6`, with `b` the least integer `≥ 4 h² L / ℓ` and
  `T² ≈ (r + 1/4) b h L`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

open Finset TopComb

open scoped Nat

namespace TopComb.TolerantTverberg.Dimension

/-! ### Reduction to an estimate for the hitting probability -/

/-- Proposition B.5 for `n` vertices, `n ≥ ℓ ^ 8`, if the probability `p` that an extension has
intersection number `0` satisfies `(r + 2) log n ≤ n p / 2`. -/
theorem exists_signs_of_log_le {r s N b T : ℕ} {β p : ℝ} (hr : 2 ≤ r) (hs : 3 ≤ s) (hrs : r ≤ s)
    (hn : (s * (s + 1) ^ (r - 1)) ^ 8 ≤ N + 1) (hK : r * r ! ≤ s * (s + 1) ^ (r - 1))
    (hT : T + (s + 1) ^ (r - 1) ≤ b * (s * (s + 1) ^ (r - 1))) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : ∀ a : ℤ, |a| ≤ (T + (s + 1) ^ (r - 1) : ℕ) → p * 4 ^ (b * (s * (s + 1) ^ (r - 1))) ≤
      (2 * (b * (s * (s + 1) ^ (r - 1)))).choose
        ((b * (s * (s + 1) ^ (r - 1)) : ℕ) + a).toNat)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (hβ : ∀ (Y : Finset (Finset (Finset (Fin (N + 1))))) (σ : Finset (Finset (Fin (N + 1))) → ℤ),
      (∀ i ∈ Y, σ i = 1 ∨ σ i = -1) → #Y = (s + 1) ^ (r - 1) →
      (#{z : Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool |
        (T : ℤ) < |∑ i ∈ Y, σ i * coinVal (z i)|} : ℝ) ≤
      β * Fintype.card (Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool))
    (hβs : ((N + 1 : ℕ) : ℝ) ^ r * ((s * (s + 1) ^ (r - 1) : ℕ) * (r * r ! : ℕ) * β) ≤ 2 / 9)
    (hlog : (r + 2) * Real.log (N + 1 : ℕ) ≤ (N + 1 : ℕ) * p / 2)
    {c₀ : (Fin r → Finset (Fin (N + 1))) → ℤ}
    (hc₀ : ∀ A, IsTuple (s + 1) A → |c₀ A| ≤ (s + 1) ^ (r - 1))
    {ε : (Fin r → Finset (Fin (N + 1))) → ℤ} (hε : ∀ U, ε U = 1 ∨ ε U = -1) :
    ∃ z : Finset (Finset (Fin (N + 1))) → ℤ,
      ∀ (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r), IsShort s C i₀ →
        ∃ v, (∀ i, v ∉ C i) ∧ c₀ (extend C i₀ v) +
          ∑ w ∈ Fintype.piFinset (extend C i₀ v), facetSign (extend C i₀ v) w *
            (ε (facets (extend C i₀ v) w) *
              z (univ.image (facets (extend C i₀ v) w))) = 0 := by
  set ℓ := s * (s + 1) ^ (r - 1) with hℓ
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have ht : 1 ≤ t := by omega
  rw [Nat.add_sub_cancel] at *
  have hpow : s + 1 ≤ (s + 1) ^ t := Nat.le_self_pow (by omega) _
  have hsℓ : s + 1 ≤ ℓ := hpow.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hDℓ : (t + 1) * (s + 1) ≤ ℓ := Nat.mul_le_mul hrs hpow
  have h12 : 12 ≤ ℓ := by
    calc 12 = 3 * 4 := rfl
      _ ≤ s * (s + 1) := Nat.mul_le_mul hs (by omega)
      _ ≤ ℓ := Nat.mul_le_mul_left _ hpow
  have hℓn : ℓ * 144 ≤ N + 1 := by
    refine le_trans ?_ hn
    calc ℓ * 144 = ℓ * 12 ^ 2 := by norm_num
      _ ≤ ℓ * ℓ ^ 7 := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h12 2).trans
          (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = ℓ ^ 8 := by ring
  set n : ℝ := ((N + 1 : ℕ) : ℝ) with hnn
  have hn12 : (12 : ℝ) ≤ n := by
    rw [hnn]
    exact_mod_cast (by omega : 12 ≤ N + 1)
  have hn0 : 0 < n := by linarith
  have hℓ0 : (12 : ℝ) ≤ ℓ := by exact_mod_cast h12
  have hnℓ : (ℓ : ℝ) ^ 8 ≤ n := by rw [hnn]; exact_mod_cast hn
  -- `q = 1 / n ^ (r + 2)`
  have hqle : (n ^ (t + 3))⁻¹ ≤ 1 / 12 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) (hn12.trans (le_self_pow₀ (by linarith) (by omega)))
  refine exists_signs_of_bounds (β := β) (p := p) (q := (n ^ (t + 3))⁻¹) (T := T) (b := b)
    (by omega) (by omega) ?_ hp1 ?_ hβ0 hβ1 ?_ ?_ (by linarith) ?_ ?_ hε
  · simp only [Nat.add_sub_cancel]; exact hT
  · simp only [Nat.add_sub_cancel]; exact hp
  · simp only [Nat.add_sub_cancel]; exact hβ
  · -- `(1 - p) ^ (n - D) ≤ exp (- n p / 2)`
    have h1 : n / 2 ≤ ((N + 1 - ((t + 1) * (s + 1) - 1) : ℕ) : ℝ) := by
      have h2 : N + 1 ≤ 2 * (N + 1 - ((t + 1) * (s + 1) - 1)) := by omega
      have h3 : n ≤ 2 * ((N + 1 - ((t + 1) * (s + 1) - 1) : ℕ) : ℝ) := by
        rw [hnn]
        exact_mod_cast h2
      linarith
    calc (1 - p) ^ (N + 1 - ((t + 1) * (s + 1) - 1))
        ≤ Real.exp (-p) ^ (N + 1 - ((t + 1) * (s + 1) - 1)) :=
          pow_le_pow_left₀ (sub_nonneg.2 hp1) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = Real.exp (-(((N + 1 - ((t + 1) * (s + 1) - 1) : ℕ) : ℝ) * p)) := by
          rw [← Real.exp_nat_mul, mul_neg]
      _ ≤ Real.exp (-((t + 3 : ℕ) * Real.log n)) := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have h2 := mul_le_mul_of_nonneg_right h1 hp0
          push_cast at hlog ⊢
          linarith
      _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn0]
  · -- the condition of the local lemma
    simp only [Nat.add_sub_cancel]
    set K := (t + 1) * (t + 1)! with hKdef
    have hK' : (K : ℝ) ≤ ℓ := by exact_mod_cast hK
    have hs' : (s : ℝ) + 1 ≤ ℓ := by exact_mod_cast hsℓ
    have h1 : (n * ℓ) * ((K * n ^ t) * β + (K * n ^ t + K * (n ^ (t + 1) * s)) * (n ^ (t + 3))⁻¹) =
        n ^ (t + 1) * (ℓ * K * β) + ℓ * K * (1 / n + s) / n := by
      field_simp
      ring
    have h2 : ℓ * K * (1 / n + s) / n ≤ 1 / 36 := by
      have h3 : 1 / n + s ≤ (ℓ : ℝ) := by
        have : 1 / n ≤ 1 := by rw [div_le_one hn0]; linarith
        linarith
      rw [div_le_iff₀ hn0]
      calc (ℓ : ℝ) * K * (1 / n + s) ≤ ℓ * ℓ * ℓ := by gcongr
        _ = 1 / 36 * (36 * ℓ ^ 3) := by ring
        _ ≤ 1 / 36 * (ℓ ^ 5 * ℓ ^ 3) := by
            gcongr
            calc (36 : ℝ) ≤ 12 ^ 5 := by norm_num
              _ ≤ _ := pow_le_pow_left₀ (by norm_num) hℓ0 5
        _ = 1 / 36 * ℓ ^ 8 := by ring
        _ ≤ _ := by gcongr
    have h4 : (((N + 1 : ℕ) : ℝ) * (s * (s + 1) ^ t : ℕ)) *
        (((t + 1) * ((t + 1)! * (N + 1) ^ t) : ℕ) * β +
          (((t + 1) * ((t + 1)! * (N + 1) ^ t) : ℕ) +
            ((t + 1) * ((t + 1)! * ((N + 1) ^ (t + 1) * s)) : ℕ)) * (n ^ (t + 3))⁻¹) =
        (n * ℓ) * ((K * n ^ t) * β +
          (K * n ^ t + K * (n ^ (t + 1) * s)) * (n ^ (t + 3))⁻¹) := by
      rw [hnn, hℓ, hKdef]
      push_cast
      ring
    refine h4.trans_le ?_
    rw [h1]
    linarith
  · simp only [Nat.add_sub_cancel]; exact hc₀

/-- `SignsStmt` in terms of `extend`. -/
theorem signsStmt_of_forall {r s n₁ : ℕ}
    (h : ∀ N : ℕ, n₁ ≤ N + 1 → ∀ c₀ : (Fin r → Finset (Fin (N + 1))) → ℤ,
      (∀ A, IsTuple (s + 1) A → |c₀ A| ≤ (s + 1) ^ (r - 1)) →
      ∀ ε : (Fin r → Finset (Fin (N + 1))) → ℤ, (∀ U, ε U = 1 ∨ ε U = -1) →
      ∃ z : Finset (Finset (Fin (N + 1))) → ℤ,
        ∀ (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r), IsShort s C i₀ →
          ∃ v, (∀ i, v ∉ C i) ∧ c₀ (extend C i₀ v) +
            ∑ w ∈ Fintype.piFinset (extend C i₀ v), facetSign (extend C i₀ v) w *
              (ε (facets (extend C i₀ v) w) *
                z (univ.image (facets (extend C i₀ v) w))) = 0) : SignsStmt r s n₁ := by
  intro N hN c₀ hc₀ ε hε
  obtain ⟨z, hz⟩ := h N hN c₀ hc₀ ε hε
  refine ⟨z, fun C i₀ hd h0 h1 => ?_⟩
  obtain ⟨v, hv, h⟩ := hz C i₀ ⟨hd, h0, h1⟩
  refine ⟨v, hv, ?_⟩
  rintro A rfl
  exact h

/-- For `b = 1` a sum of `h` variables is at most `h` in absolute value. -/
theorem card_lt_abs_sum_eq_zero {I : Type*} [Fintype I] [DecidableEq I] (Y : Finset I) (σ : I → ℤ)
    (hσ : ∀ i ∈ Y, σ i = 1 ∨ σ i = -1) :
    #{z : I → Fin (2 * 1) → Bool | (#Y : ℤ) < |∑ i ∈ Y, σ i * coinVal (z i)|} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z _
  rw [not_lt]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun i hi => ?_).trans (by simp))
  have h1 := abs_coinVal_le (z i)
  rcases hσ i hi with h | h <;> simpa [h] using h1

/-! ### Few parts -/

/-- **Proposition B.5 of arXiv:2612.30206 for `r = 2`.** -/
theorem signsStmt_of_eq_two {s : ℕ} (hs : 3 ≤ s) :
    SignsStmt 2 s ((s * (s + 1) ^ (2 - 1)) ^ 8) := by
  refine signsStmt_of_forall fun N hN c₀ hc₀ ε hε => ?_
  set n : ℝ := ((N + 1 : ℕ) : ℝ) with hnn
  set ℓ := s * (s + 1) ^ (2 - 1) with hℓ
  have hℓ' : ℓ = s * (s + 1) := by rw [hℓ]; ring
  have h12 : 12 ≤ ℓ := by
    rw [hℓ']
    calc 12 = 3 * 4 := rfl
      _ ≤ s * (s + 1) := Nat.mul_le_mul hs (by omega)
  have hℓ0 : (12 : ℝ) ≤ ℓ := by exact_mod_cast h12
  have hn0 : 0 < n := by positivity
  have hnℓ : (ℓ : ℝ) ^ 8 ≤ n := by rw [hnn]; exact_mod_cast hN
  have h1ℓ : 1 ≤ √(ℓ : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have hL : 576 / 29 ≤ Real.log n := by
    have h1 := div_le_log (x := 12) (by norm_num) 72 29 (by norm_num) (by norm_num)
    have h2 : Real.log 12 ≤ Real.log ℓ := Real.log_le_log (by norm_num) hℓ0
    have h3 := Real.log_le_log (by positivity) hnℓ
    rw [Real.log_pow] at h3
    norm_num at h1 h3
    linarith
  have hsq : √(ℓ : ℝ) ≤ Real.exp (Real.log n / 16) := by
    refine Real.sqrt_le_left (Real.exp_pos _).le |>.2 ?_
    have h3 := Real.log_le_log (by positivity) hnℓ
    rw [Real.log_pow] at h3
    rw [← Real.exp_nat_mul]
    refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
    push_cast at h3 ⊢
    linarith
  refine exists_signs_of_log_le (b := 1) (T := (s + 1) ^ (2 - 1)) (β := 0)
    (p := Real.exp (-(64 / 5)) / (2 * √(ℓ : ℝ))) le_rfl hs (by omega) hN ?_ ?_ (by positivity) ?_
    ?_ le_rfl (by norm_num) ?_ (by norm_num) ?_ hc₀ hε
  · change 4 ≤ ℓ
    omega
  · rw [← hℓ, hℓ']
    simp only [Nat.add_one_sub_one, pow_one]
    nlinarith
  · rw [div_le_one (by positivity)]
    have : Real.exp (-(64 / 5)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith
  · intro a ha
    rw [← hℓ, one_mul]
    refine exp_le_choose ℓ (2 * (s + 1)) (by omega) (by rw [hℓ']; nlinarith) _ ?_ a ?_
    · have h3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
      rw [hℓ']
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (by linarith : (0 : ℝ) ≤ s)]
    · refine ha.trans (le_of_eq ?_)
      push_cast
      ring
  · intro Y σ hσ hY
    have h := card_lt_abs_sum_eq_zero Y σ hσ
    rw [hY] at h
    rw [h]
    simp
  · -- the numerical estimate
    rw [← hnn]
    set L := Real.log n with hLdef
    have hnL : n = Real.exp L := (Real.exp_log hn0).symm
    have h1 : 16 * L * Real.exp (64 / 5) * Real.exp (L / 16) ≤ Real.exp L := by
      have h2 := le_mul_exp (a := 576 / 29) (by norm_num) L
      have h3 : 16 * (576 / 29 : ℝ) ≤ Real.exp (15 / 16 * (576 / 29) - 64 / 5) := by
        have h4 := Real.quadratic_le_exp_of_nonneg
          (x := 15 / 16 * (576 / 29) - 64 / 5 - 5) (by norm_num)
        have h5 : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 5 := by
          calc (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
                pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
            _ = _ := by rw [← Real.exp_nat_mul]; norm_num
        have h6 : Real.exp (15 / 16 * (576 / 29) - 64 / 5) =
            Real.exp 5 * Real.exp (15 / 16 * (576 / 29) - 64 / 5 - 5) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h6]
        refine le_trans ?_ (mul_le_mul h5 h4 (by norm_num) (Real.exp_pos _).le)
        norm_num
      calc 16 * L * Real.exp (64 / 5) * Real.exp (L / 16)
          ≤ 16 * (576 / 29 * Real.exp (L / (576 / 29) - 1)) * Real.exp (64 / 5) *
              Real.exp (L / 16) := by gcongr
        _ = 16 * (576 / 29) * (Real.exp (L / (576 / 29) - 1) * Real.exp (64 / 5) *
              Real.exp (L / 16)) := by ring
        _ ≤ Real.exp (15 / 16 * (576 / 29) - 64 / 5) * (Real.exp (L / (576 / 29) - 1) *
              Real.exp (64 / 5) * Real.exp (L / 16)) := by gcongr
        _ = Real.exp (15 / 16 * (576 / 29) + (L / (576 / 29) - 1) + L / 16) := by
            simp only [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp L := by
            refine Real.exp_le_exp.2 ?_
            linarith
    have h7 : n * (Real.exp (-(64 / 5)) / (2 * √(ℓ : ℝ))) / 2 =
        n / (4 * (Real.exp (64 / 5) * √(ℓ : ℝ))) := by
      rw [Real.exp_neg]; field_simp; ring
    rw [h7, le_div_iff₀ (by positivity)]
    have hL0 : 0 ≤ L := by linarith
    calc ((2 : ℕ) + 2) * L * (4 * (Real.exp (64 / 5) * √(ℓ : ℝ)))
        = 16 * L * Real.exp (64 / 5) * √(ℓ : ℝ) := by push_cast; ring
      _ ≤ 16 * L * Real.exp (64 / 5) * Real.exp (L / 16) := by gcongr
      _ ≤ n := by rw [hnL]; simpa using h1

/-- **Proposition B.5 of arXiv:2612.30206 for `r = 3` and `k = 2`**, so `s = 4` and `ℓ = 100`. -/
theorem signsStmt_three_four : SignsStmt 3 4 ((4 * (4 + 1) ^ (3 - 1)) ^ 8) := by
  refine signsStmt_of_forall fun N hN c₀ hc₀ ε hε => ?_
  set n : ℝ := ((N + 1 : ℕ) : ℝ) with hnn
  have hn16 : (10 : ℝ) ^ 16 ≤ n := by
    have : 10 ^ 16 ≤ N + 1 := by norm_num at hN ⊢; exact hN
    rw [hnn]
    exact_mod_cast this
  have hn0 : 0 < n := by positivity
  refine exists_signs_of_log_le (b := 1) (T := (4 + 1) ^ (3 - 1)) (β := 0) (p := 1 / 10 ^ 13)
    (by norm_num) (by norm_num) (by norm_num) hN (by decide) (by norm_num) (by norm_num)
    (by norm_num) ?_ le_rfl (by norm_num) ?_ (by norm_num) ?_ hc₀ hε
  · intro a ha
    have ha' : |a| ≤ 50 := by norm_num at ha; exact ha
    have h1 := choose_toNat_eq 100 a (by push_cast; linarith)
    have h2 := four_pow_le_choose a.natAbs (by rw [Int.abs_eq_natAbs] at ha'; exact_mod_cast ha')
    rw [← h1] at h2
    have h3 : (4 : ℝ) ^ 100 ≤ 10 ^ 13 * ((2 * 100).choose (((100 : ℕ) : ℤ) + a).toNat : ℕ) := by
      exact_mod_cast h2
    change (1 / 10 ^ 13 : ℝ) * 4 ^ 100 ≤ ((2 * 100).choose (((100 : ℕ) : ℤ) + a).toNat : ℕ)
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact h3
  · intro Y σ hσ hY
    have h := card_lt_abs_sum_eq_zero Y σ hσ
    rw [hY] at h
    rw [h]
    simp
  · rw [← hnn]
    have h1 := Real.log_le_sub_one_of_pos (x := n / 10 ^ 16) (by positivity)
    rw [Real.log_div hn0.ne' (by positivity), Real.log_pow] at h1
    have h2 : Real.log 10 ≤ 2.5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h3 : Real.exp 2.5 = Real.exp 1 ^ 2 * Real.exp 0.5 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      have h4 := Real.add_one_le_exp (0.5 : ℝ)
      have h5 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
      rw [h3]
      refine le_trans ?_ (mul_le_mul h5 h4 (by norm_num) (by positivity))
      norm_num
    push_cast at h1 ⊢
    norm_num at h1 h2 ⊢
    linarith

/-! ### Many parts -/

/-- **Proposition B.5 of arXiv:2612.30206 for `r ≥ 3` and `s ≥ 6`**, from a numerical condition. The
numbers `δ`, `α` and `a` are bounds for `(r + 1/4) / s`, for the exponent of the hitting probability
and for `log n`. -/
theorem signsStmt_of_exponent {r s : ℕ} (hr : 3 ≤ r) (hs : 6 ≤ s) (hrs : 2 * (r - 1) ≤ s)
    {δ α a H : ℝ} (hδ : r + 1 / 4 ≤ δ * s) (hδ1 : δ ≤ 17 / 24) (hα0 : 0 ≤ α)
    (hH : 49 ≤ H) (hHh : H ≤ ((s : ℝ) + 1) ^ (r - 1)) (hα : δ ≤ α * (1 - 1 / (2 * H)))
    (ha : 45 ≤ a) (haℓ : a ≤ 8 * Real.log (s * (s + 1) ^ (r - 1)))
    (hκ : 3 ≤ (7 / 8 - α) * a)
    (hnum : Real.exp 1 / 12 * (a ^ 2 * (a / 7 + 35 / 4)) ≤ Real.exp ((7 / 8 - α) * a)) :
    SignsStmt r s ((s * (s + 1) ^ (r - 1)) ^ 8) := by
  refine signsStmt_of_forall fun N hN c₀ hc₀ ε hε => ?_
  set n : ℝ := ((N + 1 : ℕ) : ℝ) with hnn
  set h₀ : ℕ := (s + 1) ^ (r - 1) with hh
  set h : ℝ := (h₀ : ℝ) with hhR
  have hHh : H ≤ h := by rw [hhR, hh]; push_cast; exact hHh
  set ℓ := s * h₀ with hℓ
  have hℓR : (ℓ : ℝ) = s * h := by rw [hℓ]; push_cast; ring
  have hs6 : (6 : ℝ) ≤ s := by exact_mod_cast hs
  have h49 : 49 ≤ h := hH.trans hHh
  have hsh : (s : ℝ) ≤ h := by
    have : s ≤ h₀ := by
      rw [hh]
      exact (Nat.le_succ s).trans (Nat.le_self_pow (by omega) _)
    rw [hhR]
    exact_mod_cast this
  have hℓpos : (0 : ℝ) < ℓ := by rw [hℓR]; positivity
  have hn0 : 0 < n := by positivity
  have hnℓ : (ℓ : ℝ) ^ 8 ≤ n := by rw [hnn]; exact_mod_cast hN
  set L := Real.log n with hLdef
  have hnL : n = Real.exp L := (Real.exp_log hn0).symm
  have hℓL : Real.log ℓ ≤ L / 8 := by
    have h3 := Real.log_le_log (by positivity) hnℓ
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  have hℓe : (ℓ : ℝ) ≤ Real.exp (L / 8) := (Real.log_le_iff_le_exp hℓpos).1 hℓL
  have haL : a ≤ L := by
    refine haℓ.trans ?_
    have : (s : ℝ) * (s + 1) ^ (r - 1) = ℓ := by rw [hℓ, hh]; push_cast; ring
    rw [this]
    linarith
  have hL45 : 45 ≤ L := ha.trans haL
  have hrL : (r : ℝ) + 2 ≤ L / 8 := by
    refine le_trans ?_ hℓL
    rw [Real.le_log_iff_exp_le hℓpos, hℓR, hhR, hh]
    push_cast
    exact exp_add_two_le hs r hr
  -- the number of coins
  set b := ⌈4 * h ^ 2 * L / ℓ⌉₊ with hb
  set m : ℝ := b * ℓ with hm
  have hm1 : 4 * h ^ 2 * L ≤ m := by
    have := Nat.le_ceil (4 * h ^ 2 * L / ℓ)
    rwa [div_le_iff₀ hℓpos] at this
  have hm2 : m ≤ 5 * h ^ 2 * L := by
    have h1 : (b : ℝ) < 4 * h ^ 2 * L / ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : m ≤ (4 * h ^ 2 * L / ℓ + 1) * ℓ := mul_le_mul_of_nonneg_right h1.le hℓpos.le
    have h3 : (4 * h ^ 2 * L / ℓ + 1) * ℓ = 4 * h ^ 2 * L + ℓ := by field_simp
    have h4 : (ℓ : ℝ) ≤ h ^ 2 := by rw [hℓR, sq]; gcongr
    nlinarith [sq_nonneg h]
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm1
  have hb0 : 0 < b := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [hm, h0] at hm0
    simp at hm0
  -- the bound for the shared part
  set t := √((r + 1 / 4) * (b * h) * L) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = (r + 1 / 4) * (b * h) * L := Real.sq_sqrt (by positivity)
  have htsq' : t ^ 2 ≤ δ * m * L := by
    rw [htsq, hm, hℓR]
    calc (r + 1 / 4) * (b * h) * L ≤ δ * s * (b * h) * L := by gcongr
      _ = _ := by ring
  set T := ⌊t⌋₊ with hT
  have hTt : (T : ℝ) ≤ t := Nat.floor_le ht0
  obtain ⟨hAm, hAsq⟩ := target_bounds (A := T + h) (by positivity) (by linarith) hH hHh hL45 hm1
    htsq' hδ1 hα0 hα
  have hAm' : T + h₀ ≤ b * ℓ := by
    rw [hm, hhR] at hAm
    exact_mod_cast hAm
  have h1m : 1 ≤ b * ℓ := Nat.mul_pos hb0 (by exact_mod_cast hℓpos)
  have hαL : 0 ≤ α * L := mul_nonneg hα0 (by linarith)
  have h9 := nine_mul_factorial_le hs r hr hrs
  rw [← hh, ← hℓ] at h9
  have h9' : 9 * ((r * r ! : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast h9
  have hℓ294 : 294 ≤ (ℓ : ℝ) := by rw [hℓR]; nlinarith
  have hmcast : ((b * ℓ : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  have h1sq : 1 ≤ √m := Real.one_le_sqrt.2 (by rw [← hmcast]; exact_mod_cast h1m)
  have hnr : (1 : ℝ) ≤ n ^ r := one_le_pow₀ (by rw [hnn]; exact_mod_cast Nat.succ_pos N)
  refine exists_signs_of_log_le (b := b) (T := T) (β := 2 * (n ^ r * ℓ ^ 2)⁻¹)
    (p := Real.exp (-(α * L + 1)) / (2 * √m)) (by omega) (by omega) (by omega) hN
    ((Nat.le_mul_of_pos_left _ (by norm_num)).trans h9) hAm'
    (by positivity) ?_ ?_ (by positivity) ?_ ?_ ?_ ?_ hc₀ hε
  · rw [div_le_one (by positivity)]
    have : Real.exp (-(α * L + 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  · intro d hd
    have := exp_le_choose (b * ℓ) (T + h₀) h1m hAm' (α * L + 1) (by
      rw [hmcast]
      push_cast
      exact hAsq) d hd
    rwa [hmcast] at this
  · have h1 : (294 : ℝ) ^ 2 ≤ n ^ r * ℓ ^ 2 := by
      calc (294 : ℝ) ^ 2 = 1 * 294 ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h2 := inv_anti₀ (by norm_num) h1
    norm_num at h2 ⊢
    linarith
  · -- Hoeffding's inequality
    intro Y σ hσ hY
    have h1 := card_lt_abs_sum_le (b := b) Y σ hσ t ht0 (by
      rw [hY]; exact Nat.mul_pos hb0 (by positivity))
    refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (h1.trans ?_)
    · have hz := (mem_filter.1 hz).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 : t < T + 1 := Nat.lt_floor_add_one t
      have h3 : ((T : ℤ) + 1 : ℤ) ≤ |∑ i ∈ Y, σ i * coinVal (z i)| := hz
      have h4 : ((T : ℝ) + 1) ≤ |((∑ i ∈ Y, σ i * coinVal (z i) : ℤ) : ℝ)| := by
        exact_mod_cast h3
      linarith
    · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h2 : t ^ 2 / (b * #Y) = r * L + L / 4 := by
        rw [hY, ← hh, ← hhR, htsq]
        have : (0 : ℝ) < b := by exact_mod_cast hb0
        field_simp
      rw [h2, Real.exp_neg, Real.exp_add, Real.exp_nat_mul, ← hnL]
      refine inv_anti₀ (by positivity) ?_
      gcongr
      calc (ℓ : ℝ) ^ 2 ≤ Real.exp (L / 8) ^ 2 := by gcongr
        _ = Real.exp (L / 4) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · -- the shared events in the local lemma
    have h1 : n ^ r * (ℓ * (r * r ! : ℕ) * (2 * (n ^ r * ℓ ^ 2)⁻¹)) =
        2 * (r * r ! : ℕ) / ℓ := by
      field_simp
    rw [h1, div_le_iff₀ hℓpos]
    linarith
  · -- the hitting probability
    rw [← hnn, ← hLdef]
    conv_rhs => rw [hnL]
    refine mul_le_exp_mul (by linarith) hrL ?_ hm0 hm2 (by linarith) haL hκ hnum
    refine le_trans ?_ hℓe
    rw [hℓR]
    gcongr

/-- **Proposition B.5 of arXiv:2612.30206 for `r ≥ 3` and `s ≥ 6`**, `s ≥ 2 (r - 1)`. -/
theorem signsStmt_of_three_le {r s : ℕ} (hr : 3 ≤ r) (hs : 6 ≤ s) (hrs : 2 * (r - 1) ≤ s) :
    SignsStmt r s ((s * (s + 1) ^ (r - 1)) ^ 8) := by
  have hs6 : (6 : ℝ) ≤ s := by exact_mod_cast hs
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hexp : ∀ (i : ℕ) (x : ℝ), (i : ℝ) ≤ x → (2.7 : ℝ) ^ i ≤ Real.exp x := by
    intro i x hx
    calc (2.7 : ℝ) ^ i ≤ Real.exp 1 ^ i := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ = Real.exp i := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := Real.exp_le_exp.2 hx
  rcases hr.eq_or_lt with rfl | hr4
  · refine signsStmt_of_exponent (δ := 13 / 24) (α := 11 / 20) (a := 45) (H := 49) le_rfl hs hrs
      ?_ (by norm_num) (by norm_num) le_rfl ?_ (by norm_num) le_rfl ?_ (by norm_num) ?_
    · push_cast; linarith
    · norm_num; nlinarith
    · have h1 := div_le_log (x := 294) (by norm_num) 45 8 (by norm_num) (by norm_num)
      have h2 : Real.log 294 ≤ Real.log (s * (s + 1) ^ (3 - 1)) := by
        refine Real.log_le_log (by norm_num) ?_
        calc (294 : ℝ) = 6 * (6 + 1) ^ (3 - 1) := by norm_num
          _ ≤ _ := by gcongr
      push_cast at h1
      linarith
    · refine le_trans ?_ (hexp 14 _ (by norm_num))
      norm_num
      linarith
  · have hr4 : 4 ≤ r := hr4
    have hpow : (343 : ℝ) ≤ (s + 1) ^ (r - 1) := by
      calc (343 : ℝ) = (6 + 1) ^ 3 := by norm_num
        _ ≤ ((s : ℝ) + 1) ^ 3 := by gcongr
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    refine signsStmt_of_exponent (δ := 17 / 24) (α := 71 / 100) (a := 61) (H := 343) hr hs hrs
      ?_ le_rfl (by norm_num) (by norm_num) hpow (by norm_num) (by norm_num) ?_ (by norm_num) ?_
    · have h1 : (2 : ℝ) * r ≤ s + 2 := by exact_mod_cast (by omega : 2 * r ≤ s + 2)
      linarith
    · have h1 := div_le_log (x := 2058) (by norm_num) 61 8 (by norm_num) (by norm_num)
      have h2 : Real.log 2058 ≤ Real.log (s * (s + 1) ^ (r - 1)) := by
        refine Real.log_le_log (by norm_num) ?_
        calc (2058 : ℝ) = 6 * 343 := by norm_num
          _ ≤ _ := by gcongr
      push_cast at h1
      linarith
    · refine le_trans ?_ (hexp 10 _ (by norm_num))
      norm_num
      linarith

/-! ### The printed bound -/

/-- **Proposition B.5 of arXiv:2612.30206.** Let `r, k ≥ 2`, and `k ≥ 3` or `r ≥ 3`. With
`s = (r - 1) k` and `ℓ = s (s + 1)^{r - 1}`, the numbers `z_U` exist for all simplices with at least
`ℓ ^ 8` vertices. -/
theorem signsStmt_pow_eight {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : 3 ≤ k ∨ 3 ≤ r) :
    SignsStmt r ((r - 1) * k) (((r - 1) * k * ((r - 1) * k + 1) ^ (r - 1)) ^ 8) := by
  rcases hr.eq_or_lt with rfl | hr3
  · exact signsStmt_of_eq_two (by omega)
  have hr3 : 3 ≤ r := hr3
  by_cases h : r = 3 ∧ k = 2
  · obtain ⟨rfl, rfl⟩ := h
    exact signsStmt_three_four
  refine signsStmt_of_three_le hr3 ?_ (by nlinarith [Nat.mul_le_mul_left (r - 1) hk])
  rcases (by omega : 3 ≤ k ∨ 4 ≤ r) with h | h
  · exact Nat.mul_le_mul (by omega : 2 ≤ r - 1) h
  · exact Nat.mul_le_mul (by omega : 3 ≤ r - 1) hk

end TopComb.TolerantTverberg.Dimension
