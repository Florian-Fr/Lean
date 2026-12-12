module

public import TopComb.MassPartition.MomentCurve.Classify

/-!
# Scaling the intervals off the walls

The zeros of the reference map lie on the walls `x₀ = y₀` of `region₀` only if
`cutVal c (cutSet S) = cutVal c (cutSet Sᶜ)` for some `S` with `|S| = m/2`
(`ref_not_mem_zeroSet_wall`). Scaling the intervals by `κ > 0` scales the roots, and the
coefficients `π_i` of `rootPoly A` become `κ^{c-i} π_i`; for root sets `A ≠ B` of size `c` the
equality of the values `cutVal` becomes a nonzero polynomial equation in `κ`
(`wallPoly_ne_zero`, since the coefficients of `∏ (X − r)` with `r > 0` alternate in sign).
Hence all but finitely many scales avoid the walls (`exists_scale_cutVal_ne`); the intervals
`κ (a_l, b_l)` are the intervals of arXiv:1509.02959, Section 4, in general position.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace TopComb.MassPartition

variable {c m : ℕ}

/-! ### Coefficients of `rootPoly` -/

theorem coeff_prod_X_add_C_nonneg {A : Finset ℝ} (hA : ∀ r ∈ A, 0 ≤ r) (i : ℕ) :
    0 ≤ (∏ r ∈ A, (X + C r)).coeff i := by
  classical
  induction A using Finset.induction_on generalizing i with
  | empty => simp only [prod_empty, coeff_one]; split_ifs <;> norm_num
  | insert r A hr ih =>
    rw [prod_insert hr, coeff_mul]
    refine sum_nonneg fun p _ => mul_nonneg ?_ (ih (fun s hs => hA s (mem_insert_of_mem hs)) _)
    have := hA r (mem_insert_self r A)
    simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> linarith

/-- The coefficients of `rootPoly A` alternate in sign for nonnegative roots. -/
theorem sign_coeff_rootPoly {A : Finset ℝ} (hA : ∀ r ∈ A, 0 ≤ r) (i : ℕ) :
    0 ≤ (-1) ^ (i + A.card) * (rootPoly A).coeff i := by
  have hcomp : (rootPoly A).comp (C (-1) * X) = C ((-1) ^ A.card) * ∏ r ∈ A, (X + C r) := by
    refine Polynomial.funext fun t => ?_
    simp only [eval_comp, eval_mul, eval_C, eval_X, eval_rootPoly, eval_prod, eval_add]
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun r _ => by ring
  have h := congrArg (fun p => p.coeff i) hcomp
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at h
  have hE := coeff_prod_X_add_C_nonneg hA i
  have : (-1 : ℝ) ^ (i + A.card) * (rootPoly A).coeff i = (∏ r ∈ A, (X + C r)).coeff i := by
    calc (-1 : ℝ) ^ (i + A.card) * (rootPoly A).coeff i
        = (-1) ^ A.card * ((rootPoly A).coeff i * (-1) ^ i) := by ring
      _ = (-1) ^ A.card * ((-1) ^ A.card * (∏ r ∈ A, (X + C r)).coeff i) := by rw [h]
      _ = ((-1) ^ A.card * (-1) ^ A.card) * (∏ r ∈ A, (X + C r)).coeff i := by ring
      _ = _ := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [this]
  exact hE

/-- Scaling the roots by `κ ≠ 0`: `κ^i π^{κA}_i = κ^{|A|} π^A_i`. -/
theorem coeff_rootPoly_image {κ : ℝ} (hκ : κ ≠ 0) (A : Finset ℝ) (i : ℕ) :
    (rootPoly (A.image (κ * ·))).coeff i * κ ^ i = κ ^ A.card * (rootPoly A).coeff i := by
  have hcomp : (rootPoly (A.image (κ * ·))).comp (C κ * X) = C (κ ^ A.card) * rootPoly A := by
    refine Polynomial.funext fun t => ?_
    simp only [eval_comp, eval_mul, eval_C, eval_X, eval_rootPoly]
    rw [prod_image fun _ _ _ _ h => mul_left_cancel₀ hκ h, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun r _ => by ring
  have h := congrArg (fun p => p.coeff i) hcomp
  simpa only [comp_C_mul_X_coeff, coeff_C_mul] using h

theorem card_image_mul {κ : ℝ} (hκ : κ ≠ 0) (A : Finset ℝ) : (A.image (κ * ·)).card = A.card :=
  card_image_of_injective _ fun _ _ h => mul_left_cancel₀ hκ h

/-! ### The wall polynomial -/

/-- The polynomial in `κ` whose roots are the scales at which the values `cutVal` of the scaled
root sets `κ A`, `κ B` of size `c` agree. -/
def wallPoly (c : ℕ) (A B : Finset ℝ) : ℝ[X] :=
  ∑ i : Fin (c + 1), C ((rootPoly A).coeff 0 ^ 2 * (rootPoly B).coeff i ^ 2 -
    (rootPoly B).coeff 0 ^ 2 * (rootPoly A).coeff i ^ 2) * X ^ (2 * (c - i))

theorem coeff_wallPoly (A B : Finset ℝ) (i : Fin (c + 1)) :
    (wallPoly c A B).coeff (2 * (c - i)) = (rootPoly A).coeff 0 ^ 2 * (rootPoly B).coeff i ^ 2 -
      (rootPoly B).coeff 0 ^ 2 * (rootPoly A).coeff i ^ 2 := by
  simp only [wallPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    have : 2 * (c - i) ≠ 2 * (c - j) := by
      have := i.isLt; have := j.isLt
      intro h; exact hj (Fin.ext (by omega))
    simp [this]
  · simp

/-- **The wall polynomial is nonzero** for different sets `A ≠ B` of `c` positive numbers. -/
theorem wallPoly_ne_zero {A B : Finset ℝ} (hA : ∀ r ∈ A, 0 < r) (hB : ∀ r ∈ B, 0 < r)
    (hAc : A.card = c) (hBc : B.card = c) (hAB : A ≠ B) : wallPoly c A B ≠ 0 := by
  intro h0
  have hd : ∀ i : Fin (c + 1), (rootPoly A).coeff 0 ^ 2 * (rootPoly B).coeff i ^ 2 =
      (rootPoly B).coeff 0 ^ 2 * (rootPoly A).coeff i ^ 2 := fun i => by
    have := coeff_wallPoly (c := c) A B i
    rw [h0, coeff_zero] at this
    linarith
  have hlcA : (rootPoly A).coeff c = 1 := by
    rw [← hAc, ← natDegree_rootPoly]; exact rootPoly_monic A
  have hlcB : (rootPoly B).coeff c = 1 := by
    rw [← hBc, ← natDegree_rootPoly]; exact rootPoly_monic B
  have h00 := hd (Fin.last c)
  simp only [Fin.val_last, hlcA, hlcB, one_pow, mul_one] at h00
  have hA0 := rootPoly_coeff_zero_ne_zero hA
  have hcoeff : ∀ i, (rootPoly A).coeff i = (rootPoly B).coeff i := by
    intro i
    by_cases hi : i ≤ c
    · have h := hd ⟨i, Nat.lt_succ_of_le hi⟩
      simp only at h
      rw [h00] at h
      have hsq : (rootPoly A).coeff i ^ 2 = (rootPoly B).coeff i ^ 2 :=
        (mul_left_cancel₀ (pow_ne_zero 2 (rootPoly_coeff_zero_ne_zero hB)) h).symm
      have sA := sign_coeff_rootPoly (fun r hr => (hA r hr).le) i
      have sB := sign_coeff_rootPoly (fun r hr => (hB r hr).le) i
      rw [hAc] at sA
      rw [hBc] at sB
      have hs : ((-1 : ℝ) ^ (i + c)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have : (-1 : ℝ) ^ (i + c) * (rootPoly A).coeff i =
          (-1) ^ (i + c) * (rootPoly B).coeff i := by
        refine (sq_eq_sq₀ sA sB).mp ?_
        rw [mul_pow, mul_pow, hsq]
      exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) this
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rootPoly]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_rootPoly]; omega)]
  have hP : rootPoly A = rootPoly B := by ext i; exact hcoeff i
  have := congrArg Polynomial.roots hP
  rw [roots_rootPoly, roots_rootPoly] at this
  exact hAB (Finset.val_inj.mp this)

theorem coefNorm_sq {P : ℝ[X]} : coefNorm c P ^ 2 = ∑ j : Fin (c + 1), P.coeff j ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Equal values `cutVal` of `κ A`, `κ B` make `κ` a root of the wall polynomial. -/
theorem eval_wallPoly_eq_zero {A B : Finset ℝ} (hA : ∀ r ∈ A, 0 < r) (hB : ∀ r ∈ B, 0 < r)
    (hAc : A.card = c) (hBc : B.card = c) {κ : ℝ} (hκ : 0 < κ)
    (h : cutVal c (A.image (κ * ·)) = cutVal c (B.image (κ * ·))) :
    (wallPoly c A B).eval κ = 0 := by
  have hc : ∀ (D : Finset ℝ), D.card = c → ∀ i : Fin (c + 1),
      (rootPoly (D.image (κ * ·))).coeff i = κ ^ (c - i) * (rootPoly D).coeff i := by
    intro D hD i
    have h := coeff_rootPoly_image hκ.ne' D i
    rw [hD] at h
    have hi : κ ^ c = κ ^ (c - i) * κ ^ (i : ℕ) := by
      rw [← pow_add]; congr 1; have := i.isLt; omega
    rw [hi] at h
    exact mul_right_cancel₀ (pow_ne_zero _ hκ.ne') (by rw [h]; ring)
  have hpos : ∀ D : Finset ℝ, (∀ r ∈ D, 0 < r) → D.card = c →
      0 < coefNorm c (rootPoly (D.image (κ * ·))) := fun D hD hDc =>
    coefNorm_pos (rootPoly_ne_zero _) (by rw [natDegree_rootPoly, card_image_mul hκ.ne', hDc])
  have hpA := hpos A hA hAc
  have hpB := hpos B hB hBc
  rw [cutVal, cutVal, div_eq_div_iff hpA.ne' hpB.ne'] at h
  have h2 := congrArg (· ^ 2) h
  simp only [mul_pow, sq_abs, coefNorm_sq] at h2
  have hc0 : ∀ D : Finset ℝ, D.card = c →
      (rootPoly (D.image (κ * ·))).coeff 0 = κ ^ c * (rootPoly D).coeff 0 := fun D hD => by
    simpa using hc D hD 0
  rw [hc0 A hAc, hc0 B hBc] at h2
  simp only [hc A hAc, hc B hBc] at h2
  have hκc : (κ ^ c) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hκ.ne')
  simp only [wallPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have key : (κ ^ c) ^ 2 * ∑ i : Fin (c + 1), ((rootPoly A).coeff 0 ^ 2 *
      (rootPoly B).coeff i ^ 2 - (rootPoly B).coeff 0 ^ 2 * (rootPoly A).coeff i ^ 2) *
        κ ^ (2 * (c - i)) = 0 := by
    rw [mul_sum]
    have e1 := h2
    rw [mul_sum, mul_sum] at e1
    rw [← sub_eq_zero, ← sum_sub_distrib] at e1
    rw [← e1]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_mul]
    ring
  exact (mul_eq_zero.mp key).resolve_left hκc

/-! ### Scaled intervals -/

theorem quarter_mul (κ : ℝ) (a b : Fin m → ℝ) (l : Fin m) (k : ℕ) :
    quarter (fun l => κ * a l) (fun l => κ * b l) l k = κ * quarter a b l k := by
  simp only [quarter]; ring

theorem cutSet_mul (κ : ℝ) (a b : Fin m → ℝ) (S : Finset (Fin m)) :
    cutSet (fun l => κ * a l) (fun l => κ * b l) S = (cutSet a b S).image (κ * ·) := by
  simp only [cutSet, image_union, image_image, quarter_mul, Function.comp_def]

theorem Intervals.mul {a b : Fin m → ℝ} (hI : Intervals a b) {κ : ℝ} (hκ : 0 < κ) :
    Intervals (fun l => κ * a l) (fun l => κ * b l) :=
  ⟨fun l => mul_lt_mul_of_pos_left (hI.lt l) hκ,
    fun l l' h => mul_le_mul_of_nonneg_left (hI.ord l l' h) hκ.le⟩

/-- **Scales off the walls.** For ordered intervals in `[0, ∞)` and `2c = 3m > 0`, some scale
`κ > 0` makes the values `cutVal` of all complementary cut sets with `|S| = m/2` different. -/
theorem exists_scale_cutVal_ne {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * c = 3 * m) (hm : 0 < m) :
    ∃ κ > 0, ∀ S : Finset (Fin m), 2 * S.card = m →
      cutVal c (cutSet (fun l => κ * a l) (fun l => κ * b l) S) ≠
        cutVal c (cutSet (fun l => κ * a l) (fun l => κ * b l) Sᶜ) := by
  classical
  set U : Finset ℝ := Finset.univ.biUnion fun S : Finset (Fin m) =>
    (wallPoly c (cutSet a b S) (cutSet a b Sᶜ)).roots.toFinset
  obtain ⟨κ, hκ, hκU⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset U
  refine ⟨κ, hκ, fun S hS heq => hκU ?_⟩
  have hcard : ∀ T : Finset (Fin m), 2 * T.card = m → (cutSet a b T).card = c := by
    intro T hT
    rw [hI.card_cutSet]
    have := Finset.card_compl_add_card T
    simp only [Fintype.card_fin] at this
    omega
  have hpos : ∀ T : Finset (Fin m), ∀ r ∈ cutSet a b T, 0 < r := fun T _ hr =>
    hI.cutSet_pos ha hr
  obtain ⟨l, hl⟩ : S.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hne : cutSet a b S ≠ cutSet a b Sᶜ := by
    intro h
    have hq : quarter a b l 2 ∈ cutSet a b S := mem_cutSet.mpr ⟨l, Or.inl ⟨hl, rfl⟩⟩
    rw [h, hI.mem_cutSet_of_mem (hI.quarter_mem l (by norm_num) (by norm_num))] at hq
    rcases hq with ⟨h1, -⟩ | ⟨-, h2 | h2⟩
    · exact (Finset.mem_compl.mp h1) hl
    · exact absurd (quarter_injective (hI.lt l) h2) (by norm_num)
    · exact absurd (quarter_injective (hI.lt l) h2) (by norm_num)
  rw [cutSet_mul, cutSet_mul] at heq
  have hroot := eval_wallPoly_eq_zero (hpos S) (hpos Sᶜ) (hcard S hS)
    (hcard Sᶜ (two_mul_card_compl hS)) hκ heq
  have hW := wallPoly_ne_zero (hpos S) (hpos Sᶜ) (hcard S hS)
    (hcard Sᶜ (two_mul_card_compl hS)) hne
  exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _,
    Multiset.mem_toFinset.mpr ((mem_roots hW).mpr hroot)⟩

end TopComb.MassPartition
