module

public import TopComb.MetricThickening.Circle.Arc
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# The sign pattern of the numbers `α_i` (Lemma 19)

For points `t_0, …, t_{2k}` of the circle with no two equal or antipodal, arXiv:1907.06276
(Section 4) considers the numbers `α_i(t_0, …, t_{2k}) = ∏_{j ≠ i} sin(t_j − t_i)`
(`TopComb.CircleThickening.alphaProd`) and the counts `χ(t_i) = #{t_j ∈ (t_i + π, t_i)_{S¹}}`
(`TopComb.CircleThickening.chiCount`). Lemma 19: the `α_i` all have the same sign if and only if
`χ(t_i) = k` for all `i` (`TopComb.CircleThickening.sign_alphaProd_eq_iff_chiCount`).

The proof follows the paper: `sign α_i = (−1)^{χ(t_i)}`, `Σ_i χ(t_i) = k(2k+1)`, and along the
points in counterclockwise order `χ` increases by at most one from each point to the next. The
last step is shown for all configurations (a point `t_j ≠ t_i` in the half circle clockwise of the
next point `t_{i+1}` is in the half circle clockwise of `t_i`), so the case of points in a
semicircle needs no separate treatment. The counterclockwise order is obtained by sorting the
representatives in `[0, 2π)`.
-/

noncomputable section

namespace TopComb.CircleThickening

open Real Finset

/-- The number `α_i(t_0, …, t_{n−1}) = ∏_{j ≠ i} sin(t_j − t_i)` of arXiv:1907.06276,
Section 4. -/
def alphaProd {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∏ j ∈ univ.erase i, sin (t j - t i)

open scoped Classical in
/-- The count `χ(t_i) = #{t_j | t_j ∈ (t_i + π, t_i)_{S¹}}` of arXiv:1907.06276, Lemma 19. -/
def chiCount {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : ℕ :=
  #{j | t j ∈ openArc (t i + π) (t i)}

/-- The sign of a product of nonzero reals is `(−1)` to the number of negative factors. -/
theorem sign_prod_eq_neg_one_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ s, f j ≠ 0) :
    SignType.sign (∏ j ∈ s, f j) = (-1) ^ #{j ∈ s | f j < 0} := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sign_mul, ih (fun j hj => hf j (mem_insert_of_mem hj)), filter_insert]
    rcases lt_or_gt_of_ne (hf a (mem_insert_self a s)) with h | h
    · simp only [h, ↓reduceIte]
      rw [card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1), pow_succ, sign_neg h,
        mul_comm]
    · simp only [not_lt.mpr h.le, ↓reduceIte]
      rw [sign_pos h, one_mul]

section

variable {n : ℕ} {t : Fin n → ℝ}

/-- No two points equal or antipodal: the sines of the differences do not vanish. -/
theorem sin_sub_ne_zero_of_angle
    (ht : ∀ i j, i ≠ j → (t i : Real.Angle) ≠ t j ∧ (t i : Real.Angle) ≠ (t j + π : ℝ))
    {i j : Fin n} (hij : i ≠ j) : sin (t j - t i) ≠ 0 := by
  rw [ne_eq, ← Real.Angle.sin_coe, Real.Angle.sin_eq_zero_iff, Real.Angle.coe_sub, sub_eq_zero]
  rintro (h | h)
  · exact (ht i j hij).1 h.symm
  · rw [sub_eq_iff_eq_add] at h
    exact (ht j i hij.symm).2 (by rw [h, Real.Angle.coe_add, add_comm])

theorem chiCount_eq (t : Fin n → ℝ) (i : Fin n) :
    chiCount t i = #{j | sin (t j - t i) < 0} := by
  classical
  rw [chiCount]
  congr 1
  exact filter_congr fun j _ => mem_openArc_add_pi_iff

/-- `sign α_i = (−1)^{χ(t_i)}`. -/
theorem sign_alphaProd
    (ht : ∀ i j, i ≠ j → (t i : Real.Angle) ≠ t j ∧ (t i : Real.Angle) ≠ (t j + π : ℝ))
    (i : Fin n) : SignType.sign (alphaProd t i) = (-1) ^ chiCount t i := by
  classical
  rw [alphaProd, sign_prod_eq_neg_one_pow _ _ fun j hj =>
    sin_sub_ne_zero_of_angle ht (ne_of_mem_erase hj).symm, chiCount_eq]
  congr 2
  ext j
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
  rintro h rfl
  simp at h

/-- Property (i) in the proof of Lemma 19 of arXiv:1907.06276: `Σ_i χ(t_i) = n(n−1)/2`, counted
twice. -/
theorem two_mul_sum_chiCount
    (ht : ∀ i j, i ≠ j → (t i : Real.Angle) ≠ t j ∧ (t i : Real.Angle) ≠ (t j + π : ℝ)) :
    2 * ∑ i, chiCount t i = n * (n - 1) := by
  classical
  -- `χ'_i` counts the points with positive sine
  have hpair : ∀ i, chiCount t i + #{j | 0 < sin (t j - t i)} = n - 1 := by
    intro i
    have h1 : #{j | sin (t j - t i) < 0} = #{j ∈ univ.erase i | sin (t j - t i) < 0} := by
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun h => ⟨by rintro rfl; simp at h, h⟩, fun h => h.2⟩
    have h2 : #{j | 0 < sin (t j - t i)} =
        #{j ∈ univ.erase i | ¬ sin (t j - t i) < 0} := by
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, not_lt]
      constructor
      · intro h
        exact ⟨by rintro rfl; simp at h, h.le⟩
      · rintro ⟨hj, h⟩
        exact lt_of_le_of_ne h (sin_sub_ne_zero_of_angle ht (Ne.symm hj)).symm
    rw [chiCount_eq, h1, h2, card_filter_add_card_filter_not, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  have hswap : ∑ i, #{j | 0 < sin (t j - t i)} = ∑ i, chiCount t i := by
    simp only [chiCount_eq, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [show t i - t j = -(t j - t i) by ring, sin_neg, neg_pos]
  calc 2 * ∑ i, chiCount t i = ∑ i, (chiCount t i + #{j | 0 < sin (t j - t i)}) := by
        rw [sum_add_distrib, hswap, two_mul]
    _ = n * (n - 1) := by simp [hpair]

end

/-- If `x` has no representative in the real interval `(a, b)`, is not the point `a`, and lies in
the open half circle clockwise of `b`, then it lies in the open half circle clockwise of `a`. -/
theorem sin_sub_neg_of_gap {a b x : ℝ} (hab : a < b) (hxa : (x : Real.Angle) ≠ a)
    (hgap : ∀ y : ℝ, (y : Real.Angle) = x → y ∉ Set.Ioo a b) (hxb : sin (x - b) < 0) :
    sin (x - a) < 0 := by
  set y := toIocMod two_pi_pos (b - 2 * π) x with hy
  obtain ⟨hy0, hy1⟩ := toIocMod_mem_Ioc two_pi_pos (b - 2 * π) x
  have hxy := self_sub_toIocMod_eq_mul two_pi_pos (b - 2 * π) x
  rw [← hy] at hxy
  have hyx : (y : Real.Angle) = x := by
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨-toIocDiv two_pi_pos (b - 2 * π) x, by push_cast; linarith⟩
  have hsb : sin (y - b) < 0 := by
    rwa [sin_eq_of_coe_eq (by rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hyx] :
      ((y - b : ℝ) : Real.Angle) = (x - b : ℝ))]
  -- `y` lies in `(b − π, b)`
  have hyb : b - π < y := by
    by_contra hle
    push Not at hle
    have : 0 ≤ sin (y - b + 2 * π) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [sin_add_two_pi] at this
    linarith
  have hyb' : y < b := lt_of_le_of_ne (by linarith) fun h => by
    rw [h, sub_self, sin_zero] at hsb
    exact lt_irrefl _ hsb
  have hya : y < a := by
    rcases lt_trichotomy y a with h | h | h
    · exact h
    · exact absurd (h ▸ hyx).symm hxa
    · exact absurd ⟨h, hyb'⟩ (hgap y hyx)
  have : sin (y - a) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  rwa [sin_eq_of_coe_eq (by rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hyx] :
    ((y - a : ℝ) : Real.Angle) = (x - a : ℝ))] at this

theorem neg_one_pow_eq_neg_one_pow_iff (a b : ℕ) :
    ((-1 : SignType) ^ a = (-1) ^ b) ↔ a % 2 = b % 2 := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb <;>
    simp only [ha.neg_one_pow, hb.neg_one_pow] <;>
    simp only [Nat.even_iff, Nat.odd_iff] at ha hb <;> simp [ha, hb]

/-- **Lemma 19** of arXiv:1907.06276. Let `t_0, …, t_{2k} ∈ S¹` with no two points equal or
antipodal. Then the numbers `α_i(t_0, …, t_{2k})` have the same sign for all `i` if and only if
`χ(t_i) = #{t_j | t_j ∈ (t_i + π, t_i)_{S¹}} = k` for all `i`. -/
theorem sign_alphaProd_eq_iff_chiCount (k : ℕ) (t : Fin (2 * k + 1) → ℝ)
    (ht : ∀ i j, i ≠ j → (t i : Real.Angle) ≠ t j ∧ (t i : Real.Angle) ≠ (t j + π : ℝ)) :
    (∀ i j, SignType.sign (alphaProd t i) = SignType.sign (alphaProd t j)) ↔
      ∀ i, chiCount t i = k := by
  classical
  simp only [sign_alphaProd ht, neg_one_pow_eq_neg_one_pow_iff]
  refine ⟨fun hpar => ?_, fun h i j => by rw [h, h]⟩
  -- representatives in `[0, 2π)`, sorted
  set r : Fin (2 * k + 1) → ℝ := fun j => toIcoMod two_pi_pos 0 (t j) with hr
  have hr_mem : ∀ j, r j ∈ Set.Ico 0 (2 * π) := fun j => by
    simpa using toIcoMod_mem_Ico' two_pi_pos (t j)
  have hr_coe : ∀ j, (r j : Real.Angle) = t j := fun j => by
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    refine ⟨-toIcoDiv two_pi_pos 0 (t j), ?_⟩
    have := self_sub_toIcoMod_eq_mul two_pi_pos 0 (t j)
    push_cast
    simp only [hr]
    linarith
  have hr_eq : ∀ j y, y ∈ Set.Ico 0 (2 * π) → (y : Real.Angle) = t j → r j = y := by
    intro j y hy hyj
    simp only [hr]
    rw [toIcoMod_eq_iff]
    obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hyj.symm
    exact ⟨by simpa using hy, z, by rw [zsmul_eq_mul]; linarith⟩
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact (ht i j hne).1 (by rw [← hr_coe i, ← hr_coe j, hij])
  set σ := Tuple.sort r with hσ
  set s : Fin (2 * k + 1) → ℝ := r ∘ σ with hs_def
  have hs : StrictMono s :=
    (Tuple.monotone_sort r).strictMono_of_injective (hr_inj.comp σ.injective)
  have hs_coe : ∀ m, (s m : Real.Angle) = t (σ m) := fun m => hr_coe (σ m)
  have hs_mem : ∀ m, s m ∈ Set.Ico 0 (2 * π) := fun m => hr_mem (σ m)
  -- the representative of `t j` is `s (σ⁻¹ j)`
  have hs_inv : ∀ j, s (σ.symm j) = r j := fun j => by simp [hs_def]
  -- consecutive points: `P_q ⊆ insert p P_p` gives `χ_q ≤ χ_p + 1`
  have hstep : ∀ (p q : Fin (2 * k + 1)) (a b : ℝ), a < b → (a : Real.Angle) = t p →
      (b : Real.Angle) = t q → (∀ j, ∀ y : ℝ, (y : Real.Angle) = t j → y ∉ Set.Ioo a b) →
      chiCount t q ≤ chiCount t p + 1 := by
    intro p q a b hab hap hbq hgap
    rw [chiCount_eq, chiCount_eq]
    refine (card_le_card ?_).trans (card_insert_le p _)
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    rw [mem_insert, mem_filter]
    by_cases hjp : j = p
    · exact Or.inl hjp
    · refine Or.inr ⟨mem_univ _, ?_⟩
      have hxb : sin (t j - b) < 0 := by
        rwa [sin_eq_of_coe_eq (by rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hbq] :
          ((t j - b : ℝ) : Real.Angle) = (t j - t q : ℝ))]
      have := sin_sub_neg_of_gap hab (by rw [hap]; exact (ht j p hjp).1) (hgap j) hxb
      rwa [sin_eq_of_coe_eq (by rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hap] :
          ((t j - a : ℝ) : Real.Angle) = (t j - t p : ℝ))] at this
  set c : Fin (2 * k + 1) → ℕ := fun m => chiCount t (σ m) with hc
  -- parity turns `≤ + 1` into `≤`
  have hle : ∀ p q, chiCount t q ≤ chiCount t p + 1 → chiCount t q ≤ chiCount t p := by
    intro p q h
    have := hpar p q
    omega
  have hsucc : ∀ m : Fin (2 * k), c m.succ ≤ c m.castSucc := by
    intro m
    refine hle _ _ (hstep _ _ (s m.castSucc) (s m.succ) (hs Fin.castSucc_lt_succ)
      (hs_coe _) (hs_coe _) ?_)
    rintro j y hyj ⟨h1, h2⟩
    have hy : y ∈ Set.Ico 0 (2 * π) := ⟨(hs_mem _).1.trans h1.le, h2.trans (hs_mem _).2⟩
    rw [← hr_eq j y hy hyj, ← hs_inv] at h1 h2
    have h1' := hs.lt_iff_lt.mp h1
    have h2' := hs.lt_iff_lt.mp h2
    rw [Fin.lt_def] at h1' h2'
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega
  have hwrap : c 0 ≤ c (Fin.last _) := by
    refine hle _ _ (hstep _ _ (s (Fin.last _)) (s 0 + 2 * π) (by linarith [(hs_mem (Fin.last _)).2,
      (hs_mem 0).1]) (hs_coe _) (by rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero,
      hs_coe]) ?_)
    rintro j y hyj ⟨h1, h2⟩
    rcases lt_or_ge y (2 * π) with hy | hy
    · have hy' : y ∈ Set.Ico 0 (2 * π) := ⟨(hs_mem _).1.trans h1.le, hy⟩
      rw [← hr_eq j y hy' hyj, ← hs_inv] at h1
      exact absurd (Fin.le_last _) (not_le.mpr (hs.lt_iff_lt.mp h1))
    · have hy' : y - 2 * π ∈ Set.Ico 0 (2 * π) := ⟨by linarith, by linarith [(hs_mem 0).2]⟩
      have hyj' : ((y - 2 * π : ℝ) : Real.Angle) = t j := by
        rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero, hyj]
      have h2' : y - 2 * π < s 0 := by linarith
      rw [← hr_eq j _ hy' hyj', ← hs_inv] at h2'
      exact absurd (Fin.zero_le _) (not_le.mpr (hs.lt_iff_lt.mp h2'))
  have hanti : Antitone c := Fin.antitone_iff_succ_le.mpr hsucc
  have hconst : ∀ m, c m = c 0 := fun m =>
    le_antisymm (hanti (Fin.zero_le m)) (hwrap.trans (hanti (Fin.le_last m)))
  have hall : ∀ i, chiCount t i = c 0 := fun i => by
    rw [← hconst (σ.symm i)]
    simp [hc]
  have hsum := two_mul_sum_chiCount ht
  simp only [hall, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  intro i
  rw [hall i]
  have : 2 * k + 1 - 1 = 2 * k := by omega
  rw [this] at hsum
  have h2 : (2 * k + 1) * (2 * c 0) = (2 * k + 1) * (2 * k) := by linarith
  have := Nat.eq_of_mul_eq_mul_left (by omega) h2
  omega

end TopComb.CircleThickening
