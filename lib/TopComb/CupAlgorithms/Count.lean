module

public import TopComb.CupAlgorithms.Batch
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A subexponential bound for the partition table

Weight each partition of size at most `d` by `exp(-t · size)`. The sum is bounded
by a product of geometric series. Expanding its logarithm, bounding the inner
geometric sum by `1/(nt)`, and using the Basel sum gives the exponent
`td + π²/(6t)`. This bounds the cumulative count in Section 5 of arXiv:2212.01633.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace TopComb.CupAlgorithms

variable {d : ℕ} {t : ℝ}

/-- Multiplicities of the positive parts from one to `d`. -/
def counts (d : ℕ) (L : List ℕ) (i : Fin d) := L.count (i.val + 1)

theorem counts_inj (d : ℕ) : Set.InjOn (counts d) (partitions d) := by
  intro L hL M hM he
  obtain ⟨hs, hp, hl⟩ := mem_partitions.mp hL
  obtain ⟨hs', hp', hm⟩ := mem_partitions.mp hM
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hs hs'
  apply List.perm_iff_count.mpr
  intro k
  by_cases h : 0 < k ∧ k ≤ d
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
    exact congrFun he ⟨k, by omega⟩
  · have h₁ : k ∉ L := fun hk => h ⟨hp _ hk, (List.le_sum_of_mem hk).trans hl⟩
    have h₂ : k ∉ M := fun hk => h ⟨hp' _ hk, (List.le_sum_of_mem hk).trans hm⟩
    simp [List.count_eq_zero_of_not_mem h₁, List.count_eq_zero_of_not_mem h₂]

theorem counts_sum {L : List ℕ} (h : L ∈ partitions d) :
    ∑ i, counts d L i * (i.val + 1) = L.sum := by
  induction L with
  | nil => simp [counts]
  | cons k L ih =>
    obtain ⟨hs, hp, hl⟩ := mem_partitions.mp h
    have hk := hp k List.mem_cons_self
    have hk' : k ≤ d := (List.le_sum_of_mem List.mem_cons_self).trans hl
    have hm : L ∈ partitions d := mem_partitions.mpr ⟨(List.pairwise_cons.mp hs).2,
      fun a ha => hp a (List.mem_cons_of_mem _ ha), (Nat.le_add_left _ k).trans hl⟩
    let a : Fin d := ⟨k - 1, by omega⟩
    have he (i : Fin d) : counts d (k :: L) i * (i.val + 1) =
        counts d L i * (i.val + 1) + if a = i then k else 0 := by
      simp only [counts, List.count_cons, beq_iff_eq, add_mul]
      have ha : a = i ↔ k = i.val + 1 := by
        rw [Fin.ext_iff]
        unfold a
        simp only
        omega
      simp only [ha]
      split <;> simp_all
    simp only [he, sum_add_distrib, ih hm, sum_ite_eq, mem_univ, ite_true, List.sum_cons,
      Nat.add_comm k]

/-- Ratio of the geometric series for copies of part `i+1`. -/
def ratio (t : ℝ) (i : ℕ) := exp (-(t * (i + 1)))

theorem ratio_lt_one (ht : 0 < t) (i : ℕ) : ratio t i < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

theorem weighted_le (d : ℕ) (ht : 0 < t) :
    (#(partitions d) : ℝ) * exp (-(t * d)) ≤
      ∏ i : Fin d, (1 - ratio t i.val)⁻¹ := by
  let w (i : Fin d) (j : ℕ) := ratio t i.val ^ j
  calc
    _ = ∑ _L ∈ partitions d, exp (-(t * d)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin d => range (d + 1)), ∏ i, w i (x i) := by
      apply sum_le_sum_of_injOn (counts d) (counts_inj d)
      · intro x hx
        obtain ⟨L, hL, rfl⟩ := mem_image.mp hx
        obtain ⟨-, hp, hl⟩ := mem_partitions.mp hL
        refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact List.count_le_length.trans ((L.length_le_sum_of_one_le hp).trans hl)
      · intro L hL
        simp only [w, ratio, ← Real.exp_nat_mul, ← exp_sum, exp_le_exp]
        have he (i : Fin d) : (counts d L i : ℝ) * -(t * (i.val + 1)) =
            -(t * ((counts d L i * (i.val + 1) : ℕ) : ℝ)) := by push_cast; ring
        simp only [he, sum_neg_distrib, ← mul_sum, ← Nat.cast_sum, counts_sum hL]
        exact neg_le_neg (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (mem_partitions.mp hL).2.2) ht.le)
      · exact fun _ _ _ => prod_nonneg fun _ _ => pow_nonneg (exp_pos _).le _
    _ = ∏ i, ∑ j ∈ range (d + 1), w i j := (prod_univ_sum _ _).symm
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => pow_nonneg (exp_pos _).le _)
      intro i _
      have h := hasSum_geometric_of_lt_one (show 0 ≤ ratio t i.val from (exp_pos _).le)
        (ratio_lt_one ht _)
      exact (h.summable.sum_le_tsum _ (fun _ _ => pow_nonneg (exp_pos _).le _)).trans_eq h.tsum_eq

theorem ratio_sum (ht : 0 < t) (d : ℕ) :
    ∑ i : Fin d, ratio t i.val ≤ 1 / t := by
  let r := exp (-t)
  have h : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hr : 0 < r := exp_pos _
  have H := (hasSum_geometric_of_lt_one hr.le h).mul_left r
  have he (i : ℕ) : ratio t i = r * r ^ i := by
    unfold r ratio
    rw [← Real.exp_nat_mul, ← exp_add]
    congr 1
    ring
  simp only [he, Fin.sum_univ_eq_sum_range (fun i => r * r ^ i)]
  refine (H.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans
    (H.tsum_eq.trans_le ?_)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) ht, one_mul]
  have hrt : r * exp t = 1 := by
    rw [show r = exp (-t) from rfl, ← exp_add, neg_add_cancel, exp_zero]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hr.le]

theorem log_prod_le (ht : 0 < t) (d : ℕ) :
    log (∏ i : Fin d, (1 - ratio t i.val)⁻¹) ≤ π ^ 2 / 6 / t := by
  rw [log_prod (fun i _ => inv_ne_zero (sub_ne_zero.mpr (ratio_lt_one ht i.val).ne'))]
  simp only [log_inv]
  let r (i : Fin d) (n : ℕ) := ratio t i.val ^ (n + 1) / ((n : ℝ) + 1)
  have hs (i : Fin d) (_ : i ∈ univ) :
      HasSum (r i) (-log (1 - ratio t i.val)) := by
    apply hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (show 0 < ratio t i.val from exp_pos _)]
    exact ratio_lt_one ht _
  have hz : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  apply hasSum_le _ (hasSum_sum hs) (hz.div_const t)
  intro n
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have he (i : Fin d) : r i n = ratio (t * (n + 1)) i.val / (n + 1) := by
    unfold r ratio
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  simp only [he, ← sum_div]
  refine (div_le_div_of_nonneg_right (ratio_sum (mul_pos ht hn) d) hn.le).trans_eq ?_
  field_simp

theorem count_bound (d : ℕ) (ht : 0 < t) :
    (#(partitions d) : ℝ) ≤ exp (t * d + π ^ 2 / 6 / t) := by
  have hp : 0 < ∏ i : Fin d, (1 - ratio t i.val)⁻¹ :=
    prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr (ratio_lt_one ht _))
  have hu := (log_le_iff_le_exp hp).mp (log_prod_le ht d)
  have h := (weighted_le d ht).trans hu
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h
  rwa [exp_add, mul_comm]

/-- Section 5 of arXiv:2212.01633. The number of partitions of all sizes through
`d`, including the empty partition, is bounded by `exp(π√(2d/3))`. -/
theorem partitions_le_exp (d : ℕ) : (#(partitions d) : ℝ) ≤ exp (π * √(2 * d / 3)) := by
  by_cases hd : d = 0
  · subst d
    have h : partitions 0 = {[]} := by
      ext L
      rw [mem_partitions, mem_singleton]
      constructor
      · rintro ⟨-, hp, hl⟩
        exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
          ((L.length_le_sum_of_one_le hp).trans hl))
      · rintro rfl
        simp
    simp [h]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  let u := √(2 * d / 3)
  have hu : 0 < u := by unfold u; positivity
  have he : u ^ 2 = 2 * (d : ℝ) / 3 := sq_sqrt (by positivity)
  have hp : 0 < π / (3 * u) := by positivity
  refine (count_bound d hp).trans_eq (congrArg exp ?_)
  change π / (3 * u) * d + π ^ 2 / 6 / (π / (3 * u)) = π * u
  have hπ := Real.pi_pos
  field_simp
  nlinarith

/-- Section 5.1 of arXiv:2212.01633. The charged reduction work for all
partition barcodes has a subexponential dependence on the dimension. -/
theorem Data.partition_cost {K ι τ : Type*} [Field K] [LinearOrder τ] [Finite ι]
    (X : Data K ι τ) (d : ℕ) :
    ((X.batch (partitions d)).2 : ℝ) ≤
      (exp (π * √(2 * d / 3)) + 1) * (9 * ((Nat.card ι : ℝ) + 1) ^ 4) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (X.all_partitions d).2
  push_cast at h
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_left (partitions_le_exp d) _)
    (by positivity))

end TopComb.CupAlgorithms
