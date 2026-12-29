module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Central

/-!
# Signed sums of centered binomial variables

The integers `z_U` in the proof of Proposition B.5 are independent with the distribution
`Bin(2b, 1/2) - b`. Here such a variable is `coinVal τ` for a uniformly random
`τ : Fin (2b) → Bool`, and probabilities are proportions of finite sets of functions
`I → Fin (2b) → Bool`.

* `card_forall_not_good_le`: independent trials with success probability at least `p` all fail with
  probability at most `(1 - p) ^ m`.
* `card_updateOn_sum_eq`: a signed sum of `n` variables equals `t` with probability
  `C(2bn, bn + t) / 4 ^ (bn)`.
* `card_lt_abs_sum_le`: Hoeffding's inequality for such a sum.
* `exp_le_choose`: the lower bound `exp (- a² / (m - |a| + 1)) / (2 √m)` for
  `C(2m, m + a) / 4 ^ m`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg.Dimension

/-! ### Independent trials -/

section Trials

variable {I T ι : Type*} [Fintype I] [Fintype T] [DecidableEq I]

/-- The function `z` with the values on `Y` replaced by those of `y`. -/
def updateOn (Y : Finset I) (z : I → T) (y : Y → T) : I → T :=
  fun i => if h : i ∈ Y then y ⟨i, h⟩ else z i

omit [Fintype I] [Fintype T] in
theorem updateOn_of_mem {Y : Finset I} {z : I → T} {y : Y → T} {i : I} (h : i ∈ Y) :
    updateOn Y z y i = y ⟨i, h⟩ := dite_eq_left h

omit [Fintype I] [Fintype T] in
theorem updateOn_of_notMem {Y : Finset I} {z : I → T} {y : Y → T} {i : I} (h : i ∉ Y) :
    updateOn Y z y i = z i := dite_eq_right h

/-- Trials `v ∈ M` with success `good v z`. If for every `z` a proportion of at least `p` of the
changes of `z` on `Y v` makes `good v` hold, and changes on `Y v` do not matter for the other
trials, then all trials fail for a proportion of at most `(1 - p) ^ #M` of the `z`. -/
theorem card_forall_not_good_le (good : ι → (I → T) → Prop)
    [∀ v z, Decidable (good v z)] (Y : ι → Finset I) (p : ℝ)
    (hp1 : p ≤ 1) (M : Finset ι)
    (hrep : ∀ v ∈ M, ∀ z : I → T,
      p * Fintype.card T ^ #(Y v) ≤ #{y : Y v → T | good v (updateOn (Y v) z y)})
    (hind : ∀ v ∈ M, ∀ v' ∈ M, v ≠ v' → ∀ z z' : I → T, (∀ i ∉ Y v, z' i = z i) →
      good v' z' → good v' z) :
    (#{z : I → T | ∀ v ∈ M, ¬ good v z} : ℝ) ≤ (1 - p) ^ #M * Fintype.card (I → T) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert v M hv ih =>
    have ih := ih (fun w hw => hrep w (mem_insert_of_mem hw))
      fun w hw w' hw' => hind w (mem_insert_of_mem hw) w' (mem_insert_of_mem hw')
    set B : Finset (I → T) := {z | ∀ w ∈ M, ¬ good w z} with hB
    rcases isEmpty_or_nonempty T with hT | hT
    · have h0 : (#{z : I → T | ∀ w ∈ insert v M, ¬ good w z} : ℝ) ≤ Fintype.card (I → T) := by
        exact_mod_cast card_le_univ _
      rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
      · have hY : Y v = ∅ := eq_empty_of_isEmpty _
        have h1 := hrep v (mem_insert_self _ _) isEmptyElim
        by_cases hg : good v isEmptyElim
        · have : ({z : I → T | ∀ w ∈ insert v M, ¬ good w z} : Finset (I → T)) = ∅ := by
            refine filter_eq_empty_iff.2 fun z _ h => ?_
            exact h v (mem_insert_self _ _) (by rwa [Subsingleton.elim z isEmptyElim])
          rw [this]
          have := sub_nonneg.2 hp1
          simp only [card_empty, Nat.cast_zero]
          positivity
        · have h2 : (#{y : Y v → T | good v (updateOn (Y v) isEmptyElim y)} : ℝ) = 0 := by
            rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
            intro y _ h
            exact hg (by rwa [Subsingleton.elim (updateOn _ _ y) isEmptyElim] at h)
          rw [h2, hY] at h1
          simp only [card_empty, pow_zero, mul_one] at h1
          have h3 : 1 ≤ (1 - p) ^ #(insert v M) := one_le_pow₀ (by linarith)
          exact h0.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h3)
      · have : IsEmpty (I → T) := ⟨fun z => hT.elim (z i)⟩
        simp
    have hc : (0 : ℝ) < Fintype.card T ^ #(Y v) := by
      have : 0 < Fintype.card T := Fintype.card_pos
      positivity
    have h1 : ∑ z ∈ B, #{y : Y v → T | good v (updateOn (Y v) z y)} ≤
        #{z ∈ B | good v z} * Fintype.card T ^ #(Y v) := by
      rw [← card_sigma]
      have h2 : #{z ∈ B | good v z} * Fintype.card T ^ #(Y v) =
          #({z ∈ B | good v z} ×ˢ (univ : Finset (Y v → T))) := by
        rw [card_product, card_univ, Fintype.card_fun, Fintype.card_coe]
      rw [h2]
      refine card_le_card_of_injOn (fun a => (updateOn (Y v) a.1 a.2, fun i => a.1 i))
        (fun a ha => ?_) fun a _ a' _ h => ?_
      · obtain ⟨z, y⟩ := a
        simp only [hB, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and] at ha
        simp only [hB, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true]
        refine ⟨fun w hw hg => ha.1 w hw ?_, ha.2⟩
        exact hind v (mem_insert_self _ _) w (mem_insert_of_mem hw) (fun h => hv (h ▸ hw)) z _
          (fun i hi => updateOn_of_notMem hi) hg
      · obtain ⟨z, y⟩ := a
        obtain ⟨z', y'⟩ := a'
        simp only [Prod.mk.injEq] at h
        obtain rfl : z = z' := by
          funext i
          by_cases hi : i ∈ Y v
          · exact congrFun h.2 ⟨i, hi⟩
          · simpa [updateOn_of_notMem hi] using congrFun h.1 i
        obtain rfl : y = y' := by
          funext i
          simpa [updateOn_of_mem i.2] using congrFun h.1 i
        rfl
    have h2 : (#B : ℝ) * p ≤ #{z ∈ B | good v z} := by
      refine le_of_mul_le_mul_right ?_ hc
      calc (#B : ℝ) * p * Fintype.card T ^ #(Y v)
          = ∑ z ∈ B, p * Fintype.card T ^ #(Y v) := by rw [sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ z ∈ B, (#{y : Y v → T | good v (updateOn (Y v) z y)} : ℝ) :=
            sum_le_sum fun z _ => hrep v (mem_insert_self _ _) z
        _ ≤ _ := by exact_mod_cast h1
    have h3 : (univ.filter fun z : I → T => ∀ w ∈ insert v M, ¬ good w z) =
        B.filter fun z => ¬ good v z := by
      ext z
      simp only [hB, mem_filter, mem_univ, true_and, forall_mem_insert]
      exact and_comm
    have h4 : (#{z ∈ B | good v z} : ℝ) + #{z ∈ B | ¬ good v z} = #B := by
      exact_mod_cast card_filter_add_card_filter_not (s := B) fun z => good v z
    rw [h3, card_insert_of_notMem hv, pow_succ']
    calc (#{z ∈ B | ¬ good v z} : ℝ) ≤ (1 - p) * #B := by linarith
      _ ≤ (1 - p) * ((1 - p) ^ #M * Fintype.card (I → T)) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hp1)
      _ = _ := by ring

end Trials

/-! ### Centered binomial variables -/

section Coins

variable {I : Type*} [DecidableEq I] {b : ℕ}

/-- The number of heads among `2 b` coins, minus `b`. -/
def coinVal (τ : Fin (2 * b) → Bool) : ℤ := (#{j | τ j = true} : ℤ) - b

theorem abs_coinVal_le (τ : Fin (2 * b) → Bool) : |coinVal τ| ≤ b := by
  have h : #{j | τ j = true} ≤ 2 * b := (card_le_univ _).trans (by simp)
  rw [coinVal, abs_le]
  constructor <;> omega

/-- `coinVal` as a sum. -/
theorem two_mul_coinVal (τ : Fin (2 * b) → Bool) :
    2 * coinVal τ = ∑ j, if τ j = true then (1 : ℤ) else -1 := by
  have h1 := card_filter_add_card_filter_not (s := univ) fun j => τ j = true
  rw [card_univ, Fintype.card_fin] at h1
  rw [sum_ite, sum_const, sum_const, coinVal]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  have h2 : (#{j | τ j = true} : ℤ) + #{j | ¬ τ j = true} = 2 * b := by exact_mod_cast h1
  linarith

/-- The number of choices of the variables `z_i`, `i ∈ Y`, for which the signed sum
`∑ σ_i z_i` equals `t`. -/
theorem card_updateOn_sum_eq (Y : Finset I) (σ : I → ℤ) (hσ : ∀ i ∈ Y, σ i = 1 ∨ σ i = -1)
    (z : I → Fin (2 * b) → Bool) (t : ℤ) (ht : 0 ≤ (b * #Y : ℕ) + t) :
    #{y : Y → Fin (2 * b) → Bool | ∑ i ∈ Y, σ i * coinVal (updateOn Y z y i) = t} =
      (2 * (b * #Y)).choose ((b * #Y : ℕ) + t).toNat := by
  classical
  have h0 : 2 * (b * #Y) = #(univ : Finset (Y × Fin (2 * b))) := by
    simp only [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    ring
  rw [h0, ← card_powersetCard]
  -- the coins with a contribution `+ 1/2`
  let e : (Y → Fin (2 * b) → Bool) → Finset (Y × Fin (2 * b)) :=
    fun y => {a | y a.1 a.2 = decide (σ a.1 = 1)}
  have he : ∀ y, (#(e y) : ℤ) = (b * #Y : ℕ) + ∑ i ∈ Y, σ i * coinVal (updateOn Y z y i) := by
    intro y
    have h1 : #(e y) = ∑ i : Y, #{j | y i j = decide (σ i = 1)} := by
      simp only [e, card_filter]
      rw [Fintype.sum_prod_type]
    rw [h1, ← sum_coe_sort Y, Nat.cast_sum]
    have h2 : ∀ i : Y, ((#{j | y i j = decide (σ i = 1)} : ℕ) : ℤ) =
        b + σ i * coinVal (updateOn Y z y i) := by
      intro i
      rw [updateOn_of_mem i.2, Subtype.coe_eta, coinVal]
      rcases hσ i i.2 with h | h
      · simp [h]
      · have h3 := card_filter_add_card_filter_not (s := univ) fun j => y i j = true
        rw [card_univ, Fintype.card_fin] at h3
        have h4 : (#{j | y i j = true} : ℤ) + #{j | ¬ y i j = true} = 2 * b := by
          exact_mod_cast h3
        have h5 : #{j | y i j = decide (σ i = 1)} = #{j | ¬ y i j = true} := by
          congr 1
          exact filter_congr fun j _ => by rw [h]; simp
        rw [h5, h]
        linarith
    rw [sum_congr rfl fun i _ => h2 i, sum_add_distrib]
    simp [mul_comm]
  refine card_bij (fun y _ => e y) (fun y hy => ?_) (fun y _ y' _ h => ?_) fun S hS => ?_
  · rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    have := he y
    rw [(mem_filter.1 hy).2] at this
    omega
  · funext i j
    have h1 : (i, j) ∈ e y ↔ (i, j) ∈ e y' := by rw [h]
    simp only [e, mem_filter, mem_univ, true_and] at h1
    revert h1
    cases y i j <;> cases y' i j <;> cases decide (σ i = 1) <;> simp
  · have hS2 := (mem_powersetCard.1 hS).2
    let y : Y → Fin (2 * b) → Bool := fun i j => decide ((i, j) ∈ S ↔ σ i = 1)
    have hy : e y = S := by
      ext ⟨i, j⟩
      simp only [e, y, mem_filter, mem_univ, true_and]
      by_cases h1 : (i, j) ∈ S <;> by_cases h2 : σ i = 1 <;> simp [h1, h2]
    refine ⟨y, ?_, hy⟩
    have := he y
    rw [hy, hS2] at this
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    omega

/-- The exponential moment of a centered binomial variable. -/
theorem sum_exp_coinVal_le (x : ℝ) :
    ∑ τ : Fin (2 * b) → Bool, Real.exp (x * coinVal τ) ≤
      Fintype.card (Fin (2 * b) → Bool) * Real.exp (b * x ^ 2 / 4) := by
  have h1 : ∀ τ : Fin (2 * b) → Bool, Real.exp (x * coinVal τ) =
      ∏ j, Real.exp (if τ j = true then x / 2 else -(x / 2)) := by
    intro τ
    rw [← Real.exp_sum]
    congr 1
    have h2 : (2 : ℝ) * coinVal τ = ∑ j, if τ j = true then (1 : ℝ) else -1 := by
      exact_mod_cast two_mul_coinVal τ
    calc x * (coinVal τ : ℝ) = x / 2 * (2 * coinVal τ) := by ring
      _ = _ := by
        rw [h2, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
  have h3 : ∑ τ : Fin (2 * b) → Bool, Real.exp (x * coinVal τ) =
      ∏ _j : Fin (2 * b), ∑ a : Bool, Real.exp (if a = true then x / 2 else -(x / 2)) := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun τ _ => h1 τ
  rw [h3]
  have h4 : ∑ a : Bool, Real.exp (if a = true then x / 2 else -(x / 2)) =
      2 * Real.cosh (x / 2) := by
    simp [Real.cosh_eq]
    ring
  rw [h4, prod_const, card_univ, Fintype.card_fin, mul_pow, Fintype.card_fun]
  simp only [Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc Real.cosh (x / 2) ^ (2 * b) ≤ Real.exp ((x / 2) ^ 2 / 2) ^ (2 * b) :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _
    _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

variable [Fintype I]

/-- The exponential moment of a signed sum. -/
theorem sum_exp_sum_le (Y : Finset I) (σ : I → ℤ) (hσ : ∀ i ∈ Y, σ i = 1 ∨ σ i = -1) (x : ℝ) :
    ∑ z : I → Fin (2 * b) → Bool, Real.exp (x * ∑ i ∈ Y, (σ i * coinVal (z i) : ℝ)) ≤
      Fintype.card (I → Fin (2 * b) → Bool) * Real.exp (b * #Y * x ^ 2 / 4) := by
  classical
  have h1 : ∀ z : I → Fin (2 * b) → Bool, Real.exp (x * ∑ i ∈ Y, (σ i * coinVal (z i) : ℝ)) =
      ∏ i, if i ∈ Y then Real.exp (x * σ i * coinVal (z i)) else 1 := by
    intro z
    rw [prod_ite_mem, univ_inter, ← Real.exp_sum, mul_sum]
    simp only [mul_assoc]
  rw [sum_congr rfl fun z _ => h1 z, ← Fintype.prod_sum fun i (τ : Fin (2 * b) → Bool) =>
    if i ∈ Y then Real.exp (x * σ i * coinVal τ) else 1]
  calc ∏ i, ∑ τ : Fin (2 * b) → Bool, (if i ∈ Y then Real.exp (x * σ i * coinVal τ) else 1)
      ≤ ∏ i, (Fintype.card (Fin (2 * b) → Bool) : ℝ) *
          (if i ∈ Y then Real.exp (b * x ^ 2 / 4) else 1) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun τ _ => ?_) fun i _ => ?_
        · split_ifs <;> positivity
        · split_ifs with hi
          · refine (sum_exp_coinVal_le (x * σ i)).trans_eq ?_
            rcases hσ i hi with h | h <;> simp [h]
          · simp
    _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const,
          ← Real.exp_nat_mul, Fintype.card_fun (α := I), Nat.cast_pow]
        congr 2
        ring

/-- **Hoeffding's inequality** for a signed sum of centered binomial variables: the proportion of
the choices with `|∑ σ_i z_i| > t` is at most `2 exp (- t² / (b #Y))`. -/
theorem card_lt_abs_sum_le (Y : Finset I) (σ : I → ℤ) (hσ : ∀ i ∈ Y, σ i = 1 ∨ σ i = -1)
    (t : ℝ) (ht : 0 ≤ t) (hb : 0 < b * #Y) :
    (#{z : I → Fin (2 * b) → Bool | t < |((∑ i ∈ Y, σ i * coinVal (z i) : ℤ) : ℝ)|} : ℝ) ≤
      2 * Real.exp (-(t ^ 2 / (b * #Y))) * Fintype.card (I → Fin (2 * b) → Bool) := by
  classical
  have hN : (0 : ℝ) < b * #Y := by exact_mod_cast hb
  set x : ℝ := 2 * t / (b * #Y) with hx
  have hx0 : 0 ≤ x := by positivity
  set S : (I → Fin (2 * b) → Bool) → ℝ := fun z => ∑ i ∈ Y, σ i * coinVal (z i) with hS
  have hSc : ∀ z, ((∑ i ∈ Y, σ i * coinVal (z i) : ℤ) : ℝ) = S z := fun z => by simp [hS]
  have h1 := sum_exp_sum_le (b := b) Y σ hσ x
  have h2 := sum_exp_sum_le (b := b) Y σ hσ (-x)
  have h3 : Real.exp (x * t) *
      #{z : I → Fin (2 * b) → Bool | t < |((∑ i ∈ Y, σ i * coinVal (z i) : ℤ) : ℝ)|} ≤
      2 * (Fintype.card (I → Fin (2 * b) → Bool) * Real.exp (b * #Y * x ^ 2 / 4)) := by
    calc _ = ∑ z : I → Fin (2 * b) → Bool with
          t < |((∑ i ∈ Y, σ i * coinVal (z i) : ℤ) : ℝ)|, Real.exp (x * t) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z : I → Fin (2 * b) → Bool with
          t < |((∑ i ∈ Y, σ i * coinVal (z i) : ℤ) : ℝ)|,
            (Real.exp (x * S z) + Real.exp (-x * S z)) := by
          refine sum_le_sum fun z hz => ?_
          have hz := (mem_filter.1 hz).2
          rw [hSc] at hz
          have h4 : Real.exp (x * t) ≤ Real.exp (x * |S z|) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz.le hx0)
          refine h4.trans ?_
          rcases abs_cases (S z) with h | h
          · rw [h.1]
            linarith [Real.exp_pos (-x * S z)]
          · rw [h.1, mul_neg, ← neg_mul]
            linarith [Real.exp_pos (x * S z)]
      _ ≤ ∑ z : I → Fin (2 * b) → Bool, (Real.exp (x * S z) + Real.exp (-x * S z)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ _ := by
          rw [sum_add_distrib, two_mul (_ * _ : ℝ)]
          rw [neg_sq] at h2
          exact add_le_add h1 h2
  have h4 : Real.exp (b * #Y * x ^ 2 / 4) =
      Real.exp (x * t) * Real.exp (-(t ^ 2 / (b * #Y))) := by
    rw [← Real.exp_add]
    congr 1
    rw [hx]
    field_simp
    ring
  rw [h4] at h3
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (x * t))
  linarith

end Coins

/-! ### Lower bounds for binomial coefficients -/

/-- `C(2m, m) ≥ 4 ^ m / (2 √m)`, without roots. -/
theorem sixteen_pow_le (m : ℕ) (hm : 1 ≤ m) : 16 ^ m ≤ 4 * m * m.centralBinom ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp [Nat.centralBinom]
  | succ m hm ih =>
    have h1 := Nat.succ_mul_centralBinom_succ m
    have h2 : (m + 1) * 16 ^ (m + 1) ≤ (m + 1) * (4 * (m + 1) * (m + 1).centralBinom ^ 2) := by
      calc (m + 1) * 16 ^ (m + 1) ≤ (m + 1) * (4 * m * m.centralBinom ^ 2 * 16) := by
            rw [pow_succ]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
        _ ≤ 4 * (2 * (2 * m + 1) * m.centralBinom) ^ 2 := by
            have : (m + 1) * m * 16 ≤ (2 * (2 * m + 1)) ^ 2 := by nlinarith
            calc _ = 4 * ((m + 1) * m * 16 * m.centralBinom ^ 2) := by ring
              _ ≤ 4 * ((2 * (2 * m + 1)) ^ 2 * m.centralBinom ^ 2) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
              _ = _ := by ring
        _ = 4 * ((m + 1) * (m + 1).centralBinom) ^ 2 := by rw [← h1]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos m)

/-- The quotient of `C(2m, m + a)` and `C(2m, m)`. -/
theorem centralBinom_mul_exp_le (m A : ℕ) (hA : A ≤ m) :
    ∀ a ≤ A, (m.centralBinom : ℝ) * Real.exp (-((a : ℝ) ^ 2 / (m - A + 1))) ≤
      (2 * m).choose (m + a) := by
  have hM : (0 : ℝ) < m - A + 1 := by
    have : (A : ℝ) ≤ m := by exact_mod_cast hA
    linarith
  intro a
  induction a with
  | zero => simp [Nat.centralBinom]
  | succ a ih =>
    intro ha
    have ih := ih (by omega)
    have h1 : (2 * m).choose (m + a + 1) * (m + a + 1) = (2 * m).choose (m + a) * (m - a) := by
      rw [Nat.choose_succ_right_eq]
      congr 1
      omega
    have ham : (a : ℝ) + 1 ≤ A := by exact_mod_cast ha
    have hAm : (A : ℝ) ≤ m := by exact_mod_cast hA
    have h2 : ((2 * m).choose (m + a + 1) : ℝ) * (m + a + 1) =
        (2 * m).choose (m + a) * (m - a) := by
      have h3 : ((m - a : ℕ) : ℝ) = m - a := Nat.cast_sub (by omega)
      rw [← h3]
      exact_mod_cast h1
    have hma : (0 : ℝ) < m - a := by linarith
    have h3 : (m + a + 1 : ℝ) ≤ (m - a) * Real.exp ((2 * a + 1) / (m - A + 1)) := by
      have h4 := Real.add_one_le_exp ((2 * a + 1 : ℝ) / (m - A + 1))
      have h5 : (2 * a + 1 : ℝ) / (m - a) ≤ (2 * a + 1) / (m - A + 1) :=
        div_le_div_of_nonneg_left (by positivity) hM (by linarith)
      calc (m + a + 1 : ℝ) = (m - a) * ((2 * a + 1) / (m - a) + 1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hma.le
    have h6 : Real.exp (-(((a + 1 : ℕ) : ℝ) ^ 2 / (m - A + 1))) =
        Real.exp (-((a : ℝ) ^ 2 / (m - A + 1))) * Real.exp (-((2 * a + 1) / (m - A + 1))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hpos : (0 : ℝ) < m + a + 1 := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← add_assoc, h2, h6]
    calc (m.centralBinom : ℝ) * (Real.exp (-((a : ℝ) ^ 2 / (m - A + 1))) *
          Real.exp (-((2 * a + 1) / (m - A + 1)))) * (m + a + 1)
        ≤ (m.centralBinom : ℝ) * (Real.exp (-((a : ℝ) ^ 2 / (m - A + 1))) *
          Real.exp (-((2 * a + 1) / (m - A + 1)))) *
            ((m - a) * Real.exp ((2 * a + 1) / (m - A + 1))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (m.centralBinom : ℝ) * Real.exp (-((a : ℝ) ^ 2 / (m - A + 1))) * (m - a) *
            (Real.exp (-((2 * a + 1) / (m - A + 1))) *
              Real.exp ((2 * a + 1) / (m - A + 1))) := by ring
      _ = (m.centralBinom : ℝ) * Real.exp (-((a : ℝ) ^ 2 / (m - A + 1))) * (m - a) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hma.le

/-- `C(2m, m + a) = C(2m, m + |a|)` for integers `|a| ≤ m`. -/
theorem choose_toNat_eq (m : ℕ) (a : ℤ) (ha : |a| ≤ m) :
    (2 * m).choose ((m : ℤ) + a).toNat = (2 * m).choose (m + a.natAbs) := by
  rcases abs_cases a with h | h
  · congr 1; omega
  · rw [← Nat.choose_symm (by omega)]
    congr 1
    omega

/-- The lower bound `C(2m, m + a) ≥ 4 ^ m exp (- x) / (2 √m)`, where `|a| ≤ A ≤ m` and
`A² ≤ x (m - A + 1)`. -/
theorem exp_le_choose (m A : ℕ) (hm : 1 ≤ m) (hA : A ≤ m) (x : ℝ)
    (hx : (A : ℝ) ^ 2 ≤ x * (m - A + 1)) (a : ℤ) (ha : |a| ≤ A) :
    Real.exp (-x) / (2 * √m) * 4 ^ m ≤ (2 * m).choose ((m : ℤ) + a).toNat := by
  have hAm : (A : ℝ) ≤ m := by exact_mod_cast hA
  have hM : (0 : ℝ) < m - A + 1 := by linarith
  have haA : a.natAbs ≤ A := by
    rw [Int.abs_eq_natAbs] at ha
    exact_mod_cast ha
  rw [choose_toNat_eq m a (ha.trans (by exact_mod_cast hA))]
  have h1 := centralBinom_mul_exp_le m A hA a.natAbs haA
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (4 : ℝ) ^ m ≤ 2 * √m * m.centralBinom := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h3 : (16 : ℝ) ^ m ≤ 4 * m * (m.centralBinom : ℝ) ^ 2 := by
      exact_mod_cast sixteen_pow_le m hm
    calc ((4 : ℝ) ^ m) ^ 2 = 16 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ _ := h3
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hm0.le]; ring
  have h4 : Real.exp (-x) ≤ Real.exp (-((a.natAbs : ℝ) ^ 2 / (m - A + 1))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ hM]
    refine le_trans ?_ hx
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast haA) 2
  calc Real.exp (-x) / (2 * √m) * 4 ^ m
      ≤ Real.exp (-x) / (2 * √m) * (2 * √m * m.centralBinom) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = m.centralBinom * Real.exp (-x) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans h1

end TopComb.TolerantTverberg.Dimension
