module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import TopComb.MergeTrees.LeftInversion

/-!
# The law of the tree realization number on the symmetric group

Let `μ_n` be the uniform distribution on `S_n` and `R(σ) = ∏ l_i(σ)` the tree realization number
of a permutation (`permRealization`). The results are from J. Curry, J. DeSha, A. Garin, K. Hess,
L. Kanari, B. Mallery, *From trees to barcodes and back again II*, arXiv:2107.11212 ([CDGHKM]),
Section 4.2 and 4.3, and Theorem 3.19. All of them come from the bijection
`Fin (n + 1) × S_n ≃ S_{n+1}`, `(j, τ) ↦ κ^j(τ)`, with `R(κ^j(τ)) = (n + 1 - j) R(τ)`.

* `realizationLaw n`: the law `π_n = R_*(μ_n)`, `π_n(c) = #{σ | R(σ) = c} / n!`, as an arithmetic
  function. `uniformLaw k`: the uniform distribution `U_k` on `{1, …, k}`.
* `realizationLaw_one`, `realizationLaw_eq_mul`: Theorem 4.1, `π_1 = U_1` and
  `π_k = U_k * π_{k-1}` (Dirichlet convolution) for `k > 1`; `realizationLaw_eq_prod`:
  `π_n = U_n * ⋯ * U_1`.
* `count_realizationMultiset_succ`: Corollary 4.2, the recursion for the multiset
  `Π_n = {R(σ) | σ ∈ S_n}`; `realizationMultiset_four`: Example 4.3 for `Π_4`.
* `sum_permRealization`: Theorem 3.19, `∑_σ R(σ) = (n + 1)! n! / 2^n`.
* `uniformMean_permRealization`: Proposition 4.4 and Remark 3.21, `E(π_n) = (n + 1)!/2^n`.
* `uniformMean_permRealization_sq`: Proposition 4.5, `E(π_n²) = (n + 1)(2n + 1)!/12^n`.
* `uniformVariance_permRealization`: Corollary 4.6, the variance.
* `uniformMean_log_permRealization`: Proposition 4.8, `E(log R) = ∑_{i=1}^n log(i!)/i`.
* `sum_permRealization_pow_succ`: the recursion `∑_{S_{n+1}} R^p = (∑_{a=1}^{n+1} a^p) ∑_{S_n} R^p`
  of Remark 4.7 on higher moments.

The expectations are finite averages over `S_n` (`uniformMean`); `sum_mul_realizationLaw` shows
that they are the expectations with respect to `π_n`.
-/

@[expose] public section

open Finset Equiv
open scoped Nat

namespace TopComb.MergeTrees

/-! ### Counting functions and Dirichlet convolution -/

section CountFn

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The arithmetic function `c ↦ #{x | w x = c}` (and `0 ↦ 0`). -/
def countFn (w : X → ℕ) : ArithmeticFunction ℕ :=
  ⟨fun c => if c = 0 then 0 else #{x | w x = c}, by simp⟩

lemma countFn_apply (w : X → ℕ) {c : ℕ} (hc : c ≠ 0) : countFn w c = #{x | w x = c} := by
  simp [countFn, hc]

lemma countFn_apply_of_ne_zero (w : X → ℕ) (hw : ∀ x, w x ≠ 0) (c : ℕ) :
    countFn w c = #{x | w x = c} := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [ArithmeticFunction.map_zero]
    exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ => hw x)).symm
  · exact countFn_apply w hc

lemma countFn_comp_equiv (w : X → ℕ) (e : Y ≃ X) : countFn (w ∘ e) = countFn w := by
  ext c
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [countFn_apply _ hc, countFn_apply _ hc, card_filter, card_filter]
    exact e.sum_comp fun x => if w x = c then 1 else 0

/-- The counting function of a product weight is the Dirichlet convolution of the counting
functions. -/
lemma countFn_mul (w : X → ℕ) (v : Y → ℕ) :
    countFn (fun p : X × Y => w p.1 * v p.2) = countFn w * countFn v := by
  classical
  ext c
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [countFn_apply _ hc, ArithmeticFunction.mul_apply,
    card_eq_sum_card_fiberwise (f := fun p : X × Y => (w p.1, v p.2))
      (t := Nat.divisorsAntidiagonal c)
      (fun p hp => by simp at hp; simp [hp, hc])]
  refine sum_congr rfl fun ab hab => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hab
  have ha : ab.1 ≠ 0 := left_ne_zero_of_mul (hab.1.trans_ne hc).symm.symm
  have hb : ab.2 ≠ 0 := right_ne_zero_of_mul (hab.1.trans_ne hc).symm.symm
  rw [countFn_apply _ ha, countFn_apply _ hb, ← card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, h2, hab.1], h1, h2⟩

end CountFn

/-! ### The law of the realization number -/

variable {n : ℕ}

/-- The multiplicity function `m_n(c) = #{σ ∈ S_n | R(σ) = c}` as an arithmetic function. -/
def realizationCount (n : ℕ) : ArithmeticFunction ℕ := countFn (permRealization (n := n))

lemma realizationCount_apply (n c : ℕ) :
    realizationCount n c = #{σ : Perm (Fin n) | permRealization σ = c} :=
  countFn_apply_of_ne_zero _ (fun σ => (permRealization_pos σ).ne') c

/-- The indicator function of `{1, …, k}`. -/
def uniformCount (k : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun a => if a ∈ Icc 1 k then 1 else 0, by simp⟩

lemma countFn_fin_sub (k : ℕ) :
    countFn (fun j : Fin (k + 1) => k + 1 - (j : ℕ)) = uniformCount (k + 1) := by
  ext c
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [countFn_apply _ hc]
  simp only [uniformCount, ArithmeticFunction.coe_mk, mem_Icc]
  split_ifs with h
  · refine card_eq_one.2 ⟨⟨k + 1 - c, by omega⟩, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
    omega
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => ?_)
    have := j.isLt
    omega

/-- The recursion `m_{k+1} = 1_{[k+1]} * m_k` (Dirichlet convolution). -/
theorem realizationCount_succ (k : ℕ) :
    realizationCount (k + 1) = uniformCount (k + 1) * realizationCount k := by
  rw [realizationCount, ← countFn_comp_equiv _ insertLastEquiv, ← countFn_fin_sub, realizationCount,
    ← countFn_mul]
  congr 1
  funext p
  simp [permRealization_insertLast]

/-- The uniform distribution `U_k` on `{1, …, k}`. -/
noncomputable def uniformLaw (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun a => if a ∈ Icc 1 k then (k : ℝ)⁻¹ else 0, by simp⟩

/-- The law `π_n = R_*(μ_n)` of the realization number under the uniform distribution `μ_n` on
`S_n`: `π_n(c) = #{σ | R(σ) = c} / n!`. -/
noncomputable def realizationLaw (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun c => (realizationCount n c : ℝ) / n !, by simp⟩

lemma realizationLaw_apply (n c : ℕ) :
    realizationLaw n c = (#{σ : Perm (Fin n) | permRealization σ = c} : ℝ) / n ! := by
  simp [realizationLaw, realizationCount_apply]

lemma realizationLaw_zero : realizationLaw 0 = 1 := by
  ext c
  rw [realizationLaw_apply, ArithmeticFunction.one_apply]
  have : ∀ σ : Perm (Fin 0), permRealization σ = 1 := fun σ => by simp [permRealization]
  simp only [this, Nat.factorial_zero, Nat.cast_one, div_one]
  split_ifs with h
  · subst h
    simp
  · simp [Ne.symm h]

/-- `π_{k+1} = U_{k+1} * π_k` for all `k`, with `π_0 = 1`. -/
theorem realizationLaw_succ (k : ℕ) :
    realizationLaw (k + 1) = uniformLaw (k + 1) * realizationLaw k := by
  ext c
  have h := congrArg (fun f : ArithmeticFunction ℕ => ((f c : ℕ) : ℝ)) (realizationCount_succ k)
  simp only [ArithmeticFunction.mul_apply, Nat.cast_sum, Nat.cast_mul] at h
  rw [ArithmeticFunction.mul_apply]
  change (realizationCount (k + 1) c : ℝ) / (k + 1)! = _
  rw [h, sum_div]
  refine sum_congr rfl fun ab _ => ?_
  change _ = uniformLaw (k + 1) ab.1 * ((realizationCount k ab.2 : ℝ) / k !)
  simp only [uniformLaw, uniformCount, ArithmeticFunction.coe_mk]
  rw [Nat.factorial_succ]
  split_ifs <;> push_cast <;> field_simp
  simp

/-- [CDGHKM] Theorem 4.1 (arXiv:2107.11212), first part: `π_1 = U_1`. -/
theorem realizationLaw_one : realizationLaw 1 = uniformLaw 1 := by
  rw [realizationLaw_succ, realizationLaw_zero, mul_one]

/-- [CDGHKM] Theorem 4.1 (arXiv:2107.11212): for `k > 1`, `π_k = U_k * π_{k-1}`, where `*` is the
Dirichlet convolution. -/
theorem realizationLaw_eq_mul {k : ℕ} (hk : 1 < k) :
    realizationLaw k = uniformLaw k * realizationLaw (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact realizationLaw_succ k

/-- [CDGHKM], after Theorem 4.1 (arXiv:2107.11212): `π_n = U_n * U_{n-1} * ⋯ * U_1`. -/
theorem realizationLaw_eq_prod (n : ℕ) :
    realizationLaw n = ∏ i ∈ range n, uniformLaw (i + 1) := by
  induction n with
  | zero => simp [realizationLaw_zero]
  | succ k ih => rw [realizationLaw_succ, ih, prod_range_succ, mul_comm]

/-! ### The multiset of realization numbers -/

/-- The multiset `Π_n` of the values `R(σ)`, `σ ∈ S_n`, with multiplicities. -/
def realizationMultiset (n : ℕ) : Multiset ℕ :=
  (univ : Finset (Perm (Fin n))).val.map permRealization

lemma count_realizationMultiset (n c : ℕ) :
    (realizationMultiset n).count c = realizationCount n c := by
  classical
  rw [realizationCount_apply, realizationMultiset, Multiset.count_map, card_def, filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

lemma realizationMultiset_one : realizationMultiset 1 = {1} := by
  decide

/-- [CDGHKM] Corollary 4.2 (arXiv:2107.11212): `Π_1 = {1}` (`realizationMultiset_one`) and the
multiplicity function of `Π_{k+1}` is `m_{k+1}(x) = ∑_{ab = x} 1_{[k+1]}(a) m_k(b)`. -/
theorem count_realizationMultiset_succ (k x : ℕ) :
    (realizationMultiset (k + 1)).count x =
      ∑ ab ∈ Nat.divisorsAntidiagonal x,
        (if ab.1 ∈ Icc 1 (k + 1) then 1 else 0) * (realizationMultiset k).count ab.2 := by
  simp only [count_realizationMultiset, realizationCount_succ, ArithmeticFunction.mul_apply]
  rfl

lemma map_product_map {α β γ δ : Type*} (s : Multiset α) (t : Multiset β) (g : α → γ)
    (h : β → δ) : (s.map g ×ˢ t.map h) = (s ×ˢ t).map (Prod.map g h) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, Multiset.map_map]

/-- `Π_{k+1}` is the multiset of the products `a b` with `a ∈ {1, …, k + 1}` and `b ∈ Π_k`. -/
theorem realizationMultiset_succ (k : ℕ) :
    realizationMultiset (k + 1) =
      ((Icc 1 (k + 1)).val ×ˢ realizationMultiset k).map fun p => p.1 * p.2 := by
  have h1 : realizationMultiset (k + 1) =
      ((univ : Finset (Fin (k + 1) × Perm (Fin k))).val.map
        fun p => (k + 1 - (p.1 : ℕ)) * permRealization p.2) := by
    rw [realizationMultiset, ← Multiset.map_univ_val_equiv insertLastEquiv, Multiset.map_map]
    congr 1
    funext p
    simp [permRealization_insertLast]
  have hinj : Function.Injective fun j : Fin (k + 1) => k + 1 - (j : ℕ) := fun i j h => by
    have := i.isLt
    have := j.isLt
    simp only at h
    exact Fin.ext (by omega)
  have h2 : (univ : Finset (Fin (k + 1))).val.map (fun j : Fin (k + 1) => k + 1 - (j : ℕ)) =
      (Icc 1 (k + 1)).val := by
    change (Finset.map ⟨fun j : Fin (k + 1) => k + 1 - (j : ℕ), hinj⟩ univ).val = _
    congr 1
    ext a
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_Icc]
    constructor
    · rintro ⟨j, rfl⟩
      have := j.isLt
      omega
    · intro ha
      exact ⟨⟨k + 1 - a, by omega⟩, by simp only; omega⟩
  rw [h1, ← univ_product_univ, product_val, ← h2, realizationMultiset, map_product_map,
    Multiset.map_map]
  rfl

/-- [CDGHKM] Example 4.3 (arXiv:2107.11212): the multiset `Π_4`. -/
theorem realizationMultiset_four : realizationMultiset 4 =
    {1, 2, 2, 2, 3, 3, 4, 4, 4, 4, 6, 6, 6, 6, 8, 8, 8, 9, 12, 12, 12, 16, 18, 24} := by
  rw [show 4 = 3 + 1 from rfl, realizationMultiset_succ, realizationMultiset_succ,
    realizationMultiset_succ, realizationMultiset_one]
  decide

/-! ### Sums of powers of the realization number -/

/-- The recursion of [CDGHKM] Remark 4.7 (arXiv:2107.11212):
`∑_{σ ∈ S_{k+1}} R(σ)^p = (∑_{a=1}^{k+1} a^p) ∑_{τ ∈ S_k} R(τ)^p`. -/
theorem sum_permRealization_pow_succ (p k : ℕ) :
    ∑ σ : Perm (Fin (k + 1)), permRealization σ ^ p =
      (∑ a ∈ range (k + 1), (a + 1) ^ p) * ∑ τ : Perm (Fin k), permRealization τ ^ p := by
  rw [sum_perm_succ, ← sum_fin_sub (fun a => a ^ p), sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [permRealization_insertLast, mul_pow]

lemma two_mul_sum_range_add_one (m : ℕ) : 2 * ∑ a ∈ range m, (a + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

lemma six_mul_sum_range_add_one_sq (m : ℕ) :
    6 * ∑ a ∈ range m, (a + 1) ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

lemma sum_perm_fin_zero {M : Type*} [AddCommMonoid M] (f : Perm (Fin 0) → M) :
    ∑ σ, f σ = f 1 := by
  rw [Fintype.sum_eq_single 1 fun σ h => (h (Subsingleton.elim σ 1)).elim]

lemma permRealization_fin_zero (σ : Perm (Fin 0)) : permRealization σ = 1 := by
  simp [permRealization]

theorem two_pow_mul_sum_permRealization (n : ℕ) :
    2 ^ n * ∑ σ : Perm (Fin n), permRealization σ = (n + 1)! * n ! := by
  induction n with
  | zero => simp [permRealization_fin_zero]
  | succ k ih =>
    have h := sum_permRealization_pow_succ 1 k
    simp only [pow_one] at h
    rw [h, pow_succ]
    calc 2 ^ k * 2 * ((∑ a ∈ range (k + 1), (a + 1)) * ∑ τ, permRealization τ)
        = (2 * ∑ a ∈ range (k + 1), (a + 1)) * (2 ^ k * ∑ τ, permRealization τ) := by ring
      _ = _ := by
        rw [two_mul_sum_range_add_one, ih, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
        ring

/-- [CDGHKM] Theorem 3.19 (arXiv:2107.11212), the sum formula:
`∑_{σ ∈ S_n} R(σ) = ∑_{σ ∈ S_n} ∏_i l_i(σ) = (n + 1)! n! / 2^n`. -/
theorem sum_permRealization (n : ℕ) :
    ∑ σ : Perm (Fin n), permRealization σ = (n + 1)! * n ! / 2 ^ n := by
  rw [← two_pow_mul_sum_permRealization, Nat.mul_div_cancel_left _ (by positivity)]

theorem twelve_pow_mul_sum_permRealization_sq (n : ℕ) :
    12 ^ n * ∑ σ : Perm (Fin n), permRealization σ ^ 2 = (n + 1)! * (2 * n + 1)! := by
  induction n with
  | zero => simp [permRealization_fin_zero]
  | succ k ih =>
    rw [sum_permRealization_pow_succ, pow_succ]
    calc 12 ^ k * 12 * ((∑ a ∈ range (k + 1), (a + 1) ^ 2) * ∑ τ, permRealization τ ^ 2)
        = 2 * (6 * ∑ a ∈ range (k + 1), (a + 1) ^ 2) * (12 ^ k * ∑ τ, permRealization τ ^ 2) := by
          ring
      _ = _ := by
        rw [six_mul_sum_range_add_one_sq, ih,
          show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1 + 1),
          Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (k + 1)]
        ring

/-! ### Moments under the uniform distribution -/

/-- The expectation `E_{μ_n}(f) = (1/n!) ∑_σ f(σ)` under the uniform distribution on `S_n`. -/
noncomputable def uniformMean (f : Perm (Fin n) → ℝ) : ℝ := (∑ σ, f σ) / n !

/-- The variance under the uniform distribution on `S_n`. -/
noncomputable def uniformVariance (f : Perm (Fin n) → ℝ) : ℝ :=
  uniformMean fun σ => (f σ - uniformMean f) ^ 2

/-- Expectations of functions of `R` under `μ_n` are expectations under `π_n`. -/
theorem sum_mul_realizationLaw (n : ℕ) (g : ℕ → ℝ) :
    ∑ c ∈ (univ : Finset (Perm (Fin n))).image permRealization, g c * realizationLaw n c =
      uniformMean fun σ : Perm (Fin n) => g (permRealization σ) := by
  rw [uniformMean, Finset.sum_comp, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [realizationLaw_apply, nsmul_eq_mul]
  ring

lemma uniformVariance_eq (f : Perm (Fin n) → ℝ) :
    uniformVariance f = uniformMean (fun σ => f σ ^ 2) - uniformMean f ^ 2 := by
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  simp only [uniformVariance, uniformMean, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rw [← mul_sum]
  ring

/-- [CDGHKM] Proposition 4.4 (arXiv:2107.11212) and Remark 3.21: `E(π_n) = (n + 1)!/2^n`. -/
theorem uniformMean_permRealization (n : ℕ) :
    uniformMean (fun σ : Perm (Fin n) => (permRealization σ : ℝ)) = (n + 1)! / 2 ^ n := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (two_pow_mul_sum_permRealization n)
  push_cast at h
  rw [uniformMean, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h

/-- [CDGHKM] Proposition 4.5 (arXiv:2107.11212): `E(π_n²) = (n + 1)(2n + 1)!/12^n`. -/
theorem uniformMean_permRealization_sq (n : ℕ) :
    uniformMean (fun σ : Perm (Fin n) => (permRealization σ : ℝ) ^ 2) =
      (n + 1) * (2 * n + 1)! / 12 ^ n := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (twelve_pow_mul_sum_permRealization_sq n)
  rw [Nat.factorial_succ] at h
  push_cast at h
  rw [uniformMean, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h

/-- [CDGHKM] Corollary 4.6 (arXiv:2107.11212): `V(π_n) = E(π_n²) - E(π_n)² =
(1/n!) ((n + 1)! (2n + 1)!/12^n - (n! (n + 1)!)²/(n! 4^n))`. -/
theorem uniformVariance_permRealization (n : ℕ) :
    uniformVariance (fun σ : Perm (Fin n) => (permRealization σ : ℝ)) =
        uniformMean (fun σ : Perm (Fin n) => (permRealization σ : ℝ) ^ 2) -
          uniformMean (fun σ : Perm (Fin n) => (permRealization σ : ℝ)) ^ 2 ∧
      uniformVariance (fun σ : Perm (Fin n) => (permRealization σ : ℝ)) =
        1 / n ! * ((n + 1)! * (2 * n + 1)! / 12 ^ n - (n ! * (n + 1)!) ^ 2 / (n ! * 4 ^ n)) := by
  refine ⟨uniformVariance_eq _, ?_⟩
  rw [uniformVariance_eq, uniformMean_permRealization, uniformMean_permRealization_sq,
    Nat.factorial_succ n]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [sq, ← mul_pow]; norm_num
  rw [h4]
  push_cast
  field_simp

lemma log_factorial (m : ℕ) : Real.log (m ! : ℝ) = ∑ a ∈ range m, Real.log ((a + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      sum_range_succ, add_comm]

theorem sum_log_permRealization_succ (k : ℕ) :
    ∑ σ : Perm (Fin (k + 1)), Real.log (permRealization σ) =
      k ! * Real.log ((k + 1)! : ℝ) +
        (k + 1) * ∑ τ : Perm (Fin k), Real.log (permRealization τ) := by
  have hlog : ∀ (j : Fin (k + 1)) (τ : Perm (Fin k)),
      Real.log (permRealization (insertLast j τ)) =
        Real.log ((k + 1 - (j : ℕ) : ℕ) : ℝ) + Real.log (permRealization τ) := by
    intro j τ
    have := j.isLt
    rw [permRealization_insertLast, Nat.cast_mul, Real.log_mul]
    · exact Nat.cast_ne_zero.2 (by omega)
    · exact Nat.cast_ne_zero.2 (permRealization_pos τ).ne'
  simp only [sum_perm_succ, hlog, sum_add_distrib, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have hs : ∑ j : Fin (k + 1), Real.log ((k + 1 - (j : ℕ) : ℕ) : ℝ) = Real.log ((k + 1)! : ℝ) := by
    rw [log_factorial]
    exact sum_fin_sub (fun a : ℕ => Real.log (a : ℝ))
  rw [hs]
  push_cast
  ring

/-- [CDGHKM] Proposition 4.8 (arXiv:2107.11212): `E_{μ_n}(log R) = ∑_{i=1}^n log(i!)/i`. -/
theorem uniformMean_log_permRealization (n : ℕ) :
    uniformMean (fun σ : Perm (Fin n) => Real.log (permRealization σ)) =
      ∑ i ∈ Icc 1 n, Real.log (i ! : ℝ) / i := by
  induction n with
  | zero => simp [uniformMean, permRealization_fin_zero]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ← ih, uniformMean, uniformMean,
      sum_log_permRealization_succ, Nat.factorial_succ]
    have hk : (k ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

end TopComb.MergeTrees
