module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A linear programming bound for binary codes

A binary code of length `n` is seen as a family `𝓒` of subsets of a set with `n` elements; the
Hamming distance of `A` and `B` is `|A ∆ B|`. Two sets are neighbours in the cube if they differ in
one element.

* `TopComb.card_code_mul_le`: let the distances in `𝓒` be at least `d`, and let `f ≥ 0` be a
  function on the cube that vanishes outside of a family `𝓑` and is not zero. If for each vertex the
  sum of `f` over the neighbours is at least `l` times the value of `f` at the vertex, then
  `(l - n + 2 d) |𝓒| ≤ 2 d |𝓑|`;
* `TopComb.card_code_mul_le_sum_choose`: the case of a function supported on the sets with less
  than `b` elements, with `l = 2 √(a (n - b)) (1 - 1 / (b - a - 1))` for `a + 2 ≤ b ≤ n`.

For the first result, let `χ_S (X) = (-1) ^ |S ∩ X|` and `φ = ∑ f(S) χ_S`. The function
`g(X) = (2 d - 2 |X|) φ(X)²` is a combination of the characters with nonnegative coefficients, and
`g(A ∆ B) ≤ 0` for different members `A, B` of the code. The estimate follows if
`∑_{A, B ∈ 𝓒} g(A ∆ B)` is bounded from both sides. The test function of the second result is
`f(S) = (j - a) (b - j) / √C(n, j)` for `a < j = |S| < b`.

## References

* R. J. McEliece, E. R. Rodemich, H. Rumsey, L. R. Welch, *New upper bounds on the rate of a code
  via the Delsarte–MacWilliams inequalities*, IEEE Trans. Inform. Theory 23 (1977), 157–166.
* M. Navon, A. Samorodnitsky, *Linear programming bounds for codes via a covering argument*,
  Discrete Comput. Geom. 41 (2009), 199–207.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace TopComb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Characters of the cube -/

omit [Fintype ι] in
private theorem neg_one_pow_card_inter_symmDiff (S A B : Finset ι) :
    (-1 : ℝ) ^ #(S ∩ (A ∆ B)) = (-1) ^ #(S ∩ A) * (-1) ^ #(S ∩ B) := by
  have h1 : S ∩ (A ∆ B) = (S ∩ A) \ (S ∩ B) ∪ (S ∩ B) \ (S ∩ A) := by
    ext x
    simp only [mem_inter, mem_symmDiff, mem_union, mem_sdiff]
    tauto
  have h2 := card_sdiff_add_card_inter (S ∩ A) (S ∩ B)
  have h3 := card_sdiff_add_card_inter (S ∩ B) (S ∩ A)
  rw [inter_comm (S ∩ B)] at h3
  rw [h1, card_union_of_disjoint disjoint_sdiff_sdiff, ← h2, ← h3, pow_add, pow_add, pow_add]
  have h4 : ((-1 : ℝ) ^ #(S ∩ A ∩ (S ∩ B))) * (-1) ^ #(S ∩ A ∩ (S ∩ B)) = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (-(-1 : ℝ) ^ #((S ∩ A) \ (S ∩ B)) * (-1) ^ #((S ∩ B) \ (S ∩ A))) * h4

/-- The sum of the characters of the singletons. -/
private theorem sum_neg_one_pow_card_singleton_inter (X : Finset ι) :
    ∑ i, (-1 : ℝ) ^ #({i} ∩ X) = Fintype.card ι - 2 * #X := by
  have h1 : ∀ i, (-1 : ℝ) ^ #({i} ∩ X) = 1 - 2 * if i ∈ X then 1 else 0 := fun i => by
    by_cases h : i ∈ X
    · rw [singleton_inter_of_mem h]
      simp [h]
      norm_num
    · rw [singleton_inter_of_notMem h]
      simp [h]
  simp only [h1, sum_sub_distrib, ← mul_sum]
  simp

/-- **A linear programming bound for binary codes.** Let `𝓒` be a family of subsets of a set with
`n` elements with `|A ∆ B| ≥ d ≥ 0` for different members. Let `f ≥ 0` be a function on the subsets
that vanishes outside of `𝓑`, has a positive value, and satisfies `∑ i, f (S ∆ {i}) ≥ l f (S)` for
all `S`. If `l ≥ n - 2 d`, then `(l - n + 2 d) |𝓒| ≤ 2 d |𝓑|`. -/
theorem card_code_mul_le {𝓒 𝓑 : Finset (Finset ι)} {d l : ℝ} (hd : 0 ≤ d) {f : Finset ι → ℝ}
    (h𝓒 : ∀ A ∈ 𝓒, ∀ B ∈ 𝓒, A ≠ B → d ≤ #(A ∆ B))
    (hf : ∀ S, 0 ≤ f S) (h𝓑 : ∀ S ∉ 𝓑, f S = 0) (hne : ∃ S, 0 < f S)
    (hl : ∀ S, l * f S ≤ ∑ i, f (S ∆ {i})) (hld : Fintype.card ι - 2 * d ≤ l) :
    (l - Fintype.card ι + 2 * d) * #𝓒 ≤ 2 * d * #𝓑 := by
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  set m := l - n + 2 * d with hm
  have hm0 : 0 ≤ m := by linarith
  let χ : Finset ι → Finset ι → ℝ := fun S X => (-1) ^ #(S ∩ X)
  have hχ : ∀ S A B, χ S (A ∆ B) = χ S A * χ S B := neg_one_pow_card_inter_symmDiff
  have hχ' : ∀ S T A, χ (S ∆ T) A = χ S A * χ T A := fun S T A => by
    simp only [χ, inter_comm _ A]
    exact neg_one_pow_card_inter_symmDiff A S T
  let φ : Finset ι → ℝ := fun X => ∑ S, f S * χ S X
  let h : Finset ι → ℝ := fun S => ∑ i, f (S ∆ {i}) - (n - 2 * d) * f S
  have hh : ∀ S, m * f S ≤ h S := fun S => by
    have := hl S
    simp only [h, hm]
    linarith
  -- multiplication with the sum of the characters of the singletons
  have h1 : ∀ X, (2 * d - 2 * #X) * φ X = ∑ S, h S * χ S X := fun X => by
    have h2 : (n - 2 * #X) * φ X = ∑ S, (∑ i, f (S ∆ {i})) * χ S X := by
      rw [← sum_neg_one_pow_card_singleton_inter X, sum_mul]
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine Fintype.sum_equiv (Function.Involutive.toPerm (· ∆ {i}) fun S =>
        symmDiff_symmDiff_cancel_right _ _) _ _ fun S => ?_
      change χ {i} X * (f S * χ S X) = f ((S ∆ {i}) ∆ {i}) * χ (S ∆ {i}) X
      rw [symmDiff_symmDiff_cancel_right, hχ']
      ring
    simp only [h, sub_mul, sum_sub_distrib, ← h2, mul_assoc, ← mul_sum]
    ring
  let q : Finset ι → ℝ := fun U => ∑ A ∈ 𝓒, χ U A
  -- the sum over all pairs of members of the code
  have h2 : ∑ A ∈ 𝓒, ∑ B ∈ 𝓒, (2 * d - 2 * #(A ∆ B)) * φ (A ∆ B) ^ 2 =
      ∑ S, ∑ T, f S * h T * q (S ∆ T) ^ 2 := by
    have h3 : ∀ X, (2 * d - 2 * #X) * φ X ^ 2 = ∑ S, ∑ T, f S * h T * χ (S ∆ T) X := fun X => by
      rw [sq, ← mul_assoc, h1, mul_comm, sum_mul_sum]
      refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
      rw [hχ']
      ring
    have h4 : ∀ U, q U ^ 2 = ∑ A ∈ 𝓒, ∑ B ∈ 𝓒, χ U (A ∆ B) := fun U => by
      simp only [q, sq, sum_mul_sum, hχ]
    simp only [h3, h4, mul_sum]
    rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  have h0 : ∀ S, 0 ≤ h S := fun S => (mul_nonneg hm0 (hf S)).trans (hh S)
  -- the lower bound, from the diagonal `S = T`
  have h3 : m * (∑ S, f S ^ 2) * #𝓒 ^ 2 ≤ ∑ S, ∑ T, f S * h T * q (S ∆ T) ^ 2 := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun S _ => ?_
    refine le_trans ?_ (single_le_sum (f := fun T => f S * h T * q (S ∆ T) ^ 2)
      (fun T _ => mul_nonneg (mul_nonneg (hf S) (h0 T)) (sq_nonneg _)) (mem_univ S))
    have h4 : q (S ∆ S) = #𝓒 := by simp [q, χ]
    simp only [h4]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (hh S) (hf S)]
  -- the upper bound, where only the diagonal `A = B` contributes
  have h4 : ∑ A ∈ 𝓒, ∑ B ∈ 𝓒, (2 * d - 2 * #(A ∆ B)) * φ (A ∆ B) ^ 2 ≤
      #𝓒 * (2 * d * (∑ S, f S) ^ 2) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun A hA => ?_
    rw [← add_sum_erase _ _ hA]
    have h5 : ∑ B ∈ 𝓒.erase A, (2 * d - 2 * #(A ∆ B)) * φ (A ∆ B) ^ 2 ≤ 0 :=
      sum_nonpos fun B hB => mul_nonpos_of_nonpos_of_nonneg
        (by linarith [h𝓒 A hA B (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm]) (sq_nonneg _)
    have h6 : φ (A ∆ A) = ∑ S, f S := by simp [φ, χ]
    rw [h6]
    simp only [symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero]
    linarith
  obtain ⟨S₀, hS₀⟩ := hne
  have h5 : 0 < ∑ S, f S ^ 2 :=
    sum_pos' (fun S _ => sq_nonneg _) ⟨S₀, mem_univ _, by positivity⟩
  rcases 𝓒.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp only [card_empty, Nat.cast_zero, mul_zero]
    positivity
  have h6 : (0 : ℝ) < #𝓒 := by exact_mod_cast card_pos.2 ⟨A₀, hA₀⟩
  have h7 : (∑ S, f S) ^ 2 ≤ #𝓑 * ∑ S, f S ^ 2 := by
    have h8 : ∑ S, f S = ∑ S ∈ 𝓑, f S := (sum_subset (subset_univ _) fun S _ hS => h𝓑 S hS).symm
    rw [h8]
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  refine le_of_mul_le_mul_right ?_ (mul_pos h5 h6)
  have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ #𝓒 * (2 * d))
  linarith [h3.trans (h2.symm.le.trans h4)]

/-! ### Functions of the size -/

/-- The sum of a function of the size over the neighbours of `S`. -/
private theorem sum_card_symmDiff_singleton (u : ℕ → ℝ) (S : Finset ι) :
    ∑ i, u #(S ∆ {i}) = #S * u (#S - 1) + (Fintype.card ι - #S) * u (#S + 1) := by
  have h1 : ∀ i ∈ S, u #(S ∆ {i}) = u (#S - 1) := fun i hi => by
    rw [← card_erase_of_mem hi]
    congr 2
    ext x
    simp only [mem_symmDiff, mem_singleton, mem_erase]
    grind
  have h2 : ∀ i ∈ Sᶜ, u #(S ∆ {i}) = u (#S + 1) := fun i hi => by
    rw [← card_insert_of_notMem (mem_compl.1 hi)]
    congr 2
    ext x
    have := mem_compl.1 hi
    simp only [mem_symmDiff, mem_singleton, mem_insert]
    grind
  rw [← sum_add_sum_compl S, sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ S)]

/-- The weight `(j - a) (b - j)` for `a < j < b`, divided by the root of the binomial
coefficient. -/
private noncomputable def layerWeight (n a b j : ℕ) : ℝ :=
  if a < j ∧ j < b then ((j : ℝ) - a) * (b - j) / √(n.choose j) else 0

private theorem layerWeight_nonneg (n a b j : ℕ) : 0 ≤ layerWeight n a b j := by
  rw [layerWeight]
  split_ifs with h
  · have h1 : (a : ℝ) ≤ j := by exact_mod_cast h.1.le
    have h2 : (j : ℝ) ≤ b := by exact_mod_cast h.2.le
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)
  · exact le_rfl

private theorem layerWeight_of_le {n a b j : ℕ} (h1 : a ≤ j) (h2 : j ≤ b) :
    layerWeight n a b j = ((j : ℝ) - a) * (b - j) / √(n.choose j) := by
  rw [layerWeight]
  split_ifs with h
  · rfl
  · rcases (by omega : j = a ∨ j = b) with rfl | rfl <;> simp

/-- The test function on the layers: for `a < j < b ≤ n` the sum over the neighbours is at least
`2 √(a (n - b)) (1 - 1 / (b - a - 1))` times the value. -/
private theorem mul_layerWeight_le {n a b j : ℕ} (hbn : b ≤ n)
    (hjn : j ≤ n) :
    2 * √(a * (n - b)) * (1 - 1 / ((b : ℝ) - a - 1)) * layerWeight n a b j ≤
      j * layerWeight n a b (j - 1) + (n - j) * layerWeight n a b (j + 1) := by
  by_cases hj : a < j ∧ j < b
  swap
  · have h1 : layerWeight n a b j = 0 := by rw [layerWeight, ite_eq_right hj]
    rw [h1, mul_zero]
    have h2 : (j : ℝ) ≤ n := by exact_mod_cast hjn
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (layerWeight_nonneg _ _ _ _))
      (mul_nonneg (by linarith) (layerWeight_nonneg _ _ _ _))
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨h1, h2⟩ := hj
  rw [Nat.add_sub_cancel, layerWeight_of_le (j := i) (by omega) (by omega),
    layerWeight_of_le (j := i + 1) (by omega) (by omega),
    layerWeight_of_le (j := i + 1 + 1) (by omega) (by omega)]
  have ha : (a : ℝ) ≤ i := by exact_mod_cast (by omega : a ≤ i)
  have hb : (i : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : i + 2 ≤ b)
  have hn : (b : ℝ) ≤ n := by exact_mod_cast hbn
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hc : ∀ t ≤ n, (0 : ℝ) < n.choose t := fun t ht => by exact_mod_cast Nat.choose_pos ht
  have hc0 := hc i (by omega)
  have hc1 := hc (i + 1) (by omega)
  have hc2 := hc (i + 1 + 1) (by omega)
  set c₀ : ℝ := ((n.choose i : ℕ) : ℝ)
  set c₁ : ℝ := ((n.choose (i + 1) : ℕ) : ℝ)
  set c₂ : ℝ := ((n.choose (i + 1 + 1) : ℕ) : ℝ)
  set s := √((a : ℝ) * (n - b))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  -- the recursion of the binomial coefficients
  have e1 : c₁ * (i + 1) = c₀ * (n - i) := by
    have h := Nat.choose_succ_right_eq n i
    have h' : (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) = n.choose i * ((n - i : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    exact h'
  have e2 : c₂ * (i + 2) = c₁ * (n - i - 1) := by
    have h := Nat.choose_succ_right_eq n (i + 1)
    have h' : (n.choose (i + 1 + 1) : ℝ) * ((i + 1 + 1 : ℕ) : ℝ) =
        n.choose (i + 1) * ((n - (i + 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    linarith
  -- the two neighbouring layers
  have k1 : s / √c₁ ≤ (i + 1) / √c₀ := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hc1) (Real.sqrt_pos.2 hc0),
      ← Real.sqrt_mul (by nlinarith), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ i + 1),
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : (i + 1 : ℝ) ^ 2 * c₁ = (i + 1) * (n - i) * c₀ := by linear_combination (i + 1 : ℝ) * e1
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hc0.le
    nlinarith
  have k2 : s / √c₁ ≤ (n - i - 1) / √c₂ := by
    have h3 : (0 : ℝ) ≤ n - i - 1 := by linarith
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hc1) (Real.sqrt_pos.2 hc2),
      ← Real.sqrt_mul (by nlinarith), ← Real.sqrt_sq h3, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : (n - i - 1 : ℝ) ^ 2 * c₁ = (n - i - 1) * (i + 2) * c₂ := by
      linear_combination (-(n - i - 1 : ℝ)) * e2
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hc2.le
    nlinarith
  push_cast
  set x : ℝ := i - a with hx
  set y : ℝ := b - i - 2 with hy
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hw : (1 - 1 / ((b : ℝ) - a - 1)) * ((x + 1) * (y + 1)) ≤ (x + 1) * (y + 1) - 1 := by
    have h3 : (b : ℝ) - a - 1 = x + y + 1 := by rw [hx, hy]; ring
    have h4 : 0 < x + y + 1 := by linarith
    have h5 : 1 ≤ 1 / (x + y + 1) * ((x + 1) * (y + 1)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h4]
      nlinarith [mul_nonneg hx0 hy0]
    rw [h3]
    linarith
  have h3 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ x * (y + 2))
  have h4 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ (x + 2) * y)
  have h5 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * (s / √c₁))
  have g1 : 2 * s * (1 - 1 / ((b : ℝ) - a - 1)) * (((i : ℝ) + 1 - a) * (b - (i + 1)) / √c₁) =
      2 * (s / √c₁) * ((1 - 1 / ((b : ℝ) - a - 1)) * ((x + 1) * (y + 1))) := by
    rw [hx, hy]; ring
  have g2 : ((i : ℝ) + 1) * (((i : ℝ) - a) * (b - i) / √c₀) +
      (n - (i + 1)) * (((i : ℝ) + 1 + 1 - a) * (b - (i + 1 + 1)) / √c₂) =
      x * (y + 2) * ((i + 1) / √c₀) + (x + 2) * y * ((n - i - 1) / √c₂) := by
    rw [hx, hy]; ring
  rw [g1, g2]
  linarith

/-- **A finite form of the linear programming bound for binary codes.** Let `𝓒` be a family of
subsets of a set with `n` elements with `|A ∆ B| ≥ d ≥ 0` for different members, let `a + 2 ≤ b ≤ n`
and `l = 2 √(a (n - b)) (1 - 1 / (b - a - 1))`. If `l ≥ n - 2 d`, then
`(l - n + 2 d) |𝓒| ≤ 2 d ∑_{j < b} C(n, j)`. -/
theorem card_code_mul_le_sum_choose {𝓒 : Finset (Finset ι)} {d : ℝ} (hd : 0 ≤ d)
    (h𝓒 : ∀ A ∈ 𝓒, ∀ B ∈ 𝓒, A ≠ B → d ≤ #(A ∆ B)) {a b : ℕ} (hab : a + 2 ≤ b)
    (hb : b ≤ Fintype.card ι)
    (h : Fintype.card ι - 2 * d ≤ 2 * √(a * (Fintype.card ι - b)) * (1 - 1 / ((b : ℝ) - a - 1))) :
    (2 * √(a * (Fintype.card ι - b)) * (1 - 1 / ((b : ℝ) - a - 1)) - Fintype.card ι + 2 * d) * #𝓒 ≤
      2 * d * ∑ j ∈ range b, ((Fintype.card ι).choose j : ℝ) := by
  have h1 := card_code_mul_le (𝓑 := {S | #S < b}) hd
    (f := fun S => layerWeight (Fintype.card ι) a b #S)
    h𝓒 (fun S => layerWeight_nonneg _ _ _ _) (fun S hS => ?_) ?_ (fun S => ?_) h
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2 : (univ.filter fun S : Finset ι => #S < b) ⊆
        (range b).biUnion fun j => univ.powersetCard j :=
      fun S hS => mem_biUnion.2 ⟨#S, mem_range.2 (mem_filter.1 hS).2, mem_powersetCard_univ.2 rfl⟩
    have h3 := (card_le_card h2).trans card_biUnion_le
    simp only [card_powersetCard, card_univ] at h3
    exact_mod_cast h3
  · have h2 : ¬ #S < b := by simpa using hS
    exact ite_eq_right fun h => h2 h.2
  · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := a + 1)
      (by rw [card_univ]; omega)
    refine ⟨S, ?_⟩
    rw [hS, layerWeight, ite_eq_left (by omega)]
    have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
    have h3 : (0 : ℝ) < (Fintype.card ι).choose (a + 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    push_cast
    exact div_pos (mul_pos (by linarith) (by linarith)) (Real.sqrt_pos.2 h3)
  · rw [sum_card_symmDiff_singleton]
    exact mul_layerWeight_le hb (card_le_univ S)

end TopComb
