module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Koszul operators

Let `z ∈ ℂʳ` and let `w_S`, `S ⊆ {1, …, r}`, be unit vectors of a space `W`. On the sum of copies of
`W`, one for each `S`, let `E` be the projection onto the lines of the `w_S`. The Koszul operator
`D` maps the copy of `S` to the copies of the sets that differ from `S` in one element; it is odd
and satisfies `D² = |z|² E`. If `|z| = 1`, then `U = D + 1 - E` is an involution that carries the
odd part of the sum to the range of the operator that is `E` on the even part and `1 - E` on the odd
part (`TopComb.IndexClasses.koszul_involution`).
-/

noncomputable section

open Finset
open scoped InnerProductSpace ComplexConjugate symmDiff

namespace TopComb.IndexClasses

variable {r : ℕ}

/-- The coefficients of the Koszul operator. -/
def kap (z : Fin r → ℂ) (i : Fin r) (T : Finset (Fin r)) : ℂ :=
  (-1) ^ #{k ∈ T | k < i} * if i ∈ T then conj (z i) else z i

theorem neg_one_pow_card_symmDiff (A : Finset (Fin r)) (j : Fin r) :
    (-1 : ℂ) ^ #(A ∆ {j}) = -(-1) ^ #A := by
  by_cases h : j ∈ A
  · rw [show A ∆ {j} = A.erase j by ext; simp [mem_symmDiff]; grind, ← card_erase_add_one h,
      pow_succ]
    ring
  · rw [show A ∆ {j} = insert j A by ext; simp [mem_symmDiff]; grind, card_insert_of_notMem h,
      pow_succ]
    ring

theorem kap_symmDiff_of_ne (z : Fin r → ℂ) {i j : Fin r} (h : i ≠ j) (T : Finset (Fin r)) :
    kap z j (T ∆ {i}) = if i < j then -kap z j T else kap z j T := by
  have h₁ : j ∈ T ∆ {i} ↔ j ∈ T := by simp [mem_symmDiff, h.symm]
  rw [kap, kap, if_congr h₁ rfl rfl]
  split_ifs with h₂
  all_goals
    first
    | rw [show ({k ∈ T ∆ {i} | k < j} : Finset (Fin r)) = {k ∈ T | k < j} ∆ {i} by
        ext; simp [mem_symmDiff]; grind, neg_one_pow_card_symmDiff, neg_mul]
    | rw [show ({k ∈ T ∆ {i} | k < j} : Finset (Fin r)) = {k ∈ T | k < j} by
        ext; simp [mem_symmDiff]; grind]

theorem kap_mul_self (z : Fin r → ℂ) (i : Fin r) (T : Finset (Fin r)) :
    kap z i T * kap z i (T ∆ {i}) = z i * conj (z i) := by
  have h₁ : i ∈ T ∆ {i} ↔ ¬i ∈ T := by simp [mem_symmDiff]
  have h₂ : ({k ∈ T ∆ {i} | k < i} : Finset (Fin r)) = {k ∈ T | k < i} := by
    ext; simp [mem_symmDiff]; grind
  have h₃ : ((-1 : ℂ) ^ #{k ∈ T | k < i}) * (-1) ^ #{k ∈ T | k < i} = 1 := by
    rw [← mul_pow]; simp
  rw [kap, kap, if_congr h₁ rfl rfl, h₂]
  split_ifs <;> linear_combination (z i * conj (z i)) * h₃

/-- **The square of the Koszul operator.** -/
theorem sum_kap (z : Fin r → ℂ) (a : Finset (Fin r) → ℂ) (T : Finset (Fin r)) :
    ∑ i, kap z i T * ∑ j, kap z j (T ∆ {i}) * a (T ∆ {i} ∆ {j}) =
      (∑ i, z i * conj (z i)) * a T := by
  let f (i j : Fin r) : ℂ := kap z i T * (kap z j (T ∆ {i}) * a (T ∆ {i} ∆ {j}))
  have h₁ (i j : Fin r) : f i j + f j i = if i = j then 2 * (z i * conj (z i) * a T) else 0 := by
    split_ifs with h
    · subst h
      simp only [f]
      rw [symmDiff_assoc, symmDiff_self, ← mul_assoc, kap_mul_self]
      rw [symmDiff_bot]
      ring
    · simp only [f]
      rw [symmDiff_right_comm T {j} {i}, kap_symmDiff_of_ne z h, kap_symmDiff_of_ne z (Ne.symm h)]
      rcases lt_or_gt_of_ne h with h | h
      · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
      · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
  have h₂ : 2 * ∑ i, ∑ j, f i j = 2 * ((∑ i, z i * conj (z i)) * a T) := by
    rw [two_mul]
    nth_rw 2 [sum_comm]
    simp_rw [← sum_add_distrib, h₁]
    rw [sum_mul, mul_sum]
    simp
  simp_rw [mul_sum]
  exact mul_left_cancel₀ two_ne_zero h₂

theorem even_card_symmDiff (T : Finset (Fin r)) (i : Fin r) : Even #(T ∆ {i}) ↔ ¬Even #T := by
  by_cases h : i ∈ T
  · rw [show T ∆ {i} = T.erase i by ext; simp [mem_symmDiff]; grind]
    have := card_erase_add_one h
    grind
  · rw [show T ∆ {i} = insert i T by ext; simp [mem_symmDiff]; grind, card_insert_of_notMem h]
    grind

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The Koszul operator** with the coefficients `z` and the vectors `w`. -/
def koszul (z : Fin r → ℂ) (w : Finset (Fin r) → W) :
    (Finset (Fin r) → W) →L[ℂ] (Finset (Fin r) → W) :=
  ContinuousLinearMap.pi fun T ↦ ∑ i, kap z i T •
    ((innerSL ℂ (w (T ∆ {i}))).smulRight (w T)).comp (ContinuousLinearMap.proj (T ∆ {i}))

theorem koszul_apply (z : Fin r → ℂ) (w : Finset (Fin r) → W) (φ : Finset (Fin r) → W)
    (T : Finset (Fin r)) : koszul z w φ T =
      (∑ i, kap z i T * ⟪w (T ∆ {i}), φ (T ∆ {i})⟫_ℂ) • w T := by
  simp [koszul, sum_smul, mul_smul]

theorem kap_smul (z : Fin r → ℂ) (c : ℂ) (i : Fin r) (T : Finset (Fin r)) :
    kap (c • z) i T = (if i ∈ T then conj c else c) * kap z i T := by
  rw [kap, kap]
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The operator does not change if the vectors are multiplied by the powers of a number `a` with
`|a| = 1`, and the coefficients by `a`. -/
theorem koszul_smul {a : ℂ} (ha : ‖a‖ = 1) (z : Fin r → ℂ) (w : Finset (Fin r) → W) :
    koszul (a • z) (fun S ↦ a ^ #S • w S) = koszul z w := by
  have ha' : a * conj a = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  refine ContinuousLinearMap.ext fun φ ↦ funext fun T ↦ ?_
  rw [koszul_apply, koszul_apply, smul_smul, sum_mul]
  refine congrArg (· • w T) (sum_congr rfl fun i _ ↦ ?_)
  rw [inner_smul_left, kap_smul, map_pow]
  generalize ⟪w (T ∆ {i}), φ (T ∆ {i})⟫_ℂ = q
  have h₂ (k : ℕ) : (conj a) ^ k * a ^ k = 1 := by rw [← mul_pow, mul_comm (conj a), ha', one_pow]
  by_cases hi : i ∈ T
  · have h₁ : #T = #(T ∆ {i}) + 1 := by
      rw [show T ∆ {i} = T.erase i by ext; simp [mem_symmDiff]; grind, card_erase_add_one hi]
    rw [ite_eq_left hi, h₁, pow_succ]
    linear_combination (kap z i T * q) * (a * conj a * h₂ #(T ∆ {i}) + ha')
  · have h₁ : #(T ∆ {i}) = #T + 1 := by
      rw [show T ∆ {i} = insert i T by ext; simp [mem_symmDiff]; grind, card_insert_of_notMem hi]
    rw [ite_eq_right hi, h₁, pow_succ]
    linear_combination (kap z i T * q) * (a * conj a * h₂ #T + ha')

variable [FiniteDimensional ℂ W]

theorem continuous_koszul : Continuous fun p : (Fin r → ℂ) × (Finset (Fin r) → W) ↦
    koszul p.1 p.2 := by
  refine continuous_clm_apply.2 fun φ ↦ continuous_pi fun T ↦ ?_
  simp_rw [koszul_apply]
  refine Continuous.smul (continuous_finsetSum _ fun i _ ↦ Continuous.mul ?_ ?_) (by fun_prop)
  · unfold kap
    split_ifs <;> fun_prop
  · fun_prop

omit [FiniteDimensional ℂ W] in
/-- **The involution of the Koszul operator.** Here `E` is the projection onto the lines of the unit
vectors `w`, `N` is `E` on the even part and `1 - E` on the odd part, and `s` is a real number with
`s² |z|² = 1`. -/
theorem koszul_involution {z : Fin r → ℂ} {w : Finset (Fin r) → W} (hw : ∀ S, ⟪w S, w S⟫_ℂ = 1)
    {s : ℂ} (hs : s * s * ∑ i, z i * conj (z i) = 1)
    {E N : (Finset (Fin r) → W) →L[ℂ] (Finset (Fin r) → W)}
    (hE : ∀ φ S, E φ S = ⟪w S, φ S⟫_ℂ • w S)
    (hN : ∀ φ S, N φ S = if Even #S then E φ S else φ S - E φ S) :
    let U := s • koszul z w + 1 - E
    (∀ φ, U (U φ) = φ) ∧ ∀ φ, N (U φ) = U (fun S ↦ if Even #S then 0 else φ S) := by
  intro U
  have hU (φ) (S) : U φ S = s • koszul z w φ S + φ S - E φ S := rfl
  have hi (φ) (S) : ⟪w S, U φ S⟫_ℂ = s * ∑ i, kap z i S * ⟪w (S ∆ {i}), φ (S ∆ {i})⟫_ℂ := by
    rw [hU, inner_sub_right, inner_add_right, inner_smul_right, koszul_apply, inner_smul_right, hw,
      hE, inner_smul_right, hw]
    ring
  constructor
  · intro φ
    funext S
    rw [hU, hE, hi, koszul_apply]
    simp_rw [hi]
    have h := sum_kap z (fun S ↦ ⟪w S, φ S⟫_ℂ) S
    have h₁ : s * ∑ i, kap z i S * (s * ∑ j, kap z j (S ∆ {i}) *
        ⟪w (S ∆ {i} ∆ {j}), φ (S ∆ {i} ∆ {j})⟫_ℂ) = ⟪w S, φ S⟫_ℂ := by
      have h₂ : ∑ i, kap z i S * (s * ∑ j, kap z j (S ∆ {i}) *
          ⟪w (S ∆ {i} ∆ {j}), φ (S ∆ {i} ∆ {j})⟫_ℂ) = s * ∑ i, kap z i S * ∑ j,
            kap z j (S ∆ {i}) * ⟪w (S ∆ {i} ∆ {j}), φ (S ∆ {i} ∆ {j})⟫_ℂ := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [h₂, h]
      linear_combination ⟪w S, φ S⟫_ℂ * hs
    rw [smul_smul, h₁, hU, hE, koszul_apply, smul_smul]
    abel
  · intro φ
    funext S
    rw [hN, hE, hi, hU, hU, hE, hE, koszul_apply, koszul_apply]
    by_cases h : Even #S
    · have h' (i : Fin r) : ¬Even #(S ∆ {i}) := by rw [even_card_symmDiff]; exact not_not.2 h
      simp only [h, h', ite_true, ite_false, inner_zero_right, zero_smul, add_zero, sub_zero]
      rw [smul_smul]
    · have h' (i : Fin r) : Even #(S ∆ {i}) := (even_card_symmDiff _ _).2 h
      simp only [h, h', ite_true, ite_false, inner_zero_right, mul_zero, sum_const_zero, zero_smul,
        smul_zero, zero_add]
      rw [smul_smul]
      abel

end TopComb.IndexClasses
