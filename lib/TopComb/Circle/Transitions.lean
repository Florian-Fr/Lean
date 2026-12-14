module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

@[expose] public section

/-!
# Counting the sign changes of an ordered antipodal half-circle

Samples `0 = t₀ < ⋯ < t_N = P` on an interval carry signs `b i`, starting with `true` and ending
with `false`. The sign changes between successive samples (`changes`) are odd in number
(`odd_card_changes`), and if each costs more than `P/(2l+1)`, there are at most `2l − 1` of them
(`card_changes_le`). `TopComb.Circle.circle_clique_separation` (`Circle/Separation.lean`) uses this
on one half-turn of the circle.
-/

namespace TopComb.Circle.CircleTransitions

open Finset

/-- Intervals between successive samples whose endpoint signs differ. -/
def changes {N : ℕ} (b : Fin (N+1) → Bool) : Finset (Fin N) :=
  univ.filter fun i => b i.castSucc ≠ b i.succ

/-- The intervals in which a sign change occurred before sample i. -/
def preceding {N : ℕ} (b : Fin (N+1) → Bool) (i : Fin (N+1)) : Finset (Fin N) :=
  (changes b).filter fun j => j.val < i.val

private theorem preceding_succ {N : ℕ} (b : Fin (N+1) → Bool) (i : Fin N) :
    preceding b i.succ =
      if i∈changes b then insert i (preceding b i.castSucc) else preceding b i.castSucc := by
  ext j
  by_cases hi : i∈changes b
  · simp only [ite_eq_left hi,preceding,mem_filter,Fin.val_succ,Fin.val_castSucc,mem_insert]
    constructor
    · rintro ⟨hj,hle⟩
      rcases eq_or_ne j i with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨hj,by have hv : j.val ≠ i.val := fun e => h (Fin.ext e); omega⟩
    · rintro (rfl | ⟨h₁,h₂⟩) <;> exact ⟨by assumption,by omega⟩
  · simp only [ite_eq_right hi,preceding,mem_filter,Fin.val_succ,Fin.val_castSucc]
    constructor
    · rintro ⟨hj,hle⟩
      have hne : j ≠ i := fun e => hi (e ▸ hj)
      exact ⟨hj,by have hv : j.val ≠ i.val := fun e => hne (Fin.ext e); omega⟩
    · rintro ⟨hj,hle⟩
      exact ⟨hj,by omega⟩

/-- The sign at a sample records the parity of preceding transitions. -/
theorem signed_prefix {N : ℕ} (b : Fin (N+1) → Bool) (h₀ : b 0 = true)
    (i : Fin (N+1)) : (-1:ℝ)^(preceding b i).card = if b i then 1 else -1 := by
  induction i using Fin.induction with
  | zero => simp [preceding,h₀]
  | succ i ih =>
    rw [preceding_succ]
    by_cases hi : i ∈ changes b
    · have diff : b i.castSucc ≠ b i.succ := (mem_filter.mp hi).2
      have off : i ∉ preceding b i.castSucc := by simp [preceding]
      rw [ite_eq_left hi,card_insert_of_notMem off,pow_succ,ih]
      cases h₁ : b i.castSucc <;> cases h₂ : b i.succ <;> simp_all
    · have eq : b i.castSucc = b i.succ := by simpa [changes] using hi
      rw [ite_eq_right hi,ih,eq]

/-- Opposite endpoint signs force an odd number of transitions. -/
theorem odd_card_changes {N : ℕ} (b : Fin (N+1) → Bool) (h₀ : b 0 = true)
    (h₁ : b (Fin.last N) = false) : Odd (changes b).card := by
  have last : preceding b (Fin.last N) = changes b := by
    apply filter_true_of_mem
    exact fun j _ => j.isLt
  apply (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℝ) ≠ 1)).mp
  simpa only [last,h₁,ite_false,Bool.false_eq_true] using signed_prefix b h₀ (Fin.last N)

/-- If each transition costs more than P/(2l+1) in an interval of length P,
at most 2l−1 transitions occur. -/
theorem card_changes_le {N l : ℕ} {P : ℝ} (hP : 0<P)
    (t : Fin (N+1) → ℝ) (b : Fin (N+1) → Bool) (first : t 0=0) (last : t (Fin.last N)=P)
    (h₀ : b 0=true) (h₁ : b (Fin.last N)=false) (ht : StrictMono t)
    (gap : ∀ i : Fin N, b i.castSucc ≠ b i.succ → P/(2*(l:ℝ)+1) < t i.succ-t i.castSucc) :
    (changes b).card ≤ 2*l-1 := by
  have odd := odd_card_changes b h₀ h₁
  have occupied := card_pos.mp odd.pos
  let δ := P/(2*(l:ℝ)+1)
  have total : ∑ i : Fin N, (t i.succ-t i.castSucc) = P := by
    have h := Fin.sum_univ_succ t
    have h' := Fin.sum_univ_castSucc t
    rw [sum_sub_distrib]
    linarith
  have cost : ((changes b).card : ℝ)*δ < P := calc
    _ = ∑ _i ∈ changes b, δ := by simp
    _ < ∑ i ∈ changes b, (t i.succ-t i.castSucc) :=
      sum_lt_sum_of_nonempty occupied fun i hi => gap i (mem_filter.mp hi).2
    _ ≤ ∑ i : Fin N, (t i.succ-t i.castSucc) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        sub_nonneg.mpr (ht.monotone i.castSucc_le_succ)
    _ = P := total
  have denom : 0 < 2*(l:ℝ)+1 := by positivity
  have used : ((changes b).card : ℝ)*P < (2*(l:ℝ)+1)*P := by
    dsimp only [δ] at cost
    rw [← mul_div_assoc,div_lt_iff₀ denom] at cost
    linarith only [cost]
  have count : (changes b).card < 2*l+1 := by exact_mod_cast (lt_of_mul_lt_mul_right used hP.le)
  obtain ⟨q,hq⟩ := odd
  omega

end TopComb.Circle.CircleTransitions
