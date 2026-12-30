module

public import TopComb.PosetSorting.CorrelationSwap
public import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A pairing on functions of the minimal elements

The interchange of the two minimal labels gives a symmetric pairing. On its diagonal,
weights in the unit interval suffice to prove a quadratic upper bound for all real weights.
The extension follows by adding a constant and rescaling, since pairing with the constant
function one gives the sum of values on the first labels.

## References

* S. H. Chan and I. Pak, *Correlation inequalities for linear extensions*, Theorems 1.9 and 1.10.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] [Nonempty X] (r : X → X → Prop)

/-- The unnormalized pairing of functions on the two minimal labels. -/
def pairing (f g : X → ℝ) : ℝ :=
  ∑ s ∈ linearExtensions r, f (rankAt s 1) * g (nextMin r s)

/-- The sum of the values of `f` on the first labels of the linear extensions. -/
def firstSum (f : X → ℝ) : ℝ :=
  ∑ s ∈ linearExtensions r, f (rankAt s 1)

theorem pairing_add_left (f g h : X → ℝ) : pairing r (f + g) h = pairing r f h + pairing r g h := by
  simp only [pairing, Pi.add_apply, add_mul, sum_add_distrib]

theorem pairing_smul_left (a : ℝ) (f g : X → ℝ) :
    pairing r (a • f) g = a * pairing r f g := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

theorem pairing_add_right (f g h : X → ℝ) :
    pairing r f (g + h) = pairing r f g + pairing r f h := by
  simp only [pairing, Pi.add_apply, mul_add, sum_add_distrib]

theorem pairing_smul_right (a : ℝ) (f g : X → ℝ) :
    pairing r f (a • g) = a * pairing r f g := by
  unfold pairing
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ a _

theorem pairing_nonneg {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ pairing r f g := sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)

theorem firstSum_add (f g : X → ℝ) : firstSum r (f + g) = firstSum r f + firstSum r g := by
  simp only [firstSum, Pi.add_apply, sum_add_distrib]

theorem firstSum_smul (a : ℝ) (f : X → ℝ) : firstSum r (a • f) = a * firstSum r f := by
  simp only [firstSum, Pi.smul_apply, smul_eq_mul, mul_sum]

theorem firstSum_one : firstSum r 1 = #(linearExtensions r) := by
  simp [firstSum]

theorem pairing_one_right (f : X → ℝ) : pairing r f 1 = firstSum r f := by
  simp [pairing, firstSum]

theorem nextMin_min {r s : X → X → Prop} (hs : s ∈ linearExtensions r) :
    IsMin r (nextMin r s) := by
  unfold nextMin
  split
  · assumption
  · exact rankAt_one_min hs

private theorem pairing_eq_on_min {f g : X → ℝ} (h : ∀ x, IsMin r x → f x = g x) :
    pairing r f f = pairing r g g := by
  refine sum_congr rfl fun s hs => ?_
  rw [h _ (rankAt_one_min hs), h _ (nextMin_min hs)]

private theorem firstSum_eq_on_min {f g : X → ℝ} (h : ∀ x, IsMin r x → f x = g x) :
    firstSum r f = firstSum r g :=
  sum_congr rfl fun _ hs => h _ (rankAt_one_min hs)

variable [IsPartialOrder X r] (hn : 2 ≤ Fintype.card X)

include hn in
/-- The exchange of the first two minimal labels makes the pairing symmetric. -/
theorem pairing_comm (f g : X → ℝ) : pairing r f g = pairing r g f := by
  simpa only [pairing, mul_comm] using sum_nextMin_swap r hn (fun a b => f a * g b)

include hn in
theorem pairing_one_left (f : X → ℝ) : pairing r 1 f = firstSum r f := by
  rw [pairing_comm r hn, pairing_one_right]

private theorem symmetrize_max (a b : ℝ) :
    (a ^ 2 - (max a b - a) ^ 2) + (b ^ 2 - (max b a - b) ^ 2) = 2 * (a * b) := by
  rw [max_comm b a]
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left h]
    ring

include hn in
/-- A diagonal value of the pairing as the difference of two sums of squares. -/
theorem sum_sq_sub_sum_max_eq_pairing (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsupp : ∀ x, ¬ IsMin r x → w x = 0) :
    (∑ s ∈ linearExtensions r, w (rankAt s 1) ^ 2) -
      (∑ s ∈ linearExtensions r, (max (w (rankAt s 1)) (w (rankAt s 2)) - w (rankAt s 1)) ^ 2) =
      pairing r w w := by
  let F (x y : X) := w x ^ 2 - (max (w x) (w y) - w x) ^ 2
  rw [← sum_sub_distrib]
  refine Eq.trans (b := ∑ s ∈ linearExtensions r, F (rankAt s 1) (nextMin r s)) ?_ ?_
  · refine sum_congr rfl fun s _ => ?_
    by_cases h : IsMin r (rankAt s 2)
    · simp only [F, nextMin, h, ↓reduceIte]
    · simp only [F, nextMin, h, ↓reduceIte, hsupp _ h, max_eq_left (hw _), max_self]
  · apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [two_mul]
    conv_lhs =>
      rhs
      rw [sum_nextMin_swap r hn F]
    rw [← sum_add_distrib, pairing, mul_sum]
    exact sum_congr rfl fun s _ => symmetrize_max (w (rankAt s 1)) (w (nextMin r s))

include hn in
private theorem pairing_affine (a b : ℝ) (f : X → ℝ) :
    pairing r (a • (f + b • 1)) (a • (f + b • 1)) =
      a ^ 2 * (pairing r f f + 2 * b * firstSum r f + b ^ 2 * #(linearExtensions r)) := by
  rw [pairing_smul_left, pairing_smul_right, pairing_add_left, pairing_add_right,
    pairing_add_right, pairing_smul_right, pairing_smul_left, pairing_smul_left,
    pairing_smul_right, pairing_one_left r hn, pairing_one_right, pairing_one_right, firstSum_one]
  ring

private theorem remove_affine {a b n q m : ℝ} (ha : 0 < a)
    (h : n * (a ^ 2 * (q + 2 * b * m + b ^ 2 * n)) ≤ (a * (m + b * n)) ^ 2) :
    n * q ≤ m ^ 2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  linarith only [h]

include hn in
/-- To prove the diagonal bound for all real functions, it suffices to prove it for
weights in the unit interval supported on minimal elements. -/
theorem pairing_bound_of_unit
    (h : ∀ w : X → ℝ, (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) → (∀ x, ¬ IsMin r x → w x = 0) →
      (#(linearExtensions r) : ℝ) * pairing r w w ≤ (firstSum r w) ^ 2) (f : X → ℝ) :
    (#(linearExtensions r) : ℝ) * pairing r f f ≤ (firstSum r f) ^ 2 := by
  let M := (∑ x, |f x|) + 1
  have hM : 0 < M := by unfold M; positivity
  have h₂ : 0 < 2 * M := by positivity
  have hbound (x : X) : |f x| ≤ M :=
    (single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg (f x)) (mem_univ x)).trans
      (le_add_of_nonneg_right zero_le_one)
  let a : ℝ := (2 * M)⁻¹
  let v := a • (f + M • 1)
  let w (x : X) := if IsMin r x then v x else 0
  have he (x : X) (hx : IsMin r x) : w x = v x := by simp [w, hx]
  have hu (x : X) : w x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hx : IsMin r x
    · rw [he x hx]
      change 0 ≤ (2 * M)⁻¹ * (f x + M * 1) ∧ (2 * M)⁻¹ * (f x + M * 1) ≤ 1
      obtain ⟨hlo, hhi⟩ := abs_le.1 (hbound x)
      exact ⟨mul_nonneg (inv_nonneg.2 h₂.le) (by linarith), (inv_mul_le_iff₀ h₂).2 (by linarith)⟩
    · simp [w, hx]
  have hw := h w hu (fun x hx => by simp [w, hx])
  rw [pairing_eq_on_min r he, firstSum_eq_on_min r he] at hw
  unfold v at hw
  rw [pairing_affine r hn, firstSum_smul, firstSum_add, firstSum_smul, firstSum_one] at hw
  exact remove_affine (inv_pos.2 h₂) hw

end TopComb.PosetSorting
