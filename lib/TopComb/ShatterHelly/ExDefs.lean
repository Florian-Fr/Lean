module

public import TopComb.ShatterHelly.TopDefs
public import Mathlib.Basic.Real.Basic

/-!
# The fractional Helly property with a constant

For a class of finite families of sets, given by a predicate on the families `A : Fin n → Set X`,
the fractional Helly property of order `d` with constant `c` says: whenever at least
`α n.choose (d + 1)` of the `(d + 1)`-element subfamilies of a family of `n ≥ d + 1` members of the
class intersect, where `0 < α ≤ 1`, some `c α n` members have a common point. The class of
families with `b_q(S) ≤ B` for all `S ≠ ∅` and `|S| + q ≤ d` is closed under repeating members.

## Main definitions

* `TopComb.ShatterHelly.LowBettiLE`: the finiteness of the numbers `b_q(S)` with `|S| + q ≤ d`, and
  the bound `b_q(S) ≤ B` for them.
* `TopComb.ShatterHelly.HasFractionalHellyConst`: the fractional Helly property with a constant, for
  the families with at least `n₀` members.

## Main results

* `TopComb.ShatterHelly.inter_comp`, `TopComb.ShatterHelly.LowBettiLE.comp`: families of copies of
  members.
-/

@[expose] public section

noncomputable section

open Finset

universe u

namespace TopComb.ShatterHelly

/-- The low-order Betti numbers of a family are finite and at most `B`: the homology
`H_q(A_S; F)` is finite-dimensional of dimension at most `B` for all `S ≠ ∅` and `q` with
`|S| + q ≤ d`. -/
def LowBettiLE (F : Type u) [Field F] {X : Type u} [TopologicalSpace X] {n : ℕ}
    (A : Fin n → Set X) (d B : ℕ) : Prop :=
  FiniteLowBetti F A d ∧
    ∀ S : Finset (Fin n), S.Nonempty → ∀ q, S.card + q ≤ d → bettiInter F A S q ≤ B

/-- **The fractional Helly property of order `d` with constant `c`** for the families with the
property `P` and at least `n₀` members: if `A` has `n ≥ max (d + 1) n₀` members and at least
`α n.choose (d + 1)` of its `(d + 1)`-element subfamilies intersect, where `0 < α ≤ 1`, then some
subfamily with at least `c α n` members intersects. -/
def HasFractionalHellyConst {X : Type*} (P : (n : ℕ) → (Fin n → Set X) → Prop) (d n₀ : ℕ)
    (c : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Set X), P n A → d + 1 ≤ n → n₀ ≤ n → ∀ α : ℝ, 0 < α → α ≤ 1 →
    α * (n.choose (d + 1) : ℝ) ≤ intersectingCount A d →
    ∃ S : Finset (Fin n), (inter A S).Nonempty ∧ c * α * n ≤ S.card

/-- The intersections of a family of copies of members. -/
theorem inter_comp {X : Type*} {n n' : ℕ} (A : Fin n → Set X) (φ : Fin n' → Fin n)
    (S : Finset (Fin n')) : inter (A ∘ φ) S = inter A (S.image φ) := by
  classical
  ext x
  simp only [mem_inter, Function.comp_apply, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- **Copies of members.** A family of copies of members of a family whose low-order Betti numbers
are finite and at most `B` has the same property. -/
theorem LowBettiLE.comp {F : Type u} [Field F] {X : Type u} [TopologicalSpace X] {n n' d B : ℕ}
    {A : Fin n → Set X} (h : LowBettiLE F A d B) (φ : Fin n' → Fin n) :
    LowBettiLE F (A ∘ φ) d B := by
  classical
  refine ⟨fun S hS q hq => ?_, fun S hS q hq => ?_⟩
  · rw [inter_comp]
    exact h.1 _ (hS.image φ) q ((Nat.add_le_add_right card_image_le q).trans hq)
  · rw [bettiInter, inter_comp]
    exact h.2 _ (hS.image φ) q ((Nat.add_le_add_right card_image_le q).trans hq)

end TopComb.ShatterHelly
