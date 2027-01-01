module

public import TopComb.SquareBraids.Projection
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The reduced group in the height-two computation

The canonical projection to (23) and (24) is an isomorphism.
Composing its inverse with the change of free generators gives
the right-angled presentation of the reduced group.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

variable {p n : ℕ}

theorem closure (hp : p ≤ n) (hn : n+5 ≤ 2*p) :
    Subgroup.normalClosure (rawWords (n-p) (n-1)) =
    Subgroup.normalClosure (reducedWords p n) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    exact PresentedGroup.mk_eq_one_iff.mp ((test (PresentedGroup.mk _) hp hn).mp
      (fun _ h => PresentedGroup.one_of_mem h) x hx)
  apply Subgroup.normalClosure_le_normal
  intro x hx
  exact PresentedGroup.mk_eq_one_iff.mp ((test (PresentedGroup.mk _) hp hn).mpr
    (fun _ h => PresentedGroup.one_of_mem h) x hx)

/-- Proposition 7.2 at the level of the reduced presentation in §6. -/
def projection (hp : p ≤ n) (hn : n+5 ≤ 2*p) :
    Gens (n-p) (n-1) ≃* PresentedGroup (reducedWords p n) :=
  QuotientGroup.quotientMulEquivOfEq (closure hp hn)

theorem projection_apply (hp : p ≤ n) (hn : n+5 ≤ 2*p) (j : Index (n-1)) :
    projection hp hn (PresentedGroup.of j) = PresentedGroup.of j := rfl

/-- Theorem 1.5 in the reduced-presentation model, p ≤ n ≤ 2p−5. -/
def reduced (hp : p ≤ n) (hn : n+5 ≤ 2*p) :
    PresentedGroup (reducedWords p n) ≃* RightAngled (n-1) :=
  (projection hp hn).symm.trans (presentation p n)

theorem reduced_apply (hp : p ≤ n) (hn : n+5 ≤ 2*p) (j : Index (n-1)) :
    reduced hp hn (PresentedGroup.of j) = encode (n-p) (right (n-1)) j.val :=
  presentation_apply p n j

end TopComb.SquareBraids
