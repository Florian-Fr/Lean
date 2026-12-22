module

public import NeuralCodes.Rabin
import Mathlib.GroupTheory.PushoutI

/-!
# Amalgamating the two permutation groups

On the distinguished copy of the free group, every gluing word acts by left
multiplication by a generator. This gives an embedding of the free group.
Precomposition with the involution exchanging the two families of generators
gives the other embedding used for the amalgamated product.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {A Y : Type}

private theorem lift_injective {I : Type} (g : I → Equiv.Perm Y) (j : FreeGroup I → Y)
    (hj : Function.Injective j) (h : ∀ l x, g l (j x) = j (FreeGroup.of l * x)) :
    Function.Injective (FreeGroup.lift g) := by
  have act (z x : FreeGroup I) : FreeGroup.lift g z (j x) = j (z * x) := by
    induction z generalizing x with
    | one => simp
    | of l => exact h l x
    | inv_of l ih =>
      apply (FreeGroup.lift g (FreeGroup.of l)).injective
      rw [map_inv, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, ih,
        mul_inv_cancel_left]
    | mul a b ha hb => rw [map_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]
  intro x y he
  apply hj
  simpa only [act, mul_one] using congrArg (fun p : Equiv.Perm Y => p (j 1)) he

/-- Both copies of the permutation group embed in a group identifying the specified
pairs of gluing words. -/
theorem amalgam (d : L A → ℕ) (v : B A → Equiv.Perm Y) (w : Equiv.Perm Y)
    (j : FreeGroup (L A) → Y) (hj : Function.Injective j)
    (h : ∀ l x, glue d v w l (j x) = j (FreeGroup.of l * x)) :
    ∃ (K : Type) (_ : Group K) (f : Bool → Equiv.Perm Y →* K),
      (∀ b, Function.Injective (f b)) ∧
        ∀ l, f false (glue d v w l) = f true (glue d v w (turn l)) := by
  let e := FreeGroup.lift (glue d v w)
  have he : Function.Injective e := lift_injective _ j hj h
  have ht : Function.Involutive (turn (A := A)) := fun l => by simp [turn]
  let φ : Bool → FreeGroup (L A) →* Equiv.Perm Y :=
    fun b => if b then e.comp (FreeGroup.map turn) else e
  have hφ (b : Bool) : Function.Injective (φ b) := by
    cases b
    · exact he
    exact he.comp (FreeGroup.map_injective ht.injective)
  refine ⟨Monoid.PushoutI φ, inferInstance, Monoid.PushoutI.of,
    Monoid.PushoutI.of_injective hφ, fun l => ?_⟩
  exact (Monoid.PushoutI.of_apply_eq_base φ false (FreeGroup.of l)).trans
    (Monoid.PushoutI.of_apply_eq_base φ true (FreeGroup.of l)).symm

end NeuralCodes.Rabin
