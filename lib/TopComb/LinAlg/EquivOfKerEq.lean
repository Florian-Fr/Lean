module

public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Surjective linear maps with the same kernel

* `TopComb.equivOfKerEq`: two surjective linear maps on a module with the same kernel have
  isomorphic targets; `TopComb.equivOfKerEq_apply`: the isomorphism maps the image of an element
  under the first map to its image under the second map.
-/

@[expose] public section

namespace TopComb

variable {R Z V V' : Type*} [Ring R] [AddCommGroup Z] [Module R Z] [AddCommGroup V] [Module R V]
  [AddCommGroup V'] [Module R V']

/-- Two surjective linear maps with the same kernel have isomorphic targets. -/
noncomputable def equivOfKerEq (f : Z →ₗ[R] V) (g : Z →ₗ[R] V') (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : LinearMap.ker f = LinearMap.ker g) : V ≃ₗ[R] V' :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (g.quotKerEquivOfSurjective hg))

theorem equivOfKerEq_apply (f : Z →ₗ[R] V) (g : Z →ₗ[R] V') (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : LinearMap.ker f = LinearMap.ker g) (z : Z) :
    equivOfKerEq f g hf hg h (f z) = g z := by
  have h1 : (f.quotKerEquivOfSurjective hf).symm (f z) = Submodule.Quotient.mk z := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [equivOfKerEq, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1]
  rfl

end TopComb
