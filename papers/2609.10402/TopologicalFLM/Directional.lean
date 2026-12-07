module

public import TauCeti.Analysis.Calculus.Morse.Index
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Calculus for the FLM potential

A directional jet records two derivatives in a single direction, with the
second given by the actual Fréchet Hessian. All rules include local C²
regularity, so totalization of the derivative has no effect.
-/

noncomputable section
open TauCeti Finset
namespace TopologicalFLM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Jet (x v : E) (f : E → ℝ) (a b : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  first : fderiv ℝ f x v = a
  second : fderiv ℝ (fderiv ℝ f) x v v = b

namespace Jet
variable {x v : E} {f g : E → ℝ} {a b c d : ℝ}

theorem diff (h : Jet x v f a b) : DifferentiableAt ℝ f x :=
  h.smooth.differentiableAt (by norm_num)

theorem const (k : ℝ) : Jet x v (fun _ => k) 0 0 := by
  exact ⟨contDiffAt_const, by simp, by simp⟩

theorem linear (l : E →L[ℝ] ℝ) : Jet x v l (l v) 0 := by
  refine ⟨l.contDiff.contDiffAt, by simp, ?_⟩
  have he : fderiv ℝ (l : E → ℝ) = fun _ => l := funext fun _ => l.fderiv
  rw [he]
  simp

theorem add (h : Jet x v f a b) (k : Jet x v g c d) :
    Jet x v (fun y => f y + g y) (a+c) (b+d) := by
  refine ⟨h.smooth.add k.smooth, ?_, ?_⟩
  · rw [fderiv_fun_add h.diff k.diff, add_apply, h.first, k.first]
  · change fderiv ℝ (fderiv ℝ (f+g)) x v v = _
    rw [← hessianQuadraticForm_apply]
    rw [hessianQuadraticForm_add h.smooth k.smooth, add_apply, hessianQuadraticForm_apply,
      hessianQuadraticForm_apply, h.second, k.second]

theorem mul (h : Jet x v f a b) (k : Jet x v g c d) :
    Jet x v (fun y => f y * g y) (f x*c + g x*a) (f x*d + g x*b + 2*a*c) := by
  refine ⟨h.smooth.mul k.smooth, ?_, ?_⟩
  · rw [fderiv_fun_mul h.diff k.diff]
    simp [h.first, k.first]
  · change fderiv ℝ (fderiv ℝ (f*g)) x v v = _
    rw [fderiv_fderiv_mul_apply h.smooth k.smooth, h.first, h.second, k.first, k.second]
    ring

theorem scale (h : Jet x v f a b) (r : ℝ) :
    Jet x v (fun y => r * f y) (r*a) (r*b) := by
  simpa using (const r).mul h

theorem affine (r : ℝ) (l : E →L[ℝ] ℝ) : Jet x v (fun y => r + l y) (l v) 0 := by
  simpa using (const r).add (linear (x := x) (v := v) l)

theorem exp (h : Jet x v f a b) :
    Jet x v (fun y => Real.exp (f y)) (Real.exp (f x) * a) (Real.exp (f x) * (a^2+b)) := by
  refine ⟨h.smooth.exp, ?_, ?_⟩
  · rw [fderiv_exp h.diff]
    simp [h.first]
  · change fderiv ℝ (fderiv ℝ (Real.exp ∘ f)) x v v = _
    rw [fderiv_fderiv_scalar_comp_apply (by fun_prop) h.smooth, h.first, h.second]
    rw [show iteratedDeriv 2 Real.exp = Real.exp by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]]
    rw [Real.deriv_exp]
    simp only [smul_eq_mul]
    ring

theorem log (h : Jet x v f a b) (hn : f x ≠ 0) :
    Jet x v (fun y => Real.log (f y)) (a / f x) (b / f x - (a / f x)^2) := by
  refine ⟨h.smooth.log hn, ?_, ?_⟩
  · rw [fderiv.log h.diff hn]
    simp [h.first, div_eq_mul_inv, mul_comm]
  · change fderiv ℝ (fderiv ℝ (Real.log ∘ f)) x v v = _
    rw [fderiv_fderiv_scalar_comp_apply (φ := Real.log) (contDiffAt_id.log hn) h.smooth, h.first, h.second]
    rw [show iteratedDeriv 2 Real.log (f x) = -((f x)^2)⁻¹ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', deriv_inv]]
    rw [Real.deriv_log]
    simp only [smul_eq_mul, div_eq_mul_inv, ← inv_pow]
    ring

theorem mul_log (h : Jet x v f a 0) (hn : f x ≠ 0) :
    Jet x v (fun y => f y * Real.log (f y)) ((Real.log (f x) + 1)*a) (a^2 / f x) := by
  convert h.mul (h.log hn) using 1 <;> field_simp <;> ring

theorem sum {ι : Type*} {F : ι → E → ℝ} {A B : ι → ℝ}
    (h : ∀ i, Jet x v (F i) (A i) (B i)) (s : Finset ι) :
    Jet x v (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (x := x) (v := v) 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end Jet
end TopologicalFLM
