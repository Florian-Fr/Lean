module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Adaptive continuous measurements

An adaptive measurement scheme of length `n` consists of a continuous first measurement and an
arbitrary assignment of a scheme of length `n - 1` to each possible first value. There is no
continuity, measurability, or other regularity requirement on this assignment. Evaluation returns
all measurement values, including the first, in their order.

This is the model in M. Ullrich, *A Borsuk-Ulam theorem for adaptive continuous measurements*,
arXiv:2610.33781, Section 1.
-/

namespace TopComb

universe u v

/-- An adaptive scheme of `n` real-valued continuous measurements on `X`. -/
def AdaptiveMeasurements (X : Type u) [TopologicalSpace X] : ℕ → Type u
  | 0 => PUnit
  | n + 1 => C(X, ℝ) × (ℝ → AdaptiveMeasurements X n)

namespace AdaptiveMeasurements

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The transcript of an adaptive measurement scheme. -/
def eval : {n : ℕ} → AdaptiveMeasurements X n → X → (Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | _ + 1, N, x => Fin.cons (N.1 x) (eval (N.2 (N.1 x)) x)

/-- Pull a scheme back along a continuous map, leaving every adaptive selection arbitrary. -/
def comap (f : C(Y, X)) : {n : ℕ} → AdaptiveMeasurements X n → AdaptiveMeasurements Y n
  | 0, _ => PUnit.unit
  | _ + 1, N => (N.1.comp f, fun y => comap f (N.2 y))

@[simp] theorem eval_comap (f : C(Y, X)) {n : ℕ} (N : AdaptiveMeasurements X n) (x : Y) :
    (N.comap f).eval x = N.eval (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [comap, eval, ContinuousMap.comp_apply, ih]

@[simp] theorem eval_succ_zero {n : ℕ} (N : AdaptiveMeasurements X (n + 1)) (x : X) :
    N.eval x 0 = N.1 x := rfl

@[simp] theorem eval_succ_succ {n : ℕ} (N : AdaptiveMeasurements X (n + 1)) (x : X)
    (i : Fin n) : N.eval x i.succ = (N.2 (N.1 x)).eval x i := rfl

/-- Equality of transcripts is equality of the first measurement and of the selected tail. -/
theorem eval_succ_eq_iff {n : ℕ} (N : AdaptiveMeasurements X (n + 1)) (x y : X) :
    N.eval x = N.eval y ↔ N.1 x = N.1 y ∧
      (N.2 (N.1 x)).eval x = (N.2 (N.1 x)).eval y := by
  constructor
  · intro h
    have h0 := congrFun h 0
    change N.1 x = N.1 y at h0
    refine ⟨h0, funext fun i => ?_⟩
    have hi := congrFun h i.succ
    simpa only [eval_succ_succ, ← h0] using hi
  · rintro ⟨h0, ht⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · simpa only [eval_succ_succ, ← h0] using congrFun ht j

/-- A scheme distinguishes the two points paired by an involution. -/
def Distinguishes {n : ℕ} (N : AdaptiveMeasurements X n) (τ : X → X) : Prop :=
  ∀ x, N.eval x ≠ N.eval (τ x)

end AdaptiveMeasurements
end TopComb
