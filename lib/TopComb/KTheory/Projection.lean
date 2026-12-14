module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

/-!
# Continuous families of projections

Topological K-theory of a compact Hausdorff space `X` is built here from continuous families of
orthogonal projections `P : X → M_N(ℂ)` (`P x * P x = P x`, `(P x)ᴴ = P x`); the range of `P x`
is the fibre of a complex vector bundle over `X`, and every complex vector bundle over a compact
Hausdorff space arises this way.

* `TopComb.KTheory.Mat N`: the algebra `M_N(ℂ)` of complex `N × N` matrices;
* `TopComb.KTheory.Proj X N`: continuous families of orthogonal projections on `X`;
* `TopComb.KTheory.Proj.Homotopic`: homotopy through continuous families of projections.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

/-- The algebra `M_N(ℂ)` of complex `N × N` matrices. -/
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-- A continuous family of orthogonal projections `P : X → M_N(ℂ)`. -/
structure Proj (X : Type*) [TopologicalSpace X] (N : ℕ) where
  /-- The family of matrices. -/
  toFun : C(X, Mat N)
  mul_self : ∀ x, toFun x * toFun x = toFun x
  conjTranspose_eq : ∀ x, (toFun x)ᴴ = toFun x

namespace Proj

variable {X : Type*} [TopologicalSpace X] {N : ℕ}

instance : CoeFun (Proj X N) fun _ => X → Mat N := ⟨fun P => P.toFun⟩

@[ext]
theorem ext {P Q : Proj X N} (h : ∀ x, P x = Q x) : P = Q := by
  cases P; cases Q; congr; ext1 x; exact h x

theorem continuous (P : Proj X N) : Continuous fun x => P x := P.toFun.continuous

/-- The zero projection. -/
def zero (X : Type*) [TopologicalSpace X] (N : ℕ) : Proj X N :=
  ⟨ContinuousMap.const X 0, fun _ => by simp, fun _ => by simp⟩

/-- The identity projection, the trivial bundle of rank `N`. -/
def one (X : Type*) [TopologicalSpace X] (N : ℕ) : Proj X N :=
  ⟨ContinuousMap.const X 1, fun _ => by simp, fun _ => by simp⟩

/-- Restriction (pullback) of a family of projections along a continuous map. -/
def comp {Y : Type*} [TopologicalSpace Y] (P : Proj X N) (f : C(Y, X)) : Proj Y N :=
  ⟨P.toFun.comp f, fun y => P.mul_self (f y), fun y => P.conjTranspose_eq (f y)⟩

@[simp]
theorem comp_apply {Y : Type*} [TopologicalSpace Y] (P : Proj X N) (f : C(Y, X)) (y : Y) :
    P.comp f y = P (f y) := rfl

/-- Two families of projections are homotopic if they are joined by a continuous family of
projections on `[0, 1] × X`. -/
def Homotopic (P Q : Proj X N) : Prop :=
  ∃ H : Proj (unitInterval × X) N, (∀ x, H (0, x) = P x) ∧ ∀ x, H (1, x) = Q x

end Proj

end TopComb.KTheory
