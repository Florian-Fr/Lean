module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Finitely supported probability laws

`FiniteProbability X` wraps a real standard simplex without inheriting its topology.
Its metric is constructed from transport costs in `MetricThickening.Wasserstein`.
-/

noncomputable section

open Finsupp Finset

namespace TopComb

/-- A probability law with finite support. -/
structure FiniteProbability (X : Type*) where
  toStdSimplex : Convexity.StdSimplex ℝ X

namespace FiniteProbability

variable {X Y Z : Type*}

/-- The masses of a finite probability law. -/
def weights (μ : FiniteProbability X) : X →₀ ℝ := μ.toStdSimplex.weights

@[ext] theorem ext {μ ν : FiniteProbability X} (h : μ.weights = ν.weights) : μ = ν := by
  cases μ with | mk μ =>
  cases ν with | mk ν =>
  congr 1
  exact Convexity.StdSimplex.ext h

@[simp] theorem nonneg (μ : FiniteProbability X) (x : X) : 0 ≤ μ.weights x :=
  μ.toStdSimplex.nonneg x

@[simp] theorem total (μ : FiniteProbability X) : μ.weights.sum (fun _ t => t) = 1 :=
  μ.toStdSimplex.total

theorem support_nonempty (μ : FiniteProbability X) : μ.weights.support.Nonempty :=
  μ.toStdSimplex.support_weights_nonempty

theorem weights_le_one (μ : FiniteProbability X) (x : X) : μ.weights x ≤ 1 :=
  μ.toStdSimplex.weights_apply_le_one x

/-- A point mass. -/
def dirac (x : X) : FiniteProbability X := ⟨Convexity.StdSimplex.single x⟩

@[simp] theorem weights_dirac (x : X) : (dirac x).weights = Finsupp.single x 1 := rfl

/-- The image of a finite probability law under an arbitrary function. -/
def map (f : X → Y) (μ : FiniteProbability X) : FiniteProbability Y :=
  ⟨μ.toStdSimplex.map f⟩

@[simp] theorem weights_map (f : X → Y) (μ : FiniteProbability X) :
    (map f μ).weights = μ.weights.mapDomain f := rfl

@[simp] theorem map_id (μ : FiniteProbability X) : map id μ = μ := by
  ext
  simp

theorem map_map (f : X → Y) (g : Y → Z) (μ : FiniteProbability X) :
    map g (map f μ) = map (g ∘ f) μ := by
  apply ext
  exact Finsupp.mapDomain_comp.symm

@[simp] theorem map_dirac (f : X → Y) (x : X) : map f (dirac x) = dirac (f x) := by
  ext
  simp

theorem map_injective {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro μ ν h
  apply ext
  exact Finsupp.mapDomain_injective hf (congrArg weights h)

/-- Integration of a real function against a finite law. -/
def linearExt (f : X → ℝ) (μ : FiniteProbability X) : ℝ :=
  μ.weights.sum fun x t => t * f x

@[simp] theorem linearExt_dirac (f : X → ℝ) (x : X) : linearExt f (dirac x) = f x := by
  simp [linearExt]

@[simp] theorem linearExt_const (c : ℝ) (μ : FiniteProbability X) :
    linearExt (fun _ => c) μ = c := by
  rw [linearExt, ← Finsupp.sum_mul, total, one_mul]

theorem linearExt_map (f : Y → ℝ) (g : X → Y) (μ : FiniteProbability X) :
    linearExt f (map g μ) = linearExt (f ∘ g) μ := by
  simp [linearExt, Finsupp.sum_mapDomain_index, add_mul]

theorem linearExt_add (f g : X → ℝ) (μ : FiniteProbability X) :
    linearExt (fun x => f x + g x) μ = linearExt f μ + linearExt g μ := by
  simp [linearExt, mul_add, Finsupp.sum_add]

theorem linearExt_sub (f g : X → ℝ) (μ : FiniteProbability X) :
    linearExt (fun x => f x - g x) μ = linearExt f μ - linearExt g μ := by
  simp [linearExt, mul_sub, Finsupp.sum_sub]

theorem linearExt_mono {f g : X → ℝ} (μ : FiniteProbability X)
    (h : ∀ x ∈ μ.weights.support, f x ≤ g x) : linearExt f μ ≤ linearExt g μ := by
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (μ.nonneg x)

end FiniteProbability
end TopComb
