module

public import TopComb.Discontinuity.AngularSphere
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TopComb.Riemannian.Jung.Euclidean

@[expose] public section

/-!
# The spherical Jung bound in finite-dimensional inner product spaces

A set of unit vectors whose pairwise inner products exceed `-1 / dim E` has convex hull
disjoint from the origin. Equivalently, angular diameter strictly below the regular-simplex
angle prevents a convex combination from vanishing. This is the spherical Jung estimate used
in Theorems 3.3, 3.11, and 4.3 of arXiv:2511.07636.
-/

noncomputable section

namespace TopComb.Discontinuity

open Set Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The spherical Jung bound at the origin in an arbitrary finite-dimensional real inner
product space, including a subspace equipped with its induced inner product: the unit-norm case
of Jung's lemma `TopComb.Jung.exists_finrank_mul_inner_le_of_zero_mem_convexHull`. -/
theorem zero_notMem_convexHull_of_inner_finrank (hdim : 0 < Module.finrank ℝ E) {A : Set E}
    (unit : ∀ x ∈ A, ‖x‖ = 1)
    (pair : ∀ x ∈ A, ∀ y ∈ A, -1 / (Module.finrank ℝ E : ℝ) < inner ℝ x y) :
    0 ∉ convexHull ℝ A := by
  intro hzero
  obtain ⟨u, hu, v, hv, h⟩ := Jung.exists_finrank_mul_inner_le_of_zero_mem_convexHull unit hzero
  have hm : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  have hlt := (div_lt_iff₀ hm).mp (pair u hu v hv)
  nlinarith

/-- Angular separation below the regular-simplex angle excludes the origin from the convex
hull of the corresponding unit vectors. -/
theorem zero_notMem_convexHull_of_dist_lt (hdim : 0 < Module.finrank ℝ E)
    {A : Set (AngSphere E)}
    (pair : ∀ x ∈ A, ∀ y ∈ A,
      dist x y < Real.arccos (-1 / (Module.finrank ℝ E : ℝ))) :
    0 ∉ convexHull ℝ ((fun x : AngSphere E => (x : E)) '' A) := by
  apply zero_notMem_convexHull_of_inner_finrank hdim
  · rintro _ ⟨x, _, rfl⟩
    exact x.coe_norm
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := pair x hx y hy
    rw [AngSphere.dist_eq_arccos] at h
    exact lt_of_not_ge (fun hle => h.not_ge (Real.arccos_le_arccos hle))

/-- A common strict upper bound on angular diameters suffices for the spherical Jung bound. -/
theorem zero_notMem_convexHull_of_dist_le (hdim : 0 < Module.finrank ℝ E)
    {A : Set (AngSphere E)} {θ : ℝ}
    (hθ : θ < Real.arccos (-1 / (Module.finrank ℝ E : ℝ)))
    (pair : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ θ) :
    0 ∉ convexHull ℝ ((fun x : AngSphere E => (x : E)) '' A) :=
  zero_notMem_convexHull_of_dist_lt hdim fun x hx y hy => (pair x hx y hy).trans_lt hθ

end TopComb.Discontinuity
