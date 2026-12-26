module

public import TopComb.Index.Connectivity
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

@[expose] public section

/-!
# Involutions of contractible spaces and of `ℝⁿ`

A contractible space `X` with an involution `τ` receives equivariant maps from the spheres of all
dimensions (`ConnectedCover.coindex`). So the Borsuk–Ulam theorem gives:

* `Involution.exists_map_eq_of_contractible`: every continuous map from `X` to a finite-dimensional
  real vector space takes the same value at `x` and `τ x`, for some `x`;
* `Involution.exists_fixedPoint_of_injective`: if `X` has an injective continuous map to a
  finite-dimensional real vector space, then `τ` has a fixed point;
* `Involution.exists_fixedPoint`: every continuous involution of a finite-dimensional real vector
  space has a fixed point. This is a special case of a theorem of P. A. Smith.
-/

open Function

namespace TopComb.Involution

variable {X : Type*} [TopologicalSpace X] [ContractibleSpace X] {τ : X → X}
  {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- **Borsuk–Ulam for contractible spaces**: if `τ` is a continuous involution of a contractible
space `X`, then every continuous map from `X` to a finite-dimensional real vector space takes the
same value at `x` and `τ x`, for some `x`. -/
theorem exists_map_eq_of_contractible (hτ : Continuous τ) (hi : Involutive τ) {f : X → E}
    (hf : Continuous f) : ∃ x, f (τ x) = f x := by
  have hc : ConnectedCover.ConnectedBelow X (Module.finrank ℝ E) :=
    ⟨inferInstance, fun n _ _ x => HomotopyGroup.subsingleton_of_contractibleSpace⟩
  obtain ⟨x, hx⟩ := (ConnectedCover.coindex (τ := ⟨τ, hτ⟩) hi hc).exists_eq
    (f := fun x => (toEuclidean (f x)).ofLp) (by fun_prop)
  exact ⟨x, (toEuclidean.injective (WithLp.ofLp_injective 2 hx)).symm⟩

/-- A continuous involution of a contractible space that has an injective continuous map to a
finite-dimensional real vector space has a fixed point. -/
theorem exists_fixedPoint_of_injective (hτ : Continuous τ) (hi : Involutive τ) {f : X → E}
    (hf : Continuous f) (hinj : Injective f) : ∃ x, τ x = x :=
  (exists_map_eq_of_contractible hτ hi hf).imp fun _ h => hinj h

/-- **Every continuous involution of a finite-dimensional real vector space has a fixed point**, a
special case of a theorem of P. A. Smith, *Fixed-point theorems for periodic transformations*
(1941). -/
theorem exists_fixedPoint {τ : E → E} (hτ : Continuous τ) (hi : Involutive τ) : ∃ x, τ x = x :=
  exists_fixedPoint_of_injective hτ hi continuous_id injective_id

end TopComb.Involution
