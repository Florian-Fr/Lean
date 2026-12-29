module

public import SymRestr.Lib.SignedCount.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Nondegenerate zeros of torus-equivariant maps and their signs

Let the torus `Tᴶ = (S¹)ᴶ` act on `(ℂⁿ)ᴶ` by `(t z)_j = t_j z_j`, and let `S ⊂ (ℂⁿ)ᴶ` be the product
of the unit spheres. We consider maps `F : (ℂⁿ)ᴶ → ℂ^ι` which are differentiable (over `ℝ`) at the
points of `S` and satisfy `F_l (t z) = t^{w_l} F_l (z)` for `z ∈ S`, with weights `w_l ∈ ℤᴶ`. Only
the restriction of `F` to `S` matters.

* `SymRestr.unitSpheres`: the set `S`;
* `SymRestr.IsTorusEquivariant w F`: equivariance on `S`;
* `SymRestr.zeroMap F z`: the real linear map `v ↦ (DF(z) v, (⟨z_j, v_j⟩)_j)` from `(ℂⁿ)ᴶ` to
  `ℂ^ι × ℂᴶ`;
* `SymRestr.IsNondegenerateZero F z`: `F z = 0`, and this map is bijective;
* `SymRestr.zeroSign F z`: its orientation sign, with respect to the complex orientations;
* `SymRestr.IsZeroTransversal F R`: the finite set `R` contains exactly one point of every orbit of
  zeros of `F` in `S`.

The main theorem on these notions is `SymRestr.sum_zeroSign_eq_coeff`.
-/

@[expose] public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace SymRestr

variable {J ι : Type*} {n : ℕ}

/-- The product of the unit spheres in `(ℂⁿ)ᴶ`. -/
def unitSpheres (J : Type*) (n : ℕ) : Set (J → EuclideanSpace ℂ (Fin n)) := {z | ∀ j, ‖z j‖ = 1}

/-- `F_l (t z) = t^{w_l} F_l (z)` for `t` in the torus `(S¹)ᴶ` and `z` in the product of the unit
spheres. -/
def IsTorusEquivariant [Fintype J] (w : ι → J → ℤ) (F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ) :
    Prop :=
  ∀ (t : J → Circle), ∀ z ∈ unitSpheres J n, ∀ l, F (t • z) l = (∏ j, (t j : ℂ) ^ w l j) * F z l

/-- The complex linear map `v ↦ (⟨a_j, v_j⟩)_j` from `(ℂⁿ)ᴶ` to `ℂᴶ`. -/
def radialMap (a : J → EuclideanSpace ℂ (Fin n)) : (J → EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] (J → ℂ) :=
  LinearMap.pi fun j ↦ (innerₛₗ ℂ (a j)) ∘ₗ LinearMap.proj j

@[simp] theorem radialMap_apply (a v : J → EuclideanSpace ℂ (Fin n)) (j : J) :
    radialMap a v j = ⟪a j, v j⟫_ℂ := rfl

/-- The real linear map `v ↦ (DF(z) v, (⟨z_j, v_j⟩)_j)` from `(ℂⁿ)ᴶ` to `ℂ^ι × ℂᴶ`. -/
def zeroMap (F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ) (z : J → EuclideanSpace ℂ (Fin n)) :
    (J → EuclideanSpace ℂ (Fin n)) →ₗ[ℝ] (ι → ℂ) × (J → ℂ) :=
  (fderiv ℝ F z).toLinearMap.prod ((radialMap z).restrictScalars ℝ)

/-- A zero `z` of `F` is **nondegenerate** if the map `v ↦ (DF(z) v, (⟨z_j, v_j⟩)_j)` is bijective,
that is, if `DF(z)` is bijective on the space of all `v` with `⟨z_j, v_j⟩ = 0` for all `j`. -/
def IsNondegenerateZero (F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ)
    (z : J → EuclideanSpace ℂ (Fin n)) : Prop :=
  F z = 0 ∧ Function.Bijective (zeroMap F z)

/-- The **sign of a zero** `z` of `F`: the sign of the determinant of the real linear map
`v ↦ (DF(z) v, (⟨z_j, v_j⟩)_j)` with respect to the complex orientations of `(ℂⁿ)ᴶ` and
`ℂ^ι × ℂᴶ`. -/
def zeroSign (F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ) (z : J → EuclideanSpace ℂ (Fin n)) : ℤ :=
  orientSign (zeroMap F z)

/-- The finite set `R` contains exactly one point of every torus orbit of zeros of `F` in the
product of the unit spheres. -/
structure IsZeroTransversal (F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ)
    (R : Finset (J → EuclideanSpace ℂ (Fin n))) : Prop where
  mem_unitSpheres : ∀ z ∈ R, z ∈ unitSpheres J n
  apply_eq_zero : ∀ z ∈ R, F z = 0
  exists_smul_mem : ∀ z ∈ unitSpheres J n, F z = 0 → ∃ t : J → Circle, t • z ∈ R
  smul_eq_self : ∀ z ∈ R, ∀ t : J → Circle, t • z ∈ R → t • z = z

/-- Computation of the map `SymRestr.zeroMap` from a derivative of `F`. -/
theorem zeroMap_eq {F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ}
    {A : (J → EuclideanSpace ℂ (Fin n)) →L[ℝ] (ι → ℂ)} {z : J → EuclideanSpace ℂ (Fin n)}
    (h : HasFDerivAt F A z) :
    zeroMap F z = A.toLinearMap.prod ((radialMap z).restrictScalars ℝ) := by
  rw [zeroMap, h.fderiv]

theorem finrank_source [Fintype J] [Fintype ι] (h : 1 ≤ n)
    (hcard : Fintype.card ι = Fintype.card J * (n - 1)) :
    finrank ℂ (J → EuclideanSpace ℂ (Fin n)) = finrank ℂ ((ι → ℂ) × (J → ℂ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [finrank_pi_fintype, finrank_euclideanSpace_fin, finrank_prod, finrank_self,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard, Nat.add_sub_cancel_left]
  ring

end SymRestr
