module

public import TopComb.ConfigurationCells.Charts
public import TopComb.Cohomology.Projective.Detection
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The sign class of the configurations in the plane

For `n` distinct points of the plane, regarded as complex numbers, the Vandermonde determinant is
not zero, and a permutation of the points multiplies it by its sign. Its direction is a map from
`F(ℝ², n)/𝔖_n` to `ℝP¹`.

* `signMap`: this map `F(ℝ², n)/𝔖_n → ℝP¹`;
* `pull_signMap`: if `γ : ℝP¹ → F(ℝ², n)/𝔖_n` is covered by `Γ : S¹ → F(ℝ², n)` with
  `Γ (-u) = Γ u ∘ σ` for an odd permutation `σ`, then the class `γ^* (signMap^* w₁)` is the class of
  the antipodal cover of `ℝP¹`, which is not zero.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Topology Metric
open TopComb.Height (F R H)
open TopComb.Height.DoubleCover
open TopComb.Geometry (Vec Conf UnorderedEuclidean antipodal_principal antipodalClass)
open TopComb.Examples (Sphere RP projection)

variable {N : ℕ}

/-- The Vandermonde determinant of points of the plane, regarded as complex numbers. -/
def vandermonde (x : Tuple 2 N) : ℂ :=
  (Matrix.vandermonde fun i ↦ Complex.orthonormalBasisOneI.repr.symm (x i)).det

theorem continuous_vandermonde : Continuous (vandermonde (N := N)) := by
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp only [Matrix.vandermonde_apply]
  fun_prop

theorem vandermonde_ne_zero {x : Tuple 2 N} (hx : Function.Injective x) : vandermonde x ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr
    (Complex.orthonormalBasisOneI.repr.symm.injective.comp hx)

theorem vandermonde_comp (x : Tuple 2 N) (σ : Equiv.Perm (Fin (N + 1))) :
    vandermonde (x ∘ σ) = Equiv.Perm.sign σ * vandermonde x :=
  Matrix.det_permute σ (Matrix.vandermonde fun i ↦ Complex.orthonormalBasisOneI.repr.symm (x i))

/-- The direction of the Vandermonde determinant. -/
def direction (N : ℕ) : C(Conf 2 (N + 1), Sphere 1) :=
  ⟨fun x ↦ ⟨Complex.orthonormalBasisOneI.repr (‖vandermonde x.1‖⁻¹ • vandermonde x.1), by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (vandermonde_ne_zero x.2))]⟩, by
    have h : Continuous fun x : Conf 2 (N + 1) ↦ vandermonde x.1 :=
      continuous_vandermonde.comp continuous_subtype_val
    exact (Complex.orthonormalBasisOneI.repr.continuous.comp ((h.norm.inv₀ fun x ↦
      norm_ne_zero_iff.mpr (vandermonde_ne_zero x.2)).smul h)).subtype_mk _⟩

theorem direction_comp {x y : Conf 2 (N + 1)} {σ : Equiv.Perm (Fin (N + 1))} (h : x.1 = y.1 ∘ σ) :
    direction N x = if Equiv.Perm.sign σ = 1 then direction N y else -direction N y := by
  have hv : vandermonde x.1 = Equiv.Perm.sign σ * vandermonde y.1 := h ▸ vandermonde_comp y.1 σ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · exact Subtype.ext (by simp [direction, hv, hs])
  · exact Subtype.ext (by simp [direction, hv, hs])

theorem factorsThrough_direction (N : ℕ) :
    Function.FactorsThrough ((projection 1).comp (direction N)) (proj 2 N) := by
  intro x y h
  obtain ⟨σ, hσ⟩ := proj_eq_iff.mp h
  change projection 1 (direction N x) = projection 1 (direction N y)
  rw [direction_comp hσ]
  split_ifs
  · rfl
  · exact TauCeti.RealProjectiveSpace.mk_neg 1 _

theorem isQuotientMap_proj (d N : ℕ) : IsQuotientMap (proj d N) :=
  (Geometry.configuration_cover d (N + 1)).toIsQuotientMap

/-- The map from sets of points of the plane to `ℝP¹` given by the direction of the Vandermonde
determinant. -/
def signMap (N : ℕ) : C(UnorderedEuclidean 2 (N + 1), RP 1) :=
  (isQuotientMap_proj 2 N).lift ((projection 1).comp (direction N)) (factorsThrough_direction N)

theorem signMap_proj (x : Conf 2 (N + 1)) :
    signMap N (proj 2 N x) = projection 1 (direction N x) :=
  DFunLike.congr_fun ((isQuotientMap_proj 2 N).lift_comp _ (factorsThrough_direction N)) x

theorem antipodalClass_ne_zero : antipodalClass 1 ≠ 0 :=
  (Geometry.antipodal_power_iff 1 0).mpr one_pos

/-- The pull-back of the class of `signMap` along a loop that is covered by an odd permutation. -/
theorem pull_signMap (Γ : C(Sphere 1, Conf 2 (N + 1))) (γ : C(RP 1, UnorderedEuclidean 2 (N + 1)))
    (h : ∀ u, proj 2 N (Γ u) = γ (projection 1 u)) {σ : Equiv.Perm (Fin (N + 1))}
    (hσ : Equiv.Perm.sign σ = -1) (hΓ : ∀ u, (Γ (-u)).1 = (Γ u).1 ∘ σ) :
    Postnikov.pull ((signMap N).comp γ) R 1 (antipodalClass 1) = antipodalClass 1 := by
  refine w₁_natural (antipodal_principal 1) (antipodal_principal 1) ((direction N).comp Γ)
    ((signMap N).comp γ) (fun u ↦ ?_) fun u ↦ ?_
  · change projection 1 (direction N (Γ u)) = signMap N (γ (projection 1 u))
    rw [← h, signMap_proj]
  · have h₁ := direction_comp (hΓ u)
    rw [ite_eq_right (by rw [hσ]; decide)] at h₁
    simpa using h₁

end TopComb.ConfigurationCells
