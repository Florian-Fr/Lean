module

public import TopComb.LensSpace.WeightSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
import TopComb.LensSpace.SphereIndex
import TopComb.Index.GIndexExtension
import TopComb.Homotopy.Sphere

/-!
# Zeros of equivariant maps to representations of `ℤ/m`

Let `ℤ/m` act on `ℂⁿ`, `n = k + 1`, with weights `ℓ₁, …, ℓₙ`, and let `Y` be a `(2n-1)`-connected
space with an action of `ℤ/m`. If `ℓ₁ ⋯ ℓₙ ≠ 0` in `ℤ/m`, every equivariant map `Y → ℂⁿ` has a zero
(`TopComb.WeightSphere.exists_eq_zero`).

The product `ℓ₁ ⋯ ℓₙ` is the coefficient of the Euler class of the representation, but the proof
uses degrees: a map without zeros gives a `ℤ/m`-map `Y → S(ℓ₁, …, ℓₙ)`. Compose it with a `ℤ/m`-map
from the free sphere `S(1, …, 1)`, of dimension `2n - 1`, to `Y`. The composite is null-homotopic,
since `Y` is `(2n-1)`-connected, but its degree is `ℓ₁ ⋯ ℓₙ` in `ℤ/m`
(`TopComb.WeightSphere.degree_eq_prod`).
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti Set

namespace TopComb.WeightSphere

variable {m k : ℕ} {ℓ : Fin (k + 1) → ZMod m}

/-- A null-homotopic map `S(1, …, 1) → S(ℓ₁, …, ℓₙ)` has degree zero. -/
theorem degree_eq_zero_of_nullhomotopic
    {f : C(LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ), WeightSphere m ℓ)} (hf : f.Nullhomotopic) :
    degree f = 0 := by
  obtain ⟨y', hy⟩ := hf
  let y := toSphere ℓ y'
  let c : C(sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1,
    sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) := ContinuousMap.const _ y
  have h1 : degree f = c.sphereDegree :=
    ContinuousMap.Homotopic.sphereDegree_eq (E := EuclideanSpace ℂ (Fin (k + 1))) hy
  rw [h1]
  by_contra hc
  obtain ⟨x, hx⟩ := ContinuousMap.surjective_of_sphereDegree_ne_zero hc (-y)
  exact ne_neg_of_mem_unit_sphere ℝ y hx

variable [NeZero m] {Y : Type*} [TopologicalSpace Y] [MulAction (Multiplicative (ZMod m)) Y]
  [ContinuousConstSMul (Multiplicative (ZMod m)) Y]

/-- **Zeros of equivariant maps to representations of `ℤ/m`.** Let `Y` be a `(2n-1)`-connected
space with an action of `ℤ/m`, and let `ℓ₁, …, ℓₙ ∈ ℤ/m` with `ℓ₁ ⋯ ℓₙ ≠ 0`. Then every continuous
map `φ : Y → ℂⁿ` with `φ (a • y)ᵢ = ζ^{ℓᵢ a} φ(y)ᵢ`, `ζ = exp(2πi/m)`, has a zero. Here
`n = k + 1`. -/
theorem exists_eq_zero (hY : TopologicalSpace.IsConnBelow (2 * k + 2) Y) (hℓ : ∏ i, ℓ i ≠ 0)
    {φ : Y → EuclideanSpace ℂ (Fin (k + 1))} (hc : Continuous φ)
    (he : ∀ (a : Multiplicative (ZMod m)) y i,
      φ (a • y) i = ZMod.toCircle (ℓ i * a.toAdd) * φ y i) : ∃ y, φ y = 0 := by
  by_contra! h0
  have hm : 1 < m := by
    have hm0 := NeZero.ne m
    by_contra hm
    obtain rfl : m = 1 := by omega
    exact hℓ (Subsingleton.elim _ _)
  have : Fact (1 < m) := ⟨hm⟩
  -- the map to the sphere
  have hn (y : Y) : ‖((‖φ y‖⁻¹ : ℝ) : ℂ) • φ y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 y))]
  have hφn (a : Multiplicative (ZMod m)) (y : Y) : ‖φ (a • y)‖ = ‖φ y‖ := by
    rw [← norm_rep (ℓ := ℓ) a (φ y)]
    exact congrArg _ (PiLp.ext fun i ↦ (he a y i).trans (rep_apply a _ i).symm)
  let g : C(Y, WeightSphere m ℓ) := ⟨fun y ↦ ofCoord _ (hn y), by
    refine (toSphere ℓ).isInducing.continuous_iff.2 (continuous_induced_rng.2 ?_)
    exact (Complex.continuous_ofReal.comp
      (hc.norm.inv₀ fun y ↦ norm_ne_zero_iff.2 (h0 y))).smul hc⟩
  have hg (a : Multiplicative (ZMod m)) (y : Y) : g (a • y) = a • g y := ext_coord fun i ↦ by
    rw [coord_smul]
    change ((‖φ (a • y)‖⁻¹ : ℝ) : ℂ) * φ (a • y) i =
      ZMod.toCircle (ℓ i * a.toAdd) * (((‖φ y‖⁻¹ : ℝ) : ℂ) * φ y i)
    rw [hφn, he]
    ring
  -- the map from the free sphere
  let y₀ : LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ) :=
    (LensSphere.toSphere _).symm (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.some
  have : Nonempty (LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ)) := ⟨y₀⟩
  obtain ⟨j, hj, ⟨u⟩⟩ := GIndex.exists_map_of_gIndex_le (n := 2 * k + 1)
    (LensSphere.gIndex_eq (m := m) (1 : Fin (k + 1) → (ZMod m)ˣ)).le
  obtain ⟨v⟩ := GIndex.nonempty_equivariantMap_of_isConnBelow (Y := Y)
    (GIndex.E (Multiplicative (ZMod m)) j) (GIndex.isFreeAction_E _ j)
    (GIndex.dimension_E_le _ j) (hY.mono (by omega))
  let w : C(LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ), Y) :=
    v.toContinuousMap.comp u.toContinuousMap
  have hw : w.Nullhomotopic := by
    refine nullhomotopic_of_subsingleton_homotopyGroup (E := EuclideanSpace ℂ (Fin (k + 1)))
      (n := 2 * k + 1) ?_ w fun y ↦ hY.2 y _ (by omega)
    rw [finrank_real_euclideanSpace_complex]
    ring
  let F : GMap (Multiplicative (ZMod m)) (LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ))
      (WeightSphere m ℓ) := ⟨g.comp w, fun a x ↦ by
    change g (v.toContinuousMap (u.toContinuousMap (a • x))) = a • g (w x)
    rw [u.map_smul', v.map_smul', hg]
    rfl⟩
  apply hℓ
  rw [← degree_eq_prod F, degree_eq_zero_of_nullhomotopic (hw.comp_right g), Int.cast_zero]

end TopComb.WeightSphere
