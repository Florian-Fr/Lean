module

public import TopComb.TransformationGroups.ProjectiveManifolds.TranslatedCharts
public import TauCeti.Geometry.Manifold.Instances.LensSpace
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# The smooth structure of lens spaces

T. tom Dieck, *Transformation Groups*, I(2.7). The lens space `L(m; ℓ₀, …, ℓₖ)`, the orbit space of
the action of `ℤ/m` on the unit sphere of `ℂᵏ⁺¹` by `a • (zⱼ) = (exp(2πi ℓⱼ a/m) zⱼ)`, is a
manifold of dimension `2 k + 1`, for which the projection from the sphere is a local diffeomorphism
(`TauCeti.LensSpace.instIsManifold`). This file proves that the structure is the only one with this
property, in every class `C^r`.

* `TopComb.isLocalDiffeomorph_lensSpace_mk`: the projection, in the class `C^r`.
* `TopComb.mem_maximalAtlas_lensSpace_iff`: the charts of the maximal atlas.
* `TopComb.maximalAtlas_lensSpace_unique`: uniqueness of the manifold structure.
-/

@[expose] public section

open Metric Module TauCeti

open scoped Manifold ContDiff

namespace TopComb

variable (m : ℕ) [NeZero m] {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ) {n : ℕ}
  [Fact (finrank ℝ (EuclideanSpace ℂ (Fin (k + 1))) = n + 1)]

/-- The projection from the unit sphere of `ℂᵏ⁺¹` to the lens space is a local diffeomorphism of
every class `C^r`. -/
theorem isLocalDiffeomorph_lensSpace_mk (r : ℕ∞ω) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) r (LensSpace.mk m ℓ) :=
  (LensSpace.isLocalDiffeomorph_mk m ℓ).of_le le_top

/-- The charts in the maximal atlas of a lens space are the charts `e` for which the composite of
the projection from the sphere with `e` is a local diffeomorphism where it is defined. -/
theorem mem_maximalAtlas_lensSpace_iff (r : ℕ∞ω)
    (e : OpenPartialHomeomorph (LensSpace m ℓ) (EuclideanSpace ℝ (Fin n))) :
    e ∈ IsManifold.maximalAtlas (𝓡 n) r (LensSpace m ℓ) ↔
      ∀ x : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1, LensSpace.mk m ℓ x ∈ e.source →
        IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) r (e ∘ LensSpace.mk m ℓ) x :=
  have : IsManifold (𝓡 n) r (LensSpace m ℓ) := .of_le le_top
  mem_maximalAtlas_iff_of_isLocalDiffeomorph (LensSpace.mk_surjective m ℓ)
    (isLocalDiffeomorph_lensSpace_mk m ℓ r) e

/-- **The smooth structure of a lens space is unique.** Every manifold structure `c` of class `C^r`
on the lens space, with charts in `ℝⁿ`, for which the projection from the sphere is a local
diffeomorphism of class `C^r` has the same maximal atlas as the structure in
`TauCeti.LensSpace.instIsManifold`. -/
theorem maximalAtlas_lensSpace_unique (r : ℕ∞ω) :
    let A := IsManifold.maximalAtlas (𝓡 n) r (LensSpace m ℓ)
    ∀ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) (LensSpace m ℓ),
      (letI := c; IsManifold (𝓡 n) r (LensSpace m ℓ)) →
      (letI := c; IsLocalDiffeomorph (𝓡 n) (𝓡 n) r (LensSpace.mk m ℓ)) →
      (letI := c; IsManifold.maximalAtlas (𝓡 n) r (LensSpace m ℓ)) = A :=
  have h : IsManifold (𝓡 n) r (LensSpace m ℓ) := .of_le le_top
  fun c h₁ h₂ => maximalAtlas_eq_of_isLocalDiffeomorph (LensSpace.mk_surjective m ℓ) c _ h₁ h h₂
    (isLocalDiffeomorph_lensSpace_mk m ℓ r)

end TopComb
