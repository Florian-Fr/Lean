module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Moore–Penrose inverse of a linear map

For finite-dimensional real inner product spaces the orthogonal complement of the kernel
maps bijectively to the range. The inverse of this restriction, extended by zero on the
orthogonal complement of the range, satisfies the four equations of §2.1 of
arXiv:2511.10749. The two associated projections also give uniqueness.
-/

@[expose] public section

noncomputable section

open LinearMap

namespace TopComb.SimplicialResistance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The four Moore–Penrose equations in §2.1 of arXiv:2511.10749. -/
structure IsMoorePenrose [FiniteDimensional ℝ F] (d : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E) : Prop where
  left : d ∘ₗ g ∘ₗ d = d
  right : g ∘ₗ d ∘ₗ g = g
  range_symm : (d ∘ₗ g).adjoint = d ∘ₗ g
  source_symm : (g ∘ₗ d).adjoint = g ∘ₗ d

variable (d : E →ₗ[ℝ] F)

/-- Project onto the range and invert the restriction of `d` to `(ker d)ᗮ`. -/
def pseudoInverse : F →ₗ[ℝ] E :=
  (ker d)ᗮ.subtype ∘ₗ
    (d.kerComplementEquivRange (ker d).isCompl_orthogonal.symm).symm.toLinearMap ∘ₗ
    (range d).orthogonalProjectionOnto.toLinearMap

theorem pseudoInverse_mem (y : F) : pseudoInverse d y ∈ (ker d)ᗮ :=
  Submodule.coe_mem _

/-- The product `d d⁺` is orthogonal projection onto the image of `d`. -/
theorem comp_pseudoInverse : d ∘ₗ pseudoInverse d = (range d).starProjection.toLinearMap := by
  ext y
  let e := d.kerComplementEquivRange (ker d).isCompl_orthogonal.symm
  exact congrArg Subtype.val (e.apply_symm_apply ((range d).orthogonalProjectionOnto y))

theorem apply_pseudoInverse_of_mem {y : F} (hy : y ∈ range d) : d (pseudoInverse d y) = y := by
  change (d ∘ₗ pseudoInverse d) y = y
  rw [comp_pseudoInverse]
  exact Submodule.starProjection_eq_self_iff.mpr hy

/-- The product `d⁺ d` is orthogonal projection onto the orthogonal complement of the kernel. -/
theorem pseudoInverse_comp : pseudoInverse d ∘ₗ d = (ker d)ᗮ.starProjection.toLinearMap := by
  ext x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal (pseudoInverse_mem d (d x))
  rw [Submodule.orthogonal_orthogonal, mem_ker, map_sub,
    apply_pseudoInverse_of_mem d (mem_range_self d x), sub_self]

variable [FiniteDimensional ℝ F]

/-- The construction satisfies the defining equations of the Moore–Penrose inverse,
§2.1 of arXiv:2511.10749. -/
theorem isMoorePenrose_pseudoInverse : IsMoorePenrose d (pseudoInverse d) where
  left := by
    ext x
    exact apply_pseudoInverse_of_mem d (mem_range_self d x)
  right := by
    ext y
    change (pseudoInverse d ∘ₗ d) (pseudoInverse d y) = _
    rw [pseudoInverse_comp]
    exact Submodule.starProjection_eq_self_iff.mpr (pseudoInverse_mem d y)
  range_symm := by
    rw [comp_pseudoInverse]
    exact (range d).starProjection_isSymmetric.adjoint_eq
  source_symm := by
    rw [pseudoInverse_comp]
    exact (ker d)ᗮ.starProjection_isSymmetric.adjoint_eq

namespace IsMoorePenrose

variable {d} {g : F →ₗ[ℝ] E} (h : IsMoorePenrose d g)

include h

theorem comp_eq : d ∘ₗ g = (range d).starProjection.toLinearMap := by
  ext y
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mem_range_self d (g y))
  rintro _ ⟨x, rfl⟩
  have hs := (eq_adjoint_iff _ _).mp h.range_symm.symm
  have he : (d ∘ₗ g) (d x) = d x := LinearMap.congr_fun h.left x
  rw [inner_sub_left, show d (g y) = (d ∘ₗ g) y from rfl, hs, he, sub_self]

theorem eq_comp : g ∘ₗ d = (ker d)ᗮ.starProjection.toLinearMap := by
  ext x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · intro y hy
    have hs := (eq_adjoint_iff _ _).mp h.source_symm.symm
    rw [← hs, comp_apply, mem_ker.mp hy, map_zero, inner_zero_left]
  · rw [Submodule.orthogonal_orthogonal, mem_ker, map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun h.left x).symm

/-- Uniqueness of the Moore–Penrose inverse in §2.1 of arXiv:2511.10749. -/
theorem unique : g = pseudoInverse d := by
  have hr : g ∘ₗ d = pseudoInverse d ∘ₗ d := h.eq_comp.trans (pseudoInverse_comp d).symm
  have hl : d ∘ₗ g = d ∘ₗ pseudoInverse d := h.comp_eq.trans (comp_pseudoInverse d).symm
  calc
    g = (g ∘ₗ d) ∘ₗ g := h.right.symm
    _ = (pseudoInverse d ∘ₗ d) ∘ₗ g := by rw [hr]
    _ = pseudoInverse d ∘ₗ d ∘ₗ pseudoInverse d := by rw [comp_assoc, hl]
    _ = pseudoInverse d := (isMoorePenrose_pseudoInverse d).right

end IsMoorePenrose

end TopComb.SimplicialResistance
