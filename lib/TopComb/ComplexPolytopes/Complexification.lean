module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complexification of affine subspaces of `ℝ^n`

An affine subspace `A` of `ℝ^n` with direction `D` spans the complex affine subspace `A + iD` of
`ℂ^n`, the complexification of `A`. Isometries of `ℝ^n` extend to unitary affine maps of `ℂ^n`.

* `TopComb.ComplexPolytopes.complexify`: the complexification; it is a complex affine subspace.
* `TopComb.ComplexPolytopes.complexify_le_iff`: complexification is an order embedding.
* `TopComb.ComplexPolytopes.complexifyIsometry`: the extension of an isometry, with
  `TopComb.ComplexPolytopes.mem_complexify_iff_complexifyIsometry_mem`: it maps the complexification
  of `A` onto the complexification of the image of `A`.
-/

@[expose] public section

open Module

namespace TopComb.ComplexPolytopes

variable {n : ℕ}

/-! ### Real and imaginary part -/

/-- The real part of a vector of `ℂ^n`. -/
def rePart (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (x i).re

/-- The imaginary part of a vector of `ℂ^n`. -/
def imPart (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (x i).im

/-- The vector `a + i b` of `ℂ^n`. -/
def ofReIm (a b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => ⟨a i, b i⟩

@[simp] theorem rePart_ofReIm (a b : EuclideanSpace ℝ (Fin n)) : rePart (ofReIm a b) = a := rfl

@[simp] theorem imPart_ofReIm (a b : EuclideanSpace ℝ (Fin n)) : imPart (ofReIm a b) = b := rfl

theorem ext_reIm {x y : EuclideanSpace ℂ (Fin n)} (h₁ : rePart x = rePart y)
    (h₂ : imPart x = imPart y) : x = y := by
  ext i
  exact Complex.ext (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) h₁)
    (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) h₂)

@[simp] theorem rePart_add (x y : EuclideanSpace ℂ (Fin n)) :
    rePart (x + y) = rePart x + rePart y := rfl

@[simp] theorem imPart_add (x y : EuclideanSpace ℂ (Fin n)) :
    imPart (x + y) = imPart x + imPart y := rfl

@[simp] theorem rePart_sub (x y : EuclideanSpace ℂ (Fin n)) :
    rePart (x - y) = rePart x - rePart y := rfl

@[simp] theorem imPart_sub (x y : EuclideanSpace ℂ (Fin n)) :
    imPart (x - y) = imPart x - imPart y := rfl

@[simp] theorem rePart_smul (c : ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    rePart (c • x) = c.re • rePart x - c.im • imPart x := by
  ext i
  simp [rePart, imPart]

@[simp] theorem imPart_smul (c : ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    imPart (c • x) = c.re • imPart x + c.im • rePart x := by
  ext i
  simp [rePart, imPart]

theorem norm_sq_eq (x : EuclideanSpace ℂ (Fin n)) : ‖x‖ ^ 2 = ‖rePart x‖ ^ 2 + ‖imPart x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  change _ = (x i).re ^ 2 + (x i).im ^ 2
  ring

/-! ### Complexification of subspaces -/

/-- **The complexification** `A + iD` of an affine subspace `A` of `ℝ^n` with direction `D`. -/
def complexify (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
    AffineSubspace ℂ (EuclideanSpace ℂ (Fin n)) where
  carrier := {x | rePart x ∈ A ∧ imPart x ∈ A.direction}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    have h₁ : rePart x - rePart y ∈ A.direction := AffineSubspace.vsub_mem_direction hx.1 hy.1
    have h₂ : imPart x - imPart y ∈ A.direction := A.direction.sub_mem hx.2 hy.2
    rw [vsub_eq_sub, vadd_eq_add]
    constructor
    · rw [rePart_add, rePart_smul, rePart_sub, imPart_sub]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (A.direction.sub_mem (A.direction.smul_mem _ h₁) (A.direction.smul_mem _ h₂)) hz.1
    · rw [imPart_add, imPart_smul, rePart_sub, imPart_sub]
      exact A.direction.add_mem (A.direction.add_mem (A.direction.smul_mem _ h₂)
        (A.direction.smul_mem _ h₁)) hz.2

theorem mem_complexify {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℂ (Fin n)} :
    x ∈ complexify A ↔ rePart x ∈ A ∧ imPart x ∈ A.direction := Iff.rfl

/-- The real points of the complexification. -/
theorem ofReIm_mem_complexify_iff {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)} : ofReIm a 0 ∈ complexify A ↔ a ∈ A :=
  ⟨fun h => h.1, fun h => ⟨h, A.direction.zero_mem⟩⟩

theorem complexify_le_iff {A B : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} :
    complexify A ≤ complexify B ↔ A ≤ B :=
  ⟨fun h _ ha => ofReIm_mem_complexify_iff.1 (h (ofReIm_mem_complexify_iff.2 ha)),
    fun h _ hx => ⟨h hx.1, AffineSubspace.direction_le h hx.2⟩⟩

@[simp] theorem complexify_bot :
    complexify (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) = ⊥ :=
  eq_bot_iff.2 fun _ hx => (AffineSubspace.notMem_bot _ _ _ hx.1).elim

@[simp] theorem complexify_top :
    complexify (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) = ⊤ :=
  eq_top_iff.2 fun _ _ => ⟨AffineSubspace.mem_top _ _ _, by
    rw [AffineSubspace.direction_top]
    exact Submodule.mem_top⟩

/-! ### Extension of isometries -/

/-- The extension of a linear isometry of `ℝ^n` to a unitary map of `ℂ^n`. -/
noncomputable def complexifyLinearIsometry
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => ofReIm (L (rePart x)) (L (imPart x))
      map_add' := fun x y => ext_reIm (by simp) (by simp)
      map_smul' := fun c x => ext_reIm (by simp) (by simp)
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq x]
        change ‖L (rePart x)‖ ^ 2 + ‖L (imPart x)‖ ^ 2 = _
        rw [L.norm_map, L.norm_map] } rfl

/-- **The extension of an isometry** `g` of `ℝ^n` to a unitary affine map of `ℂ^n`. -/
noncomputable def complexifyIsometry
    (g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin n) ≃ᵃⁱ[ℂ] EuclideanSpace ℂ (Fin n) :=
  (complexifyLinearIsometry g.linearIsometryEquiv).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℂ _ (ofReIm (g 0) 0))

variable (g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))

theorem rePart_complexifyIsometry (x : EuclideanSpace ℂ (Fin n)) :
    rePart (complexifyIsometry g x) = g (rePart x) := by
  change g 0 + g.linearIsometryEquiv (rePart x) = _
  have h := g.map_vadd 0 (rePart x)
  rw [vadd_eq_add, add_zero, vadd_eq_add] at h
  rw [h, add_comm]

theorem imPart_complexifyIsometry (x : EuclideanSpace ℂ (Fin n)) :
    imPart (complexifyIsometry g x) = g.linearIsometryEquiv (imPart x) :=
  zero_add _

/-- **The extension maps the complexification of `A` onto the complexification of `g(A)`.** -/
theorem mem_complexify_iff_complexifyIsometry_mem
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ complexify A ↔
      complexifyIsometry g x ∈ complexify (A.map g.toAffineEquiv.toAffineMap) := by
  rw [mem_complexify, mem_complexify, rePart_complexifyIsometry, imPart_complexifyIsometry,
    AffineSubspace.map_direction]
  refine and_congr ?_ ?_
  · exact (AffineSubspace.mem_map_iff_mem_of_injective (f := g.toAffineEquiv.toAffineMap)
      g.injective).symm
  · exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, h⟩ => by
      rwa [← g.linearIsometryEquiv.injective h]⟩

end TopComb.ComplexPolytopes
