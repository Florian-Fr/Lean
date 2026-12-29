module

public import TopComb.TransformationGroups.Extension
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Extension of functions that transform by a character

Let a compact group `G` act on a normal space `X`, let `χ : G → S¹` be a character and let
`i : Y → X` be a closed embedding with invariant image. A continuous function `f : Y → ℂ` that
transforms by `χ` extends to a continuous function `F : X → ℂ` with `F (g x) = χ(g) F(x)`. This is
the Tietze–Gleason theorem for the representation `χ`.

* `SymRestr.exists_extension_character`: this statement.
-/

@[expose] public section

noncomputable section

open Topology TopComb

namespace SymRestr

/-- **Extension of functions that transform by a character.** Let a compact group `G` act on a
normal space `X`, let `χ : G → S¹` be a continuous homomorphism and `i : Y → X` a closed embedding.
Let `f : Y → ℂ` be continuous such that for `g ∈ G` and `y ∈ Y` there is a point `y'` with
`i y' = g (i y)` and `f y' = χ(g) f y`. Then there is a continuous function `F : X → ℂ` with
`F (g x) = χ(g) F(x)` and `F ∘ i = f`. -/
theorem exists_extension_character {G X Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [NormalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] (χ : G →* Circle) (hχ : Continuous χ) {i : Y → X}
    (hi : IsClosedEmbedding i) (f : C(Y, ℂ))
    (hf : ∀ g y, ∃ y', i y' = g • i y ∧ f y' = χ g * f y) :
    ∃ F : C(X, ℂ), (∀ g x, F (g • x) = χ g * F x) ∧ ∀ y, F (i y) = f y := by
  let e : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFun.toContinuousLinearEquiv
  let M : G →* Matrix (Fin 2) (Fin 2) ℝ :=
    (Algebra.leftMulMatrix Complex.basisOneI : ℂ →* _).comp (Circle.coeHom.comp χ)
  have hM : Continuous M :=
    (Algebra.leftMulMatrix Complex.basisOneI).toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp hχ)
  have he (g : G) (v : ℂ) : (M g).mulVec (e v) = e (χ g * v) :=
    Algebra.leftMulMatrix_mulVec_repr Complex.basisOneI _ v
  obtain ⟨φ, hφ⟩ := ContinuousMap.exists_extension' hi f
  have hφ' (y : Y) : φ (i y) = f y := congrFun hφ y
  obtain ⟨ψ, h₁, h₂⟩ := exists_equivariant_extension_of_continuousMap M hM (A := Set.range i)
    ((⟨e, e.continuous⟩ : C(ℂ, Fin 2 → ℝ)).comp φ) (by
      rintro g _ ⟨y, rfl⟩
      obtain ⟨y', h, h'⟩ := hf g y
      change e (φ (g • i y)) = (M g).mulVec (e (φ (i y)))
      rw [← h, hφ', hφ', h', he])
  refine ⟨(⟨e.symm, e.symm.continuous⟩ : C(Fin 2 → ℝ, ℂ)).comp ψ, fun g x ↦ ?_, fun y ↦ ?_⟩
  · change e.symm (ψ (g • x)) = χ g * e.symm (ψ x)
    rw [e.symm_apply_eq, ← he, e.apply_symm_apply, h₁]
  · change e.symm (ψ (i y)) = f y
    rw [h₂ _ ⟨y, rfl⟩, e.symm_apply_eq]
    exact congrArg e (hφ' y)

end SymRestr
