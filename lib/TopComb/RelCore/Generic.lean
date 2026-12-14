module

public import TopComb.CoreLemma.Semicont
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Generic rank of vectors depending affinely on parameters (relative Core Lemma)

`exists_open_dense_le_finrank`: let `φ i : P →ᵃ E` (`i ∈ ι`, finite) be affine in a parameter
`p` ranging over a finite-dimensional real normed space `P`, and `U ≤ E`. If
`r ≤ dim (U ⊔ span {φ i p₀})` at one point `p₀`, then the same holds on an open dense set of
parameters. This is the generic form of Rado's theorem (`Rado.lean`), reduced to
`CoreLemma.exists_open_dense_finrank_ker_le` by writing the vectors in coordinates.
-/

noncomputable section

open Module Submodule

namespace TopComb

namespace RelCore

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- The columns: a basis of `U`, then the vectors `φ i p`. -/
def genCol (φ : ι → P →ᵃ[ℝ] E) (U : Submodule ℝ E) (p : P) :
    Fin (finrank ℝ U) ⊕ ι → E :=
  Sum.elim (fun t => ((Module.finBasis ℝ U) t : E)) fun i => φ i p

/-- The coordinate matrix of the columns. -/
def genMat (φ : ι → P →ᵃ[ℝ] E) (U : Submodule ℝ E) (p : P) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ U) ⊕ ι) ℝ :=
  Matrix.of fun a c => (Module.finBasis ℝ E).equivFun (genCol φ U p c) a

omit [FiniteDimensional ℝ P] [Fintype ι] in
theorem span_genCol (φ : ι → P →ᵃ[ℝ] E) (U : Submodule ℝ E) (p : P) :
    span ℝ (Set.range (genCol φ U p)) = U ⊔ span ℝ (Set.range fun i => φ i p) := by
  rw [genCol, Set.Sum.elim_range, span_union]
  congr 1
  have : Set.range (fun t => ((Module.finBasis ℝ U) t : E)) =
      U.subtype '' Set.range (Module.finBasis ℝ U) := by
    rw [← Set.range_comp]; rfl
  rw [this, span_image, (Module.finBasis ℝ U).span_eq, map_subtype_top]

omit [FiniteDimensional ℝ P] in
theorem finrank_range_genMat (φ : ι → P →ᵃ[ℝ] E) (U : Submodule ℝ E) (p : P) :
    finrank ℝ ↥(LinearMap.range (genMat φ U p).mulVecLin) =
      finrank ℝ ↥(U ⊔ span ℝ (Set.range fun i => φ i p)) := by
  rw [Matrix.range_mulVecLin]
  have hcol : (genMat φ U p).col =
      fun c => (Module.finBasis ℝ E).equivFun (genCol φ U p c) := by
    funext c a; rfl
  rw [hcol, Set.range_comp', ← LinearEquiv.coe_coe, span_image, span_genCol]
  exact LinearEquiv.finrank_map_eq _ _

omit [FiniteDimensional ℝ P] in
theorem finrank_ker_genMat (φ : ι → P →ᵃ[ℝ] E) (U : Submodule ℝ E) (p : P) :
    finrank ℝ ↥(LinearMap.ker (genMat φ U p).mulVecLin) +
      finrank ℝ ↥(U ⊔ span ℝ (Set.range fun i => φ i p)) = finrank ℝ U + Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker (genMat φ U p).mulVecLin
  rw [finrank_range_genMat, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin] at h
  omega

/-- **Generic rank.** A lower bound on `dim (U ⊔ span {φ i p})` that holds at one parameter
holds on an open dense set of parameters. -/
theorem exists_open_dense_le_finrank (φ : ι → P →ᵃ[ℝ] E) (U : Submodule ℝ E) {r : ℕ}
    {p₀ : P} (h₀ : r ≤ finrank ℝ ↥(U ⊔ span ℝ (Set.range fun i => φ i p₀))) :
    ∃ O : Set P, IsOpen O ∧ Dense O ∧
      ∀ p ∈ O, r ≤ finrank ℝ ↥(U ⊔ span ℝ (Set.range fun i => φ i p)) := by
  classical
  have hk₀ := finrank_ker_genMat φ U p₀
  have hcont : Continuous (genMat φ U) := by
    refine continuous_pi fun a => continuous_pi fun c => ?_
    rcases c with t | i
    · simp only [genMat, genCol, Matrix.of_apply, Sum.elim_inl]
      exact continuous_const
    · have hc : Continuous ((Module.finBasis ℝ E).equivFun.toLinearMap.toAffineMap.comp (φ i) :
          P →ᵃ[ℝ] Fin (finrank ℝ E) → ℝ) := AffineMap.continuous_of_finiteDimensional _
      exact (continuous_apply a).comp hc
  obtain ⟨O, hO, hOd, hOk⟩ := CoreLemma.exists_open_dense_finrank_ker_le (genMat φ U)
    (fun y₀ y₁ τ a c => by
      rcases c with t | i
      · simp [genMat, genCol]
      · have h := (φ i).apply_lineMap y₀ y₁ τ
        rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module'] at h
        simp only [genMat, genCol, Matrix.of_apply, Sum.elim_inr]
        rw [show y₀ + τ • (y₁ - y₀) = τ • (y₁ - y₀) + y₀ by abel, h]
        simp only [map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul]
        ring)
    hcont
    (v₁ := p₀) (κ := finrank ℝ U + Fintype.card ι - r) (by omega)
  refine ⟨O, hO, hOd, fun p hp => ?_⟩
  have := hOk p hp
  have hk := finrank_ker_genMat φ U p
  omega

/-- `exists_open_dense_le_finrank` for the vectors indexed by a finset `F`. -/
theorem exists_open_dense_le_finrank_finset {β : Type*} (φ : β → P →ᵃ[ℝ] E)
    (U : Submodule ℝ E) (F : Finset β) {r : ℕ} {p₀ : P}
    (h₀ : r ≤ finrank ℝ ↥(U ⊔ span ℝ ((fun i => φ i p₀) '' (F : Set β)))) :
    ∃ O : Set P, IsOpen O ∧ Dense O ∧
      ∀ p ∈ O, r ≤ finrank ℝ ↥(U ⊔ span ℝ ((fun i => φ i p) '' (F : Set β))) := by
  have hr : ∀ p, (fun i => φ i p) '' (F : Set β) = Set.range fun i : F => φ i p := fun p => by
    rw [Set.image_eq_range]; rfl
  obtain ⟨O, hO, hOd, hOk⟩ := exists_open_dense_le_finrank (fun i : F => φ i) U
    (r := r) (p₀ := p₀) (by rw [← hr p₀]; exact h₀)
  exact ⟨O, hO, hOd, fun p hp => by rw [hr]; exact hOk p hp⟩

end RelCore

end TopComb
