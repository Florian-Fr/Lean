module

public import TopComb.MassPartition.Defs
public import TopComb.PhaseRetrieval.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Covariance forms on a common normal space

Compression is implemented by an injective matrix of basis vectors. Thus every
compressed quadratic measurement is exactly the original covariance form
evaluated on the corresponding vectors of the subspace.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`): the forms
`A_i = π_V Σ_i|_V` of its Section 3.
-/

@[expose] public section

noncomputable section

namespace TopComb.MassPartition

open Matrix Module

variable {m d : ℕ}

/-- Normals of hyperplanes that contain all the centers. -/
def normalSpace (c : Fin m → E d) (i₀ : Fin m) : Submodule ℝ (E d) :=
  (Submodule.span ℝ (Set.range fun i => c i - c i₀))ᗮ

theorem mem_normalSpace_iff (c : Fin m → E d) (i₀ : Fin m) (u : E d) :
    u ∈ normalSpace c i₀ ↔ ∀ i, inner ℝ u (c i) = inner ℝ u (c i₀) := by
  rw [normalSpace, Submodule.mem_orthogonal']
  constructor
  · intro h i
    have := h (c i - c i₀) (Submodule.subset_span ⟨i, rfl⟩)
    simpa only [inner_sub_right, sub_eq_zero] using this
  · intro h
    have hle : Submodule.span ℝ (Set.range fun i => c i - c i₀) ≤
        LinearMap.ker (innerSL ℝ u).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change inner ℝ u (c i - c i₀) = 0
      rw [inner_sub_right, h i, sub_self]
    intro x hx
    exact hle hx

/-- At most `m-1` independent center differences constrain a normal. -/
theorem normalSpace_finrank_lower (c : Fin m → E d) (i₀ : Fin m) :
    d ≤ (m - 1) + finrank ℝ (normalSpace c i₀) := by
  classical
  let J := {i : Fin m // i ≠ i₀}
  let W := Submodule.span ℝ (Set.range fun i => c i - c i₀)
  have hspan : W = Submodule.span ℝ (Set.range fun i : J => c i - c i₀) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · simp [hi]
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
  have hdim : finrank ℝ W ≤ m - 1 := by
    rw [hspan]
    calc
      _ ≤ Fintype.card J := finrank_range_le_card (R := ℝ) _
      _ = m - 1 := by simp [J]
  have hsum := W.finrank_add_finrank_orthogonal
  have he : finrank ℝ (E d) = d := by simp
  change finrank ℝ W + finrank ℝ (normalSpace c i₀) = finrank ℝ (E d) at hsum
  omega

/-- A fixed linear coordinate system on a finite-dimensional subspace. -/
def subspaceCoordinates (V : Submodule ℝ (E d)) :
    (Fin (finrank ℝ V) → ℝ) ≃ₗ[ℝ] V :=
  (Module.finBasis ℝ V).equivFun.symm

/-- The columns of this rectangular matrix are the chosen basis vectors of `V`. -/
def inclusionMatrix (V : Submodule ℝ (E d)) :
    Matrix (Fin d) (Fin (finrank ℝ V)) ℝ :=
  LinearMap.toMatrix'
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp
      (V.subtype.comp (subspaceCoordinates V).toLinearMap))

@[simp] theorem inclusionMatrix_mulVec (V : Submodule ℝ (E d))
    (x : Fin (finrank ℝ V) → ℝ) :
    inclusionMatrix V *ᵥ x = (subspaceCoordinates V x : E d).ofLp := by
  simp only [inclusionMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem inclusionMatrix_injective (V : Submodule ℝ (E d)) :
    Function.Injective (inclusionMatrix V).mulVec := by
  intro x y h
  apply (subspaceCoordinates V).injective
  apply Subtype.ext
  ext j
  exact congrFun (by simpa only [inclusionMatrix_mulVec] using h) j

/-- The covariance form restricted to `V`, in the chosen coordinates. -/
def compressedMatrix (V : Submodule ℝ (E d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ :=
  (inclusionMatrix V)ᵀ * S * inclusionMatrix V

theorem compressedMatrix_posDef (V : Submodule ℝ (E d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : (compressedMatrix V S).PosDef := by
  simpa only [compressedMatrix, conjTranspose_eq_transpose_of_trivial] using
    hS.conjTranspose_mul_mul_same (inclusionMatrix_injective V)

theorem compressedMatrix_pairing (V : Submodule ℝ (E d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x y : Fin (finrank ℝ V) → ℝ) :
    x ⬝ᵥ compressedMatrix V S *ᵥ y =
      (subspaceCoordinates V x : E d).ofLp ⬝ᵥ
        S *ᵥ (subspaceCoordinates V y : E d).ofLp := by
  simp only [compressedMatrix, PhaseRetrieval.dotProduct_compress, inclusionMatrix_mulVec]

/-- Failure of phase retrieval on the compressed forms is a pair of nonzero
vectors in the subspace with zero covariance pairings. -/
theorem not_doesPR_compressed_iff (V : Submodule ℝ (E d))
    (S : Fin m → Matrix (Fin d) (Fin d) ℝ) (hS : ∀ i, (S i).PosDef) :
    ¬ PhaseRetrieval.DoesPR (fun i => compressedMatrix V (S i)) ↔
      ∃ u v : V, u ≠ 0 ∧ v ≠ 0 ∧
        ∀ i, (u : E d).ofLp ⬝ᵥ S i *ᵥ (v : E d).ofLp = 0 := by
  classical
  rw [PhaseRetrieval.not_doesPR_iff (fun i =>
    Matrix.isHermitian_iff_isSymm.mp (compressedMatrix_posDef V (hS i)).isHermitian)]
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨subspaceCoordinates V x, subspaceCoordinates V y, ?_, ?_, ?_⟩
    · simpa only [map_zero] using (subspaceCoordinates V).injective.ne hx
    · simpa only [map_zero] using (subspaceCoordinates V).injective.ne hy
    · intro i
      simpa only [compressedMatrix_pairing] using hxy i
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨(subspaceCoordinates V).symm u, (subspaceCoordinates V).symm v, ?_, ?_, ?_⟩
    · simpa only [map_zero] using (subspaceCoordinates V).symm.injective.ne hu
    · simpa only [map_zero] using (subspaceCoordinates V).symm.injective.ne hv
    · intro i
      simpa only [compressedMatrix_pairing, LinearEquiv.apply_symm_apply] using huv i

end TopComb.MassPartition
