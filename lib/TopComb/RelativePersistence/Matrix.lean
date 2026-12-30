module

public import TopComb.RelativePersistence.UMatch
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# U-match in matrix coordinates

The factorization of linear maps in coordinate spaces is equivalent to the matrix
conditions. In particular, any choice of matrix factors satisfying those conditions gives
the linear equivalences used for the two changes of basis.
-/

@[expose] public section

noncomputable section

open Finsupp

namespace TopComb.RelativePersistence

variable {K ι κ P : Type*} [Field K] [LinearOrder P]
variable {p : ι → P} {q : κ → P}

/-- Definition 1 of arXiv:2602.03163, for matrices with given row and column orders. -/
structure MatrixUMatch (p : ι → P) (q : κ → P) [Fintype ι] [Fintype κ]
    (D : Matrix ι κ K) (T : Matrix ι ι K) (M : Matrix ι κ K) (S : Matrix κ κ K) : Prop where
  factor : T * M = D * S
  row {i : ι} {j j' : κ} : M i j ≠ 0 → M i j' ≠ 0 → j = j'
  col {j : κ} {i i' : ι} : M i j ≠ 0 → M i' j ≠ 0 → i = i'
  target_diag (i : ι) : T i i = 1
  target_below {i a : ι} : p i < p a → T a i = 0
  source_diag (j : κ) : S j j = 1
  source_below {j b : κ} : q j < q b → S b j = 0

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The action of a matrix in the coordinate bases. -/
abbrev action (D : Matrix ι κ K) : (κ →₀ K) →ₗ[K] (ι →₀ K) :=
  Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne D

omit [DecidableEq ι] in
theorem action_entry (D : Matrix ι κ K) (i : ι) (j : κ) :
    action D (single j 1) i = D i j := by
  have he := congrArg (fun A : Matrix ι κ K ↦ A i j)
    (LinearMap.toMatrix_toLin Finsupp.basisSingleOne Finsupp.basisSingleOne D)
  simpa [action, LinearMap.toMatrix_apply, coe_basisSingleOne, basisSingleOne_repr] using he

private theorem triangular_of_entries {A : Matrix ι ι K} (hp : Function.Injective p)
    (hd : ∀ i, A i i = 1) (hb : ∀ {i a}, p i < p a → A a i = 0) :
    Unitriangular p (action A) := by
  intro i
  refine (mem_supported' K _).mpr fun a ha ↦ ?_
  rcases (le_of_not_gt ha).eq_or_lt with h | h
  · obtain rfl := hp h
    simp [action_entry, hd]
  · have hne : i ≠ a := fun e ↦ (ne_of_lt h) (congrArg p e)
    simp [action_entry, hb h, hne]

/-- Every factorization in the sense of Definition 1 of arXiv:2602.03163 gives a U-match
of linear maps with the same three factors. -/
theorem MatrixUMatch.toLinear {D : Matrix ι κ K} {T : Matrix ι ι K} {M : Matrix ι κ K}
    {S : Matrix κ κ K} (h : MatrixUMatch p q D T M S)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ U : UMatch p q (action D),
      U.T.toLinearMap = action T ∧ U.M = action M ∧ U.S.toLinearMap = action S := by
  have ht := triangular_of_entries hp h.target_diag h.target_below
  have hs := triangular_of_entries hq h.source_diag h.source_below
  have hm : Matching (action M) := by
    constructor
    · intro i j j' h₁ h₂
      rw [action_entry] at h₁ h₂
      exact h.row h₁ h₂
    · intro j i i' h₁ h₂
      rw [action_entry] at h₁ h₂
      exact h.col h₁ h₂
  have he : action T ∘ₗ action M = action D ∘ₗ action S := by
    apply (LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne).injective
    rw [LinearMap.toMatrix_comp _ Finsupp.basisSingleOne,
      LinearMap.toMatrix_comp _ Finsupp.basisSingleOne]
    simpa [action] using h.factor
  exact ⟨⟨LinearEquiv.ofBijective _ ht.bijective, LinearEquiv.ofBijective _ hs.bijective,
    action M, ht, hs, hm, LinearMap.congr_fun he⟩, rfl, rfl, rfl⟩

/-- Section 4 of arXiv:2602.03163. Every finite rectangular matrix admits the
factorization `T M = D S` with unitriangular `T`, `S` and a generalized matching matrix `M`. -/
theorem exists_matrix_umatch (D : Matrix ι κ K) (hp : Function.Injective p)
    (hq : Function.Injective q) :
    ∃ T M S, MatrixUMatch p q D T M S := by
  obtain ⟨U, _⟩ := exists_umatch (action D) hp hq
  refine ⟨LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne U.T.toLinearMap,
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne U.M,
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne U.S.toLinearMap, ?_⟩
  constructor
  · have he : U.T.toLinearMap ∘ₗ U.M = action D ∘ₗ U.S.toLinearMap := LinearMap.ext U.factor
    rw [← LinearMap.toMatrix_comp, he, LinearMap.toMatrix_comp _ Finsupp.basisSingleOne]
    simp [action]
  all_goals
    simp only [LinearMap.toMatrix_apply, coe_basisSingleOne, basisSingleOne_repr,
      LinearEquiv.refl_apply]
  · exact fun h₁ h₂ ↦ U.matching.row h₁ h₂
  · exact fun h₁ h₂ ↦ U.matching.col h₁ h₂
  · exact U.target.diag
  · exact fun h ↦ U.target.below h
  · exact U.source.diag
  · exact fun h ↦ U.source.below h

end TopComb.RelativePersistence
