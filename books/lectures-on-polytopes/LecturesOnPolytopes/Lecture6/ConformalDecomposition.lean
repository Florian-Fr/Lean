module

public import TopComb.OrientedMatroid.ConformalDecomposition
public import TopComb.OrientedMatroid.Realizable

/-!
# Lecture 6: conformal decomposition, orthogonality and contraction

G. M. Ziegler, *Lectures on Polytopes*, Section 6.3, pp. 161–165.

The minimal elements of a set of sign vectors are the minimal elements among the nonzero ones in the
conformal order `X ≤ₛ Y`, which says that `X i = Y i` whenever `X i ≠ 0`; the set of these elements
is `TopComb.SignVector.minimalNonzero`. Orthogonality is written `X ⟂ₛ Y`.
-/

public section

open Module TopComb TopComb.SignVector TopComb.OrientedMatroid TopComb.VectorConfiguration

namespace LecturesOnPolytopes

variable {ι : Type*} [Fintype ι]

/-- **The meaning of orthogonality** (p. 161). Two sign vectors are orthogonal if and only if they
are the sign vectors of two real vectors whose product is zero. -/
theorem page_161_orthogonal (X Y : ι → SignType) :
    X ⟂ₛ Y ↔ ∃ x y : ι → ℝ, (∀ i, SignType.sign (x i) = X i) ∧ (∀ i, SignType.sign (y i) = Y i) ∧
      ∑ i, x i * y i = 0 :=
  orth_iff_exists ℝ

/-- **Lemma 6.7** (p. 161). Let `U` be a linear subspace of `ℝ ^ n` of dimension `r`. Every vector
`u` in `U` is a sum of `k ≤ r` vectors of `U` whose sign vectors conform to that of `u` and are
minimal among the nonzero sign vectors of the elements of `U`. -/
theorem lemma_6_7 (U : Submodule ℝ (ι → ℝ)) {u : ι → ℝ} (hu : u ∈ U) :
    ∃ k ≤ finrank ℝ U, ∃ w : Fin k → ι → ℝ, ∑ j, w j = u ∧ ∀ j, w j ∈ U ∧
      (fun i => SignType.sign (w j i)) ≤ₛ (fun i => SignType.sign (u i)) ∧
      (fun i => SignType.sign (w j i)) ∈
        minimalNonzero {X | ∃ v ∈ U, ∀ i, SignType.sign (v i) = X i} :=
  exists_conformal_sum hu

/-- **Proposition 6.8** (p. 161). Let `U` be a linear subspace of `ℝ ^ n` with the orthogonal
complement `U^⊥`. The sign vectors of the elements of `U^⊥` are the sign vectors orthogonal to all
sign vectors of the elements of `U`, and also those orthogonal to the minimal nonzero ones. -/
theorem proposition_6_8 (U : Submodule ℝ (ι → ℝ)) :
    let SIGN : Set (ι → ℝ) → Set (ι → SignType) := fun S =>
      {X | ∃ v ∈ S, ∀ i, SignType.sign (v i) = X i}
    orthogonal (SIGN U) = SIGN {c | ∀ u ∈ U, ∑ i, c i * u i = 0} ∧
      orthogonal (minimalNonzero (SIGN U)) = SIGN {c | ∀ u ∈ U, ∑ i, c i * u i = 0} :=
  ⟨orthogonal_signs U, orthogonal_minimalNonzero_signs U⟩

/-- **Proposition 6.12** (p. 165). Let `u i` be a member of a finite family `u` of vectors, and let
`M` be the oriented matroid of `u`. Suppose that `u i ≠ 0`, let `c` be a linear functional with
`c (u i) ≠ 0`, and let `N` be the oriented matroid of the projections of the other vectors in the
direction of `u i` to the hyperplane `c = 0`. Then `N` is the contraction of `i` in `M`. Its
vectors are the restrictions of all vectors, its covectors and cocircuits are the restrictions of
those that vanish at `i`, and its circuits are the minimal ones among the nonzero restrictions of
the circuits. -/
theorem proposition_6_12 {V : Type*} [AddCommGroup V] [Module ℝ V] (u : ι → V) (i : ι)
    {c : V →ₗ[ℝ] ℝ} (hc : c (u i) ≠ 0) :
    let M := ofVectors ℝ u
    let N := ofVectors ℝ fun j : ↥({i}ᶜ : Set ι) => u j - (c (u j) / c (u i)) • u i
    let r : (ι → SignType) → ↥({i}ᶜ : Set ι) → SignType := fun X => X ∘ (↑)
    (∀ j : ↥({i}ᶜ : Set ι), c (u j - (c (u j) / c (u i)) • u i) = 0) ∧ N = M.contract {i} ∧
      N.vectors = r '' M.vectors ∧ N.covectors = r '' {X | X ∈ M.covectors ∧ X i = 0} ∧
      N.circuits = minimalNonzero (r '' M.circuits) ∧
      N.cocircuits = r '' {X | X ∈ M.cocircuits ∧ X i = 0} := by
  intro M N r
  have h : N = M.contract {i} := (contract_singleton_ofVectors u i hc).symm
  refine ⟨fun j => ?_, h, ?_, ?_, ?_, ?_⟩
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]
  · rw [h, vectors_contract]
  · rw [h]
    ext X
    rw [mem_covectors_contract]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_image, Set.mem_ofPred_eq, and_assoc]
    rfl
  · rw [h, circuits_contract]
  · rw [h, cocircuits_contract]
    simp only [Set.mem_singleton_iff, forall_eq]
    rfl

/-- **Proposition 6.12 for the zero vector** (p. 164). If `u i = 0`, then the contraction of `i` is
the oriented matroid of the family without `u i`, that is, the deletion of `i`. -/
theorem proposition_6_12_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (u : ι → V) (i : ι)
    (hi : u i = 0) :
    (ofVectors ℝ u).contract {i} = (ofVectors ℝ u).delete {i} ∧
      (ofVectors ℝ u).contract {i} = ofVectors ℝ fun j : ↥({i}ᶜ : Set ι) => u j :=
  have h := contract_singleton_ofVectors_of_eq_zero (K := ℝ) u i hi
  ⟨h.trans (delete_ofVectors u {i}).symm, h⟩

end LecturesOnPolytopes
