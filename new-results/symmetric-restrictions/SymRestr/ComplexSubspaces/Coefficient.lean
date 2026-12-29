module

public import SymRestr.ComplexSubspaces.Equations
public import SymRestr.TheoremE
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# The coefficient for the adapted frames

The product of the weights of the equations in `SymRestr/ComplexSubspaces/Equations.lean` is
`∏ F_{d_i}(x) ∏_{i<j} (x_j - x_i) ∏_{i<j} x_i`. The average of `∏_{i<j} (x_j - x_i) ∏_{i<j} x_i`
over the permutations of the variables is `1/k! ∏_{i≠j} (x_i - x_j)`. So the coefficient of
`(x₁ ⋯ x_k)^{n-1}` in the product of the weights is the number `SymRestr.complexCountCoeff`.

* `SymRestr.coeff_symmetrize`: this identity for the coefficients, for every symmetric polynomial in
  place of `∏ F_{d_i}`;
* `SymRestr.coeff_prod_frameWeight`: the coefficient of the product of the weights.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace SymRestr

variable {k m : ℕ}

/-- A product over the pairs `i < j`. -/
theorem prod_pairs {M : Type*} [CommMonoid M] (g : Fin k → Fin k → M) :
    ∏ p : Pairs k, g p.1.1 p.1.2 = ∏ i, ∏ j ∈ Ioi i, g i j := by
  rw [prod_sigma']
  refine prod_bij' (fun p _ ↦ ⟨p.1.1, p.1.2⟩)
    (fun q hq ↦ ⟨(q.1, q.2), mem_Ioi.1 (mem_sigma.1 hq).2⟩) ?_ ?_ ?_ ?_ ?_
  · exact fun p _ ↦ mem_sigma.2 ⟨mem_univ _, mem_Ioi.2 p.2⟩
  all_goals simp

/-- The factor `F_d` is symmetric. -/
theorem rename_weightProd (σ : Equiv.Perm (Fin k)) (d : ℕ) :
    rename σ (weightProd k d) = weightProd k d := by
  rw [weightProd, map_prod]
  have hmem (τ : Equiv.Perm (Fin k)) {ℓ : Fin k → ℕ}
      (h : ℓ ∈ piAntidiag (univ : Finset (Fin k)) d) : ℓ ∘ τ ∈ piAntidiag univ d := by
    rw [mem_piAntidiag_univ] at h ⊢
    rw [← h]
    exact Equiv.sum_comp τ ℓ
  refine prod_nbij' (fun ℓ ↦ ℓ ∘ σ.symm) (fun ℓ ↦ ℓ ∘ σ) (fun _ ↦ hmem _) (fun _ ↦ hmem _)
    (fun ℓ _ ↦ funext fun j ↦ by simp) (fun ℓ _ ↦ funext fun j ↦ by simp) fun ℓ _ ↦ ?_
  rw [map_sum, ← Equiv.sum_comp σ fun j ↦ (((ℓ ∘ σ.symm) j : ℕ) : ℚ) • X j]
  simp

/-- The Vandermonde product `∏_{i<j} (x_j - x_i)`. -/
def vandPoly (k : ℕ) : MvPolynomial (Fin k) ℚ := ∏ i, ∏ j ∈ Ioi i, (X j - X i)

theorem rename_vandPoly (σ : Equiv.Perm (Fin k)) :
    rename σ (vandPoly k) = (Equiv.Perm.sign σ : ℤ) • vandPoly k := by
  have h (v : Fin k → MvPolynomial (Fin k) ℚ) :
      ∏ i, ∏ j ∈ Ioi i, (v j - v i) = (Matrix.vandermonde v).det := (Matrix.det_vandermonde v).symm
  have h1 : rename σ (vandPoly k) = ∏ i, ∏ j ∈ Ioi i, ((X ∘ σ) j - (X ∘ σ) i) := by
    simp [vandPoly, map_prod]
  rw [h1, h, vandPoly, h, zsmul_eq_mul]
  exact Matrix.det_permute σ (Matrix.vandermonde X)

/-- `∑_σ sgn(σ) ∏_{i<j} x_{σ(i)} = ∏_{i<j} (x_i - x_j)`. -/
theorem sum_sign_rename : ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
    rename σ (∏ i, ∏ _j ∈ Ioi i, X i : MvPolynomial (Fin k) ℚ) = ∏ i, ∏ j ∈ Ioi i, (X i - X j) := by
  have h := Matrix.det_projVandermonde (fun _ ↦ 1) (X : Fin k → MvPolynomial (Fin k) ℚ)
  simp only [one_mul] at h
  rw [← h, Matrix.det_apply]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def]
  congr 1
  rw [map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [prod_const, map_pow, rename_X, Fin.card_Ioi, Matrix.projVandermonde_apply, one_pow, one_mul,
    Fin.val_rev]
  congr 1
  omega

/-- **Symmetrization.** For a symmetric polynomial `G`, the coefficient of `(x₁ ⋯ x_k)^e` in
`G ∏_{i<j} (x_j - x_i) ∏_{i<j} x_i` is `1/k!` times the coefficient in `G ∏_{i≠j} (x_i - x_j)`. -/
theorem coeff_symmetrize {G : MvPolynomial (Fin k) ℚ}
    (hG : ∀ σ : Equiv.Perm (Fin k), rename σ G = G) (e : ℕ) :
    (G * (vandPoly k * ∏ i, ∏ _j ∈ Ioi i, X i)).coeff (constExp k e) =
      (k.factorial : ℚ)⁻¹ * (G * offDiagProd k ℚ).coeff (constExp k e) := by
  set P := G * (vandPoly k * ∏ i, ∏ _j ∈ Ioi i, X i)
  have h1 (σ : Equiv.Perm (Fin k)) : (rename σ P).coeff (constExp k e) =
      P.coeff (constExp k e) := by
    have h2 : (constExp k e).mapDomain σ = constExp k e := by
      ext j
      rw [← σ.apply_symm_apply j, Finsupp.mapDomain_apply' _ _ (Set.subset_univ _) σ.injective.injOn
        (Set.mem_univ _)]
      rfl
    conv_lhs => rw [← h2]
    exact coeff_rename_mapDomain σ σ.injective P _
  have h3 : ∑ σ : Equiv.Perm (Fin k), rename σ P = G * offDiagProd k ℚ := by
    have h4 (σ : Equiv.Perm (Fin k)) : rename σ P = G * (vandPoly k * ((Equiv.Perm.sign σ : ℤ) •
        rename σ (∏ i, ∏ _j ∈ Ioi i, X i : MvPolynomial (Fin k) ℚ))) := by
      rw [map_mul, map_mul, hG, rename_vandPoly, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        mul_smul_comm]
    rw [sum_congr rfl fun σ _ ↦ h4 σ, ← mul_sum, ← mul_sum, sum_sign_rename, offDiagProd,
      prod_erase_eq_prod_Ioi, vandPoly]
    simp only [prod_mul_distrib, mul_comm]
  have h5 := congrArg (coeffAddMonoidHom (constExp k e)) h3
  rw [map_sum] at h5
  have h6 : (Fintype.card (Equiv.Perm (Fin k)) : ℚ) * P.coeff (constExp k e) =
      (G * offDiagProd k ℚ).coeff (constExp k e) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact (sum_congr rfl fun σ _ ↦ (h1 σ).symm).trans h5
  rw [← h6, Fintype.card_perm, Fintype.card_fin, inv_mul_cancel_left₀]
  exact_mod_cast k.factorial_ne_zero

/-- **The product of the weights.** -/
theorem coeff_prod_frameWeight (d : Fin m → ℕ) (e : ℕ) :
    (∏ l, ∑ j, (frameWeight k d l j : ℚ) • X j : MvPolynomial (Fin k) ℚ).coeff (constExp k e) =
      (k.factorial : ℚ)⁻¹ * ((∏ i, weightProd k (d i)) * offDiagProd k ℚ).coeff (constExp k e) := by
  have hs (i : Fin k) : ∑ j, ((Pi.single i (1 : ℤ) : Fin k → ℤ) j : ℚ) • X j =
      (X i : MvPolynomial (Fin k) ℚ) := by
    rw [sum_eq_single i] <;> simp +contextual
  have h1 : (∏ l, ∑ j, (frameWeight k d l j : ℚ) • X j : MvPolynomial (Fin k) ℚ) =
      (∏ i, weightProd k (d i)) * (vandPoly k * ∏ i, ∏ _j ∈ Ioi i, X i) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma, vandPoly,
      ← prod_pairs fun i j ↦ X j - X i, ← prod_pairs fun i _ ↦ X i]
    congr 1
    · refine prod_congr rfl fun i _ ↦ ?_
      rw [weightProd, ← prod_coe_sort (piAntidiag univ (d i))]
      simp only [frameWeight, Sum.elim_inl, Int.cast_natCast]
    · congr 1
      · refine prod_congr rfl fun p _ ↦ ?_
        simp only [frameWeight, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Int.cast_sub, sub_smul,
          sum_sub_distrib, hs]
      · refine prod_congr rfl fun p _ ↦ ?_
        simp only [frameWeight, Sum.elim_inr, hs]
  rw [h1]
  exact coeff_symmetrize (fun σ ↦ by rw [map_prod]; simp only [rename_weightProd]) e

end SymRestr
