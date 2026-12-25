module

public import TopComb.CompactLie.HarmonicRepresentation

/-!
# Weights of the rotation group on spherical harmonics

Let `ι` have `2m + 1` elements, with a bijection `σ : ι ≃ Option (Fin m × Bool)`. Every rotation
`g ∈ SO(ι)` is diagonal in complex coordinates `x, y_k, z_k`, with the eigenvalues `1, ζ_k, ζ_k⁻¹`,
in which the Laplace operator is `∂²/∂x² + ∑ k, ∂²/∂y_k ∂z_k`. A harmonic polynomial is determined
by the coefficients of the monomials of degree at most `1` in `x`. Hence the dimension of the space
`H(ι, l)` of the harmonic polynomials of degree `l` is the number of the exponents `b ∈ ℕ²ᵐ` of
degree `l` or `l - 1`, and the dimension of the fixed space of `g` is at most the number of those
exponents with `∏ k, ζ_k ^ (b(y_k) - b(z_k)) = 1`. This is the count of A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, §5.2.4.

* `TopComb.Harmonic.IsDiagonalization`, `TopComb.Harmonic.exists_isDiagonalization`: the
  coordinates;
* `TopComb.Harmonic.exponents`, `TopComb.Harmonic.weight`: the exponents and their weights;
* `TopComb.Harmonic.finrank_harmonics`: `dim H(ι, l)` is the number of the exponents;
* `TopComb.Harmonic.fixedHarmonics`, `TopComb.Harmonic.finrank_fixedHarmonics_le`: the fixed space
  of a rotation and the bound for its dimension;
* `TopComb.Harmonic.finrank_fixedHarmonics_signRot`: equality for the rotations with eigenvalues
  `±1`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Matrix Module Finset

namespace TopComb.Harmonic

/-! ### The Laplace operator in complex coordinates -/

section Complex

/-- The matrix of the coordinate change from the coordinates `x, y_k, z_k` of `ℂ²ᵐ⁺¹` with
`y_k = u_{k,0} + i u_{k,1}` and `z_k = u_{k,0} - i u_{k,1}`. -/
def coordMatrix (m : ℕ) : Matrix (Option (Fin m × Bool)) (Option (Fin m × Bool)) ℂ
  | none, none => 1
  | some p, some q => if p.1 = q.1 then
      (if p.2 then (if q.2 then Complex.I else -Complex.I) else 1) else 0
  | _, _ => 0

/-- The coefficients of the Laplace operator `∂²/∂x² + ∑ k, ∂²/∂y_k ∂z_k` in the coordinates
`x, y_k, z_k`. -/
def formMatrix (m : ℕ) : Matrix (Option (Fin m × Bool)) (Option (Fin m × Bool)) ℂ
  | none, none => 1
  | some p, some q => if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 / 2 else 0
  | _, _ => 0

/-- The eigenvalues of a rotation with the rotation numbers `ζ` on the coordinates `x, y_k, z_k`. -/
def eigenvalue {m : ℕ} (ζ : Fin m → ℂ) : Option (Fin m × Bool) → ℂ
  | none => 1
  | some p => if p.2 then ζ p.1 else (ζ p.1)⁻¹

theorem coordMatrix_mul (m : ℕ) :
    coordMatrix m * formMatrix m * (coordMatrix m)ᵀ = 1 := by
  ext (_ | ⟨k, a⟩) (_ | ⟨l, b⟩)
  · simp [Matrix.mul_apply, coordMatrix, formMatrix]
  · simp [Matrix.mul_apply, coordMatrix, formMatrix]
  · simp [Matrix.mul_apply, coordMatrix, formMatrix]
  · simp only [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
      coordMatrix, formMatrix, transpose_apply, Matrix.one_apply]
    cases a <;> cases b <;> simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
    all_goals by_cases h : k = l
    all_goals simp [h]
    · ring
    · ring_nf
      simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (σ : ι ≃ Option (Fin m × Bool))

/-- Coordinates in which the rotation `g` is diagonal with the eigenvalues `eigenvalue ζ` and the
Laplace operator has the coefficients `formMatrix m`: the matrix `A` has the eigenvectors of `g` as
columns. -/
structure IsDiagonalization (g : Matrix ι ι ℝ) (ζ : Fin m → ℂ) (A : Matrix ι ι ℂ) : Prop where
  form : A * (formMatrix m).submatrix σ σ * Aᵀ = 1
  eigen : g.map Complex.ofRealHom * A = A * diagonal fun i => eigenvalue ζ (σ i)

variable {σ}

/-- The matrix of the coordinate change for the index set `ι`. -/
theorem submatrix_coordMatrix_mul : (coordMatrix m).submatrix σ σ *
    (formMatrix m).submatrix σ σ * ((coordMatrix m).submatrix σ σ)ᵀ = 1 := by
  rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, coordMatrix_mul,
    submatrix_one_equiv]

/-- The rotation numbers of the element `exp Y`, `Y ∈ 𝔱`. -/
def torusAngle (σ : ι ≃ Option (Fin m × Bool)) (Y : Matrix ι ι ℝ) (k : Fin m) : ℝ :=
  Y (σ.symm (some (k, false))) (σ.symm (some (k, true)))

theorem map_mul_coordMatrix {Y : Matrix ι ι ℝ} (hY : Y ∈ BlockTorus.torusAlgebra σ) :
    Y.map Complex.ofRealHom * (coordMatrix m).submatrix σ σ =
      (coordMatrix m).submatrix σ σ * diagonal fun i => (σ i).elim 0 fun p => if p.2 then
        (torusAngle σ Y p.1 : ℂ) * Complex.I else -((torusAngle σ Y p.1 : ℂ) * Complex.I) := by
  ext i j
  obtain ⟨x, rfl⟩ := σ.symm.surjective i
  obtain ⟨y, rfl⟩ := σ.symm.surjective j
  rw [mul_diagonal, Matrix.mul_apply, sum_eq_single (BlockTorus.partner σ (σ.symm x))
    (fun k _ hk => by rw [map_apply, BlockTorus.apply_eq_zero hY hk, map_zero, zero_mul]) (by simp)]
  rcases x with _ | ⟨k, a⟩
  · have h : Y (σ.symm none) (BlockTorus.partner σ (σ.symm none)) = 0 := by
      rw [BlockTorus.partner]
      simpa using BlockTorus.skew_apply_self hY.1 (σ.symm none)
    rw [map_apply, h, map_zero, zero_mul]
    rcases y with _ | ⟨l, b⟩ <;> simp [coordMatrix]
  · have h1 : Y (σ.symm (some (k, true))) (σ.symm (some (k, false))) = -torusAngle σ Y k :=
      BlockTorus.skew_apply hY.1 _ _
    have h2 : Y (σ.symm (some (k, false))) (σ.symm (some (k, true))) = torusAngle σ Y k := rfl
    rcases y with _ | ⟨l, b⟩
    · cases a <;> simp [BlockTorus.partner, coordMatrix]
    · by_cases h : k = l
      · subst h
        cases a <;> cases b <;> simp [BlockTorus.partner, coordMatrix, h1, h2]
        all_goals ring_nf
        all_goals simp
      · cases a <;> simp [BlockTorus.partner, coordMatrix, h]

theorem isDiagonalization_exp {Y : Matrix ι ι ℝ} (hY : Y ∈ BlockTorus.torusAlgebra σ) :
    IsDiagonalization σ (NormedSpace.exp Y) (fun k => Complex.exp (torusAngle σ Y k * Complex.I))
      ((coordMatrix m).submatrix σ σ) := by
  refine ⟨submatrix_coordMatrix_mul, ?_⟩
  set A := (coordMatrix m).submatrix σ σ
  have hu : IsUnit A := IsUnit.of_mul_eq_one ((formMatrix m).submatrix σ σ * Aᵀ)
    (by rw [← mul_assoc]; exact submatrix_coordMatrix_mul)
  have hdet := (isUnit_iff_isUnit_det A).1 hu
  have h1 : (NormedSpace.exp Y).map Complex.ofRealHom =
      NormedSpace.exp (Y.map Complex.ofRealHom) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp (Complex.ofRealHom.mapMatrix (m := ι))
      (continuous_id.matrix_map Complex.continuous_ofReal) Y
  have h2 := map_mul_coordMatrix hY
  set D := diagonal fun i => (σ i).elim 0 fun p => if p.2 then
    (torusAngle σ Y p.1 : ℂ) * Complex.I else -((torusAngle σ Y p.1 : ℂ) * Complex.I)
  have h3 : Y.map Complex.ofRealHom = A * D * A⁻¹ := by
    rw [← h2, mul_nonsing_inv_cancel_right _ _ hdet]
  rw [h1, h3, Matrix.exp_conj _ _ hu, nonsing_inv_mul_cancel_right _ _ hdet, Matrix.exp_diagonal]
  congr 2
  ext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rcases σ i with _ | ⟨k, b⟩
  · simp [eigenvalue]
  · cases b <;> simp [eigenvalue, Complex.exp_neg]

/-- Every rotation is diagonalizable in coordinates in which the Laplace operator has the
coefficients `formMatrix m`. -/
theorem exists_isDiagonalization (σ : ι ≃ Option (Fin m × Bool))
    (g : specialOrthogonalGroup ι ℝ) :
    ∃ ζ A, IsDiagonalization σ (g : Matrix ι ι ℝ) ζ A ∧ ∀ k, ζ k ≠ 0 := by
  obtain ⟨B, hB, hBg⟩ := exists_skew_exp_eq g
  obtain ⟨R, hR⟩ := BlockTorus.exists_conj_mem_torusAlgebra σ hB
  have h := isDiagonalization_exp hR
  set A := (coordMatrix m).submatrix σ σ
  refine ⟨fun k => Complex.exp (torusAngle σ ((R : Matrix ι ι ℝ) * B * (R : Matrix ι ι ℝ)ᵀ) k *
    Complex.I), (R : Matrix ι ι ℝ)ᵀ.map Complex.ofRealHom * A, ⟨?_, ?_⟩,
    fun k => Complex.exp_ne_zero _⟩
  · have h1 := h.form
    have h2 : (R : Matrix ι ι ℝ)ᵀ.map Complex.ofRealHom *
        ((R : Matrix ι ι ℝ)ᵀ.map Complex.ofRealHom)ᵀ = 1 := by
      rw [← transpose_map, transpose_transpose, ← Matrix.map_mul, BlockTorus.coe_transpose_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [transpose_mul]
    calc _ = (R : Matrix ι ι ℝ)ᵀ.map Complex.ofRealHom * (A * (formMatrix m).submatrix σ σ * Aᵀ) *
          ((R : Matrix ι ι ℝ)ᵀ.map Complex.ofRealHom)ᵀ := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, h2]
  · have hu : IsUnit (R : Matrix ι ι ℝ) := IsUnit.of_mul_eq_one _ (BlockTorus.coe_mul_transpose R)
    have hinv : (R : Matrix ι ι ℝ)⁻¹ = (R : Matrix ι ι ℝ)ᵀ :=
      Matrix.inv_eq_right_inv (BlockTorus.coe_mul_transpose R)
    have h1 := h.eigen
    rw [← hinv, Matrix.exp_conj _ _ hu, hinv, hBg] at h1
    rw [mul_assoc, ← h1, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc,
      ← mul_assoc, BlockTorus.coe_transpose_mul, one_mul]

theorem IsDiagonalization.eq_one {g : Matrix ι ι ℝ} {A : Matrix ι ι ℂ}
    (h : IsDiagonalization σ g 1 A) : g = 1 := by
  have h1 : (diagonal fun i => eigenvalue (1 : Fin m → ℂ) (σ i)) = 1 := by
    rw [← diagonal_one]
    congr 1
    ext i
    rcases σ i with _ | ⟨k, b⟩
    · rfl
    · cases b <;> simp [eigenvalue]
  have h2 := h.eigen
  rw [h1, mul_one] at h2
  have h3 : g.map Complex.ofRealHom = 1 := by
    calc _ = g.map Complex.ofRealHom * (A * (formMatrix m).submatrix σ σ * Aᵀ) := by
          rw [h.form, mul_one]
      _ = 1 := by rw [← mul_assoc, ← mul_assoc, h2, h.form]
  ext i j
  have h4 := congrFun (congrFun h3 i) j
  rw [map_apply, Matrix.one_apply] at h4
  rw [Matrix.one_apply]
  split_ifs at h4 ⊢
  · exact Complex.ofReal_injective (h4.trans Complex.ofReal_one.symm)
  · exact Complex.ofReal_injective (h4.trans Complex.ofReal_zero.symm)

theorem isDiagonalization_signRot (e : Fin m → ℤˣ) :
    IsDiagonalization σ (BlockTorus.signRot σ e : Matrix ι ι ℝ) (fun k => ((e k : ℤ) : ℂ))
      ((coordMatrix m).submatrix σ σ) := by
  refine ⟨submatrix_coordMatrix_mul, ?_⟩
  have he (k : Fin m) : (((e k : ℤ) : ℂ))⁻¹ = (e k : ℤ) := by
    rcases Int.units_eq_one_or (e k) with h | h <;> simp [h]
  ext i j
  rw [mul_diagonal, submatrix_apply]
  change ((diagonal _ : Matrix ι ι ℝ).map _ * _ : Matrix ι ι ℂ) i j = _
  rw [diagonal_map (map_zero _), diagonal_mul, submatrix_apply, BlockTorus.block]
  rcases σ i with _ | ⟨k, a⟩ <;> rcases σ j with _ | ⟨l, b⟩
  · simp [coordMatrix, eigenvalue]
  · simp [coordMatrix]
  · simp [coordMatrix]
  · by_cases h : k = l
    · subst h
      cases b <;> simp [coordMatrix, eigenvalue, he, mul_comm]
    · simp [coordMatrix, h]

/-! ### Harmonic polynomials and their coefficients -/

/-- The exponents `b` of the monomials in the coordinates `y_k, z_k` of degree `l` or `l - 1`. -/
def exponents (m l : ℕ) : Finset (Fin m × Bool →₀ ℕ) :=
  univ.finsuppAntidiag l ∪ univ.finsuppAntidiag (l - 1)

theorem mem_exponents {l : ℕ} {b : Fin m × Bool →₀ ℕ} :
    b ∈ exponents m l ↔ b.degree = l ∨ b.degree = l - 1 := by
  simp [exponents, mem_finsuppAntidiag, Finsupp.degree_eq_sum]

/-- The eigenvalue of a rotation with the rotation numbers `ζ` on the monomial with exponent `b`. -/
def weight (ζ : Fin m → ℂ) (b : Fin m × Bool →₀ ℕ) : ℂ := ∏ q, eigenvalue ζ (some q) ^ b q

/-- The exponent of degree `l` with the entries `b` at the coordinates `y_k, z_k`. -/
def extendExponent (σ : ι ≃ Option (Fin m × Bool)) (l : ℕ) (b : Fin m × Bool →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (σ i).elim (l - b.degree) b

omit [DecidableEq ι] in
theorem prod_eigenvalue_extendExponent (ζ : Fin m → ℂ) (l : ℕ) (b : Fin m × Bool →₀ ℕ) :
    ∏ i, eigenvalue ζ (σ i) ^ extendExponent σ l b i = weight ζ b := by
  rw [Fintype.prod_equiv σ (fun i => eigenvalue ζ (σ i) ^ extendExponent σ l b i)
    (fun o => eigenvalue ζ o ^ o.elim (l - b.degree) b) fun _ => rfl, Fintype.prod_option]
  simp only [eigenvalue, one_pow, one_mul, weight, Option.elim_some]

omit [DecidableEq ι] in
theorem exists_eq_extendExponent {l : ℕ} {d : ι →₀ ℕ} (hd : d.degree = l)
    (h0 : d (σ.symm none) ≤ 1) : ∃ b ∈ exponents m l, d = extendExponent σ l b := by
  let b : Fin m × Bool →₀ ℕ := Finsupp.equivFunOnFinite.symm fun q => d (σ.symm (some q))
  have h1 : d (σ.symm none) + b.degree = l := by
    rw [← hd, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, ← σ.symm.sum_comp, Fintype.sum_option]
    rfl
  refine ⟨b, mem_exponents.2 (by omega), Finsupp.ext fun i => ?_⟩
  obtain ⟨x, rfl⟩ := σ.symm.surjective i
  rcases x with _ | q
  · simp only [extendExponent, Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.apply_symm_apply,
      Option.elim_none]
    omega
  · simp [extendExponent, b]

theorem coeff_subst_diagonal (w : ι → ℂ) (p : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (subst (diagonal w) p).coeff d = (∏ i, w i ^ d i) * p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]
  | monomial e a =>
    have h : subst (diagonal w) (monomial e a) = monomial e (a * ∏ i, w i ^ e i) := by
      rw [subst, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      have h1 (i : ι) : ∑ j, C (diagonal w i j) * X j = (C (w i) * X i : MvPolynomial ι ℂ) := by
        rw [sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ hj.symm, C_0, zero_mul])
          (by simp), diagonal_apply_eq]
      simp only [h1, mul_pow, prod_mul_distrib, ← C_pow, ← map_prod C]
      rw [← mul_assoc, ← C_mul, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with h2
    · rw [h2, mul_comm]
    · rw [mul_zero]

omit [DecidableEq ι] in
/-- A solution of the Laplace equation in the coordinates `x, y_k, z_k` is determined by the
coefficients of the monomials of degree at most `1` in `x`. -/
theorem eq_zero_of_coeff_extendExponent {l : ℕ} {F : MvPolynomial ι ℂ} (hF : F.IsHomogeneous l)
    (hL : secondOrder ((formMatrix m).submatrix σ σ) F = 0)
    (h : ∀ b ∈ exponents m l, F.coeff (extendExponent σ l b) = 0) : F = 0 := by
  have key (n : ℕ) : ∀ d : ι →₀ ℕ, d (σ.symm none) = n → F.coeff d = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro d hd
    by_cases hdl : d.degree = l
    swap
    · by_contra h1
      exact hdl (by rw [Finsupp.degree_eq_weight_one]; exact hF h1)
    by_cases hn : n ≤ 1
    · obtain ⟨b, hb, rfl⟩ := exists_eq_extendExponent (σ := σ) hdl (hd.trans_le hn)
      exact h b hb
    set x₀ := σ.symm none
    let e : ι →₀ ℕ := d - Finsupp.single x₀ 2
    have he : e + Finsupp.single x₀ 1 + Finsupp.single x₀ 1 = d := by
      rw [add_assoc, ← Finsupp.single_add]
      exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
    have hL' := congrArg (fun p : MvPolynomial ι ℂ => p.coeff e) hL
    simp only [secondOrder_apply, MvPolynomial.coeff_sum, coeff_C_mul, coeff_pderiv] at hL'
    have h2 (i j : ι) (hij : ¬ (i = x₀ ∧ j = x₀)) : (formMatrix m).submatrix σ σ i j = 0 ∨
        F.coeff (e + Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
      obtain ⟨x, rfl⟩ := σ.symm.surjective i
      obtain ⟨y, rfl⟩ := σ.symm.surjective j
      rcases x with _ | p <;> rcases y with _ | q
      · exact absurd ⟨rfl, rfl⟩ hij
      · exact Or.inl (by simp [formMatrix])
      · exact Or.inl (by simp [formMatrix])
      · refine Or.inr (ih (n - 2) (by omega) _ ?_)
        simp only [Finsupp.add_apply, e, Finsupp.tsub_apply, x₀, Finsupp.single_eq_same]
        rw [Finsupp.single_eq_of_ne (by simp), Finsupp.single_eq_of_ne (by simp), hd, add_zero,
          add_zero]
    rw [sum_eq_single x₀, sum_eq_single x₀, he] at hL'
    · have h3 : (formMatrix m).submatrix σ σ x₀ x₀ = 1 := by simp [x₀, formMatrix]
      rw [h3, one_mul] at hL'
      refine ((mul_eq_zero.1 hL').resolve_right (Nat.cast_add_one_ne_zero _) |> mul_eq_zero.1
        ).resolve_right (Nat.cast_add_one_ne_zero _)
    · intro j _ hj
      rcases h2 x₀ j fun h => hj h.2 with h | h <;> rw [h] <;> ring
    · simp
    · intro i _ hi
      refine sum_eq_zero fun j _ => ?_
      rcases h2 i j fun h => hi h.1 with h | h <;> rw [h] <;> ring
    · simp
  exact MvPolynomial.ext _ _ fun d => key _ d rfl

omit [DecidableEq ι] in
theorem map_subst (g : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial.map Complex.ofRealHom (subst g p) =
      subst (g.map Complex.ofRealHom) (MvPolynomial.map Complex.ofRealHom p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, subst_X, map_sum, map_X, map_C, map_apply]

omit [DecidableEq ι] in
theorem laplacian_map (p : MvPolynomial ι ℝ) :
    laplacian ι ℂ (MvPolynomial.map Complex.ofRealHom p) =
      MvPolynomial.map Complex.ofRealHom (laplacian ι ℝ p) := by
  simp only [laplacian_apply, map_sum, pderiv_map]

omit [Fintype ι] [DecidableEq ι] in
/-- Linearly independent real polynomials are linearly independent over `ℂ`. -/
theorem linearIndependent_map_ofReal {κ : Type*} [Fintype κ] {f : κ → MvPolynomial ι ℝ}
    (hf : LinearIndependent ℝ f) :
    LinearIndependent ℂ fun i => MvPolynomial.map Complex.ofRealHom (f i) := by
  refine Fintype.linearIndependent_iff.2 fun a ha => ?_
  have hzero (L : ℂ →ₗ[ℝ] ℝ) (i) : L (a i) = 0 := by
    refine Fintype.linearIndependent_iff.1 hf (fun i => L (a i)) ?_ i
    refine MvPolynomial.ext _ _ fun d => ?_
    have h1 := congrArg (fun p : MvPolynomial ι ℂ => L (p.coeff d)) ha
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, coeff_map, map_sum] at h1
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (h1.trans (map_zero L))
    rw [smul_eq_mul, smul_eq_mul, mul_comm (a i), mul_comm (L (a i)), Complex.ofRealHom_eq_coe,
      ← Complex.real_smul, map_smul, smul_eq_mul]
  exact fun i => Complex.ext (hzero Complex.reLm i) (hzero Complex.imLm i)

/-- Linearly independent harmonic polynomials `f i` of degree `l` with `g f = c f` for the rotation
`g` with the rotation numbers `ζ` are at most as many as the exponents `b ∈ B(m, l)` with weight
`ζᵇ = c`. -/
theorem card_le_card_weight {g : Matrix ι ι ℝ} {ζ : Fin m → ℂ} {A : Matrix ι ι ℂ}
    (hA : IsDiagonalization σ g ζ A) {l : ℕ} (c : ℝ) {κ : Type*} [Fintype κ]
    {f : κ → MvPolynomial ι ℝ} (hf : LinearIndependent ℝ f) (hmem : ∀ i, f i ∈ harmonics ι ℝ l)
    (hU : ∀ i, subst g (f i) = c • f i) :
    Fintype.card κ ≤ #{b ∈ exponents m l | weight ζ b = c} := by
  classical
  let G (i) : MvPolynomial ι ℂ := MvPolynomial.map Complex.ofRealHom (f i)
  let v (i) : {b ∈ exponents m l | weight ζ b = c} → ℂ := fun b =>
    (subst A (G i)).coeff (extendExponent σ l b.1)
  suffices h : LinearIndependent ℂ v by
    have h1 := h.fintype_card_le_finrank
    rwa [finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  refine Fintype.linearIndependent_iff.2 fun a ha => ?_
  let P : MvPolynomial ι ℂ := ∑ i, a i • G i
  have hG (i) : (G i).IsHomogeneous l := (hmem i).1.map _
  have hP : P.IsHomogeneous l := IsHomogeneous.sum _ _ _ fun i _ => by
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C ι (a i)).mul (hG i)
  have hgP : subst (g.map Complex.ofRealHom) P = (c : ℂ) • P := by
    simp only [P, map_sum, map_smul, smul_sum, G]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_subst, hU, smul_comm, smul_eq_C_mul (_ : MvPolynomial ι ℝ), map_mul, map_C,
      ← smul_eq_C_mul]
    rfl
  have hLP : laplacian ι ℂ P = 0 := by
    have h1 (i) : laplacian ι ℝ (f i) = 0 := (hmem i).2
    simp only [P, map_sum, map_smul, G, laplacian_map, h1, map_zero, smul_zero, sum_const_zero]
  have hD : subst (diagonal fun i => eigenvalue ζ (σ i)) (subst A P) = (c : ℂ) • subst A P := by
    rw [subst_subst, ← hA.eigen, ← subst_subst, hgP, map_smul]
  have hF : subst A P = 0 := by
    refine eq_zero_of_coeff_extendExponent (σ := σ) (isHomogeneous_subst A hP) ?_ fun b hb => ?_
    · rw [secondOrder_subst, hA.form, secondOrder_one, hLP, map_zero]
    · by_cases hw : weight ζ b = c
      · have h1 := congrFun ha ⟨b, mem_filter.2 ⟨hb, hw⟩⟩
        simp only [Finset.sum_apply, Pi.smul_apply, v, Pi.zero_apply] at h1
        simp only [P, map_sum, map_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
        exact h1
      · have h1 := congrArg (fun p : MvPolynomial ι ℂ => p.coeff (extendExponent σ l b)) hD
        simp only [coeff_subst_diagonal, MvPolynomial.coeff_smul, prod_eigenvalue_extendExponent,
          smul_eq_mul] at h1
        exact (mul_eq_mul_right_iff.1 h1).resolve_left hw
  have hP0 : P = 0 := by
    have h1 := congrArg (subst ((formMatrix m).submatrix σ σ * Aᵀ)) hF
    rwa [subst_subst, ← mul_assoc, hA.form, subst_one, map_zero] at h1
  exact Fintype.linearIndependent_iff.1 (linearIndependent_map_ofReal hf) a hP0

theorem exists_linearIndependent_of_submodule {M : Type*} [AddCommGroup M] [Module ℝ M]
    {H : Submodule ℝ M} [FiniteDimensional ℝ H] (U : Submodule ℝ H) :
    ∃ f : Fin (finrank ℝ U) → M, LinearIndependent ℝ f ∧ ∀ i, ∃ u ∈ U, f i = (u : M) :=
  let f := finBasis ℝ U
  ⟨fun i => (f i).1.1, (f.linearIndependent.map' U.subtype U.ker_subtype).map' H.subtype
    H.ker_subtype, fun i => ⟨(f i).1, (f i).2, rfl⟩⟩

/-- **The multiplicity of an eigenvalue on the spherical harmonics.** Let the rotation `g` have the
rotation numbers `ζ`. A space `U` of harmonic polynomials of degree `l` on which `g` acts as
multiplication by the real number `c` has at most the dimension of the number of exponents
`b ∈ B(m, l)` with weight `ζᵇ = c`. -/
theorem finrank_le_card_weight {g : Matrix ι ι ℝ} {ζ : Fin m → ℂ} {A : Matrix ι ι ℂ}
    (hA : IsDiagonalization σ g ζ A) {l : ℕ} (c : ℝ) (U : Submodule ℝ (harmonics ι ℝ l))
    (hU : ∀ f ∈ U, subst g (f : MvPolynomial ι ℝ) = c • (f : MvPolynomial ι ℝ)) :
    finrank ℝ U ≤ #{b ∈ exponents m l | weight ζ b = c} := by
  obtain ⟨f, hf, hfU⟩ := exists_linearIndependent_of_submodule U
  rw [← Fintype.card_fin (finrank ℝ U)]
  refine card_le_card_weight hA c hf (fun i => ?_) fun i => ?_
  · obtain ⟨u, -, hu⟩ := hfU i
    exact hu ▸ u.2
  · obtain ⟨u, hu, h⟩ := hfU i
    rw [h, hU u hu]

/-! ### The dimension of the space of spherical harmonics -/

theorem card_exponents (m : ℕ) {l : ℕ} (hl : 0 < l) :
    #(exponents m l) = Nat.multichoose (2 * m) l + Nat.multichoose (2 * m) (l - 1) := by
  rw [exponents, card_union_of_disjoint, card_finsuppAntidiag_nat_eq_multichoose,
    card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]
  refine Finset.disjoint_left.2 fun b h1 h2 => ?_
  have h3 := (mem_finsuppAntidiag.1 h1).1
  have h4 := (mem_finsuppAntidiag.1 h2).1
  omega

theorem card_exponents_zero (m : ℕ) : #(exponents m 0) = 1 := by
  rw [exponents, Nat.zero_sub, union_self, card_finsuppAntidiag_nat_eq_multichoose,
    Nat.multichoose_zero_right]

include σ in
omit [DecidableEq ι] in
theorem card_eq_of_equiv : Fintype.card ι = 2 * m + 1 := by
  rw [Fintype.card_congr σ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem pderiv_eq_zero_of_isHomogeneous_zero {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous 0)
    (i : ι) : pderiv i p = 0 := by
  rw [(totalDegree_eq_zero_iff_eq_C (p := p)).1 (Nat.le_zero.1 hp.totalDegree_le), pderiv_C]

include σ in
omit [DecidableEq ι] in
theorem card_exponents_le_finrank (l : ℕ) : #(exponents m l) ≤ finrank ℝ (harmonics ι ℝ l) := by
  have hn := card_eq_of_equiv (σ := σ)
  have hle (hl : l ≤ 1) : harmonics ι ℝ l = homogeneousSubmodule ι ℝ l := by
    refine inf_eq_left.2 fun p hp => ?_
    change laplacian ι ℝ p = 0
    rw [laplacian_apply]
    refine sum_eq_zero fun i _ => pderiv_eq_zero_of_isHomogeneous_zero ?_ i
    have h : (pderiv i p).IsHomogeneous (l - 1) := IsHomogeneous.pderiv hp
    rwa [Nat.sub_eq_zero_of_le hl] at h
  rcases l with _ | _ | l
  · rw [card_exponents_zero, hle zero_le_one, finrank_homogeneousSubmodule,
      Nat.multichoose_zero_right]
  · rw [zero_add, card_exponents m zero_lt_one, hle le_rfl, finrank_homogeneousSubmodule, hn]
    simp
  · have h := multichoose_le_finrank (ι := ι) (k := ℝ) l
    change _ ≤ finrank ℝ (harmonics ι ℝ (l + 2))
    rw [hn, Nat.multichoose_succ_succ, Nat.multichoose_succ_succ] at h
    rw [card_exponents m (by omega)]
    change _ + Nat.multichoose (2 * m) (l + 1) ≤ _
    omega

/-- The bound `finrank_le_card_weight` for the eigenspaces of the rotation `g` in the representation
on `H(ι, l)`, for the eigenvalues `c = ±1`. -/
theorem finrank_eqLocus_le {g : specialOrthogonalGroup ι ℝ} {ζ : Fin m → ℂ} {A : Matrix ι ι ℂ}
    (hA : IsDiagonalization σ (g : Matrix ι ι ℝ) ζ A) (l : ℕ) {c : ℝ} (hc : c * c = 1) :
    finrank ℝ (LinearMap.eqLocus (harmonicRep ι l g) (c • LinearMap.id)) ≤
      #{b ∈ exponents m l | weight ζ b = c} := by
  refine finrank_le_card_weight hA c _ fun f hf => ?_
  have h : subst (g : Matrix ι ι ℝ)ᵀ (f : MvPolynomial ι ℝ) = c • (f : MvPolynomial ι ℝ) :=
    congrArg (fun p : harmonics ι ℝ l => (p : MvPolynomial ι ℝ)) hf
  have h1 := congrArg (subst (g : Matrix ι ι ℝ)) h
  rw [subst_subst, BlockTorus.coe_transpose_mul, subst_one, map_smul] at h1
  conv_rhs => rw [h1]
  rw [smul_smul, hc, one_smul]

/-- The fixed space of the rotation `g ∈ SO(ι)` in the space `H(ι, l)` of the harmonic polynomials
of degree `l`. -/
def fixedHarmonics (l : ℕ) (g : specialOrthogonalGroup ι ℝ) : Submodule ℝ (harmonics ι ℝ l) :=
  LinearMap.eqLocus (harmonicRep ι l g) LinearMap.id

theorem mem_fixedHarmonics {l : ℕ} {g : specialOrthogonalGroup ι ℝ} {f : harmonics ι ℝ l} :
    f ∈ fixedHarmonics l g ↔ harmonicRep ι l g f = f := Iff.rfl

theorem finrank_fixedHarmonics_le {g : specialOrthogonalGroup ι ℝ} {ζ : Fin m → ℂ}
    {A : Matrix ι ι ℂ} (hA : IsDiagonalization σ (g : Matrix ι ι ℝ) ζ A) (l : ℕ) :
    finrank ℝ (fixedHarmonics l g) ≤ #{b ∈ exponents m l | weight ζ b = 1} := by
  have h := finrank_eqLocus_le hA l (one_mul (1 : ℝ))
  rwa [one_smul, Complex.ofReal_one] at h

include σ in
/-- The dimension of `H(ι, l)` for `ι` with `2m + 1` elements is the number of the exponents
`b ∈ B(m, l)`. -/
theorem finrank_harmonics (l : ℕ) : finrank ℝ (harmonics ι ℝ l) = #(exponents m l) := by
  refine le_antisymm ?_ (card_exponents_le_finrank (σ := σ) l)
  have h1 : (BlockTorus.signRot σ (1 : Fin m → ℤˣ) : Matrix ι ι ℝ) = 1 := by
    rw [← diagonal_one]
    change diagonal _ = _
    congr 1
    ext i
    rcases BlockTorus.block σ i with _ | k <;> simp
  have h := finrank_fixedHarmonics_le (isDiagonalization_signRot (σ := σ) (1 : Fin m → ℤˣ)) l
  have h2 : fixedHarmonics l (BlockTorus.signRot σ (1 : Fin m → ℤˣ)) = ⊤ := by
    rw [show BlockTorus.signRot σ (1 : Fin m → ℤˣ) = 1 from Subtype.ext h1]
    exact Submodule.eq_top_iff'.2 fun f => by rw [mem_fixedHarmonics, map_one]; rfl
  rw [h2, finrank_top] at h
  exact h.trans (card_filter_le _ _)

theorem eigenvalue_sign (e : Fin m → ℤˣ) (q : Fin m × Bool) :
    eigenvalue (fun k => ((e k : ℤ) : ℂ)) (some q) = (e q.1 : ℤ) := by
  rcases q with ⟨k, b⟩
  rcases Int.units_eq_one_or (e k) with h | h <;> cases b <;> simp [eigenvalue, h]

/-- The weights of the half turn with the signs `e` are the signs `∏ q, (e q)^(b q)`. -/
theorem weight_sign (e : Fin m → ℤˣ) (b : Fin m × Bool →₀ ℕ) :
    weight (fun k => ((e k : ℤ) : ℂ)) b = ((∏ q, e q.1 ^ b q : ℤˣ) : ℤ) := by
  simp only [weight, eigenvalue_sign]
  push_cast
  rfl

/-- **The fixed spaces of the half turns.** The dimension of the fixed space of the rotation
`signRot σ e` is the number of the exponents `b ∈ B(m, l)` with weight `eᵇ = 1`. -/
theorem finrank_fixedHarmonics_signRot (e : Fin m → ℤˣ) (l : ℕ) :
    finrank ℝ (fixedHarmonics l (BlockTorus.signRot σ e)) =
      #{b ∈ exponents m l | ∏ q, e q.1 ^ b q = 1} := by
  set g := BlockTorus.signRot σ e with hg
  have hA := isDiagonalization_signRot (σ := σ) e
  rw [← hg] at hA
  have hw (u : ℤˣ) (b : Fin m × Bool →₀ ℕ) :
      weight (fun k => ((e k : ℤ) : ℂ)) b = ((u : ℤ) : ℂ) ↔ ∏ q, e q.1 ^ b q = u := by
    rw [weight_sign, Int.cast_inj, Units.val_inj]
  have h1 := finrank_fixedHarmonics_le hA l
  have h2 := finrank_eqLocus_le hA l (c := -1) (by norm_num)
  have hf1 := filter_congr fun b (_ : b ∈ exponents m l) => hw 1 b
  have hf2 := filter_congr fun b (_ : b ∈ exponents m l) => hw (-1) b
  simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg] at hf1 hf2
  rw [hf1] at h1
  rw [Complex.ofReal_neg, Complex.ofReal_one, hf2] at h2
  refine le_antisymm h1 ?_
  have hgg : g * g = 1 := by
    refine Subtype.ext ?_
    change (diagonal _ * diagonal _ : Matrix ι ι ℝ) = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    rcases BlockTorus.block σ i with _ | k
    · exact one_mul _
    · change ((e k : ℤ) : ℝ) * (e k : ℤ) = 1
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hsup : fixedHarmonics l g ⊔
      LinearMap.eqLocus (harmonicRep ι l g) ((-1 : ℝ) • LinearMap.id) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun f => ?_
    have h3 : harmonicRep ι l g (harmonicRep ι l g f) = f := by
      rw [← mul_apply_eq_comp, ← map_mul, hgg, map_one]
      rfl
    refine Submodule.mem_sup.2 ⟨(1 / 2 : ℝ) • (f + harmonicRep ι l g f), ?_,
      (1 / 2 : ℝ) • (f - harmonicRep ι l g f), ?_, ?_⟩
    · rw [mem_fixedHarmonics, map_smul, map_add, h3, add_comm]
    · change harmonicRep ι l g ((1 / 2 : ℝ) • (f - harmonicRep ι l g f)) =
        (-1 : ℝ) • ((1 / 2 : ℝ) • (f - harmonicRep ι l g f))
      rw [map_smul, map_sub, h3]
      module
    · module
  have h4 := Submodule.finrank_add_le_finrank_add_finrank (fixedHarmonics l g)
    (LinearMap.eqLocus (harmonicRep ι l g) ((-1 : ℝ) • LinearMap.id))
  rw [hsup, finrank_top, finrank_harmonics (σ := σ)] at h4
  have h5 : #(exponents m l) = #{b ∈ exponents m l | ∏ q, e q.1 ^ b q = 1} +
      #{b ∈ exponents m l | ∏ q, e q.1 ^ b q = -1} := by
    rw [← card_filter_add_card_filter_not (fun b : Fin m × Bool →₀ ℕ => ∏ q, e q.1 ^ b q = 1)]
    congr 2
    exact filter_congr fun b _ => Int.units_ne_iff_eq_neg
  omega

end Complex

end TopComb.Harmonic
