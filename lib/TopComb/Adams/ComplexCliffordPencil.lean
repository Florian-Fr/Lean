module

public import TopComb.Adams.MatrixPencil

/-!
# Nonsingular complex pencils from two-by-two blocks

Each step doubles the matrix size and adds two real parameters. The two
adjoint products remain equal to a nonnegative multiple of the identity,
positive for nonzero parameters. Diagonal repetition then gives the lower
bound of Adams, Lax and Phillips for complex matrices of every positive size.
-/

@[expose] public section

noncomputable section

namespace TopComb.Adams

open Matrix Module
open scoped ComplexConjugate

namespace ComplexPencil

variable {ι : Type} [DecidableEq ι]

/-- Doubling with one additional complex coordinate. -/
def double (A : Matrix ι ι ℂ) (z : ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks A (-(conj z • 1)) (z • 1) Aᴴ

theorem double_add (A B : Matrix ι ι ℂ) (z w : ℂ) :
    double (A + B) (z + w) = double A z + double B w := by
  simp only [double, fromBlocks_add, conjTranspose_add, map_add, add_smul, neg_add]

theorem double_smul (r : ℝ) (A : Matrix ι ι ℂ) (z : ℂ) :
    double (r • A) (r • z) = r • double A z := by
  have hz : conj (r • z) = r • conj z := Complex.conjCLE.map_smul r z
  simp only [double, fromBlocks_smul, conjTranspose_smul, star_trivial, hz, smul_assoc,
    smul_neg]

private theorem double_diag (r : ℝ) :
    fromBlocks ((r : ℂ) • (1 : Matrix ι ι ℂ)) 0 0 ((r : ℂ) • (1 : Matrix ι ι ℂ)) =
      (r : ℂ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := by
  simpa using (fromBlocks_smul (r : ℂ) (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)
    (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).symm

variable [Fintype ι]

/-- The squared length of the new complex parameter adds to both products. -/
theorem double_products {A : Matrix ι ι ℂ} {r : ℝ}
    (h : Aᴴ * A = (r : ℂ) • 1) (h' : A * Aᴴ = (r : ℂ) • 1) (z : ℂ) :
    (double A z)ᴴ * double A z = ((r + Complex.normSq z : ℝ) : ℂ) • 1 ∧
    double A z * (double A z)ᴴ = ((r + Complex.normSq z : ℝ) : ℂ) • 1 := by
  have hc : conj z * z = (Complex.normSq z : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  simp only [double, fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_smul,
    conjTranspose_one, conjTranspose_conjTranspose, Complex.star_def, starRingEnd_self_apply,
    fromBlocks_multiply, h, h', neg_mul, mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, smul_smul, hc, Complex.mul_conj, neg_add_cancel,
    add_neg_cancel, ← add_smul, ← Complex.ofReal_add, and_self]
  rw [add_comm (Complex.normSq z) r, double_diag]

/-- A pencil with a positive scalar as both adjoint products away from zero. -/
def HasScalarProducts (a m : ℕ) : Prop :=
  ∃ L : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin a) (Fin a) ℂ, ∀ x,
    ∃ r : ℝ, 0 ≤ r ∧ (x ≠ 0 → 0 < r) ∧
      (L x)ᴴ * L x = (r : ℂ) • 1 ∧ L x * (L x)ᴴ = (r : ℂ) • 1

private theorem transport {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {a m : ℕ} (ha : Fintype.card ι = a) (hm : finrank ℝ E = m)
    (L : E →ₗ[ℝ] Matrix ι ι ℂ)
    (h : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ (x ≠ 0 → 0 < r) ∧
      (L x)ᴴ * L x = (r : ℂ) • 1 ∧ L x * (L x)ᴴ = (r : ℂ) • 1) :
    HasScalarProducts a m := by
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (Fin m → ℝ) E (by simp [hm])
  let f := Fintype.equivFinOfCardEq ha
  let g := Matrix.reindexAlgEquiv ℂ ℂ f
  refine ⟨(g.toLinearEquiv.restrictScalars ℝ).toLinearMap.comp
    (L.comp e.toLinearMap), fun x => ?_⟩
  obtain ⟨r, hr, hp, hh, hh'⟩ := h (e x)
  refine ⟨r, hr, fun hx => hp (fun h0 => hx (e.map_eq_zero_iff.mp h0)), ?_, ?_⟩
  · change (reindex f f (L (e x)))ᴴ * g (L (e x)) = _
    rw [conjTranspose_reindex]
    change g ((L (e x))ᴴ) * g (L (e x)) = _
    rw [← map_mul, hh, map_smul, map_one]
  · change g (L (e x)) * (reindex f f (L (e x)))ᴴ = _
    rw [conjTranspose_reindex]
    change g (L (e x)) * g ((L (e x))ᴴ) = _
    rw [← map_mul, hh', map_smul, map_one]

private theorem base : HasScalarProducts 1 2 := by
  let L : ℂ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun z => z • 1
      map_add' := fun x y => add_smul x y _
      map_smul' := fun r z => smul_assoc r z _ }
  apply transport (Fintype.card_fin 1) Complex.finrank_real_complex L
  intro z
  refine ⟨Complex.normSq z, Complex.normSq_nonneg _, fun h => Complex.normSq_pos.mpr h, ?_, ?_⟩
  · change (z • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ * (z • 1) = _
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  · change (z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * (z • 1)ᴴ = _
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, Complex.star_def, Complex.mul_conj]

/-- Each matrix doubling step uses both scalar product identities. -/
theorem HasScalarProducts.step {a m : ℕ} (h : HasScalarProducts a m) :
    HasScalarProducts (a + a) (m + 2) := by
  obtain ⟨L, hL⟩ := h
  let B : ((Fin m → ℝ) × ℂ) →ₗ[ℝ] Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℂ :=
    { toFun := fun p => double (L p.1) p.2
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, map_add, double_add]
      map_smul' := by
        intro r x
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, double_smul, RingHom.id_apply] }
  apply transport (by simp) (by rw [finrank_prod, finrank_pi, Fintype.card_fin,
    Complex.finrank_real_complex]) B
  rintro ⟨x,z⟩
  obtain ⟨r, hr, hp, hh, hh'⟩ := hL x
  refine ⟨r + Complex.normSq z, add_nonneg hr (Complex.normSq_nonneg _), ?_,
    double_products hh hh' z⟩
  intro hne
  by_cases hx : x = 0
  · have hz : z ≠ 0 := fun he => hne (Prod.ext hx he)
    exact add_pos_of_nonneg_of_pos hr (Complex.normSq_pos.mpr hz)
  · exact add_pos_of_pos_of_nonneg (hp hx) (Complex.normSq_nonneg z)

/-- Iteration starts at one complex scalar. -/
theorem hasScalarProducts_two_pow (v : ℕ) : HasScalarProducts (2 ^ v) (2 * v + 2) := by
  induction v with
  | zero => exact base
  | succ v ih =>
    rw [pow_succ, mul_two, show 2 * (v + 1) + 2 = (2 * v + 2) + 2 by omega]
    exact ih.step

theorem HasScalarProducts.hasComplexPencil {a m : ℕ} (h : HasScalarProducts a m) :
    HasComplexPencil a m := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun x hx => ?_⟩
  obtain ⟨r, _, hp, hh, -⟩ := hL x
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp hx).ne'
  exact Matrix.det_ne_zero_of_left_inverse (B := (r : ℂ)⁻¹ • (L x)ᴴ)
    (by rw [Matrix.smul_mul, hh, inv_smul_smul₀ hne])

end ComplexPencil

variable {a m : ℕ}

/-- Diagonal repetition multiplies the matrix size and preserves the number of parameters. -/
theorem HasComplexPencil.multiple (h : HasComplexPencil a m) (u : ℕ) :
    HasComplexPencil (a * u) m := by
  obtain ⟨L, hL⟩ := h
  let B : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin a × Fin u) (Fin a × Fin u) ℂ :=
    { toFun := fun x => blockDiagonal fun _ : Fin u => L x
      map_add' := by
        intro x y
        rw [map_add]
        exact blockDiagonal_add (fun _ => L x) (fun _ => L y)
      map_smul' := by
        intro r x
        rw [map_smul]
        exact blockDiagonal_smul r (fun _ => L x) }
  refine ⟨(Matrix.reindexLinearEquiv ℝ ℂ finProdFinEquiv finProdFinEquiv).toLinearMap.comp B,
    fun x hx => ?_⟩
  change (reindex finProdFinEquiv finProdFinEquiv
    (blockDiagonal (fun _ : Fin u => L x))).det ≠ 0
  rw [det_reindex_self, det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hL x hx)

/-- The lower bound of Adams, Lax and Phillips for complex matrices. -/
theorem hasComplexPencil_factorization (a : ℕ) : HasComplexPencil a (2 * a.factorization 2 + 2) := by
  have h := (ComplexPencil.hasScalarProducts_two_pow (a.factorization 2)).hasComplexPencil
  have h' := h.multiple (a / 2 ^ a.factorization 2)
  rw [Nat.ordProj_mul_ordCompl_eq_self] at h'
  exact h'

/-- Exact criterion when the real parameter dimension is even. -/
theorem hasComplexPencil_iff_of_even (ha : 0 < a) (hm : Even m) :
    HasComplexPencil a m ↔ m ≤ 2 * a.factorization 2 + 2 :=
  ⟨fun h => h.dim_le_of_even ha hm, (hasComplexPencil_factorization a).restrict⟩

/-- Exact criterion in every real dimension for complex matrices of odd size. -/
theorem hasComplexPencil_iff_of_odd_size (ha : Odd a) :
    HasComplexPencil a m ↔ m ≤ 2 :=
  ⟨fun h => h.dim_le_two_of_odd_size ha, fun h =>
    (hasComplexPencil_factorization a).restrict (by omega)⟩

/-- The largest even real dimension of a subspace of complex matrices containing
no nonzero singular matrix is twice the exponent of two in the size, plus two. -/
theorem even_dim_nonsingular_subspace_iff (ha : 0 < a) (hm : Even m) :
    (∃ V : Submodule ℝ (Matrix (Fin a) (Fin a) ℂ), finrank ℝ V = m ∧
      ∀ A ∈ V, A ≠ 0 → A.det ≠ 0) ↔ m ≤ 2 * a.factorization 2 + 2 :=
  (hasComplexPencil_iff_subspace ha).symm.trans (hasComplexPencil_iff_of_even ha hm)

/-- The largest real dimension for complex matrices of odd size is two. -/
theorem odd_size_nonsingular_subspace_iff (ha : Odd a) :
    (∃ V : Submodule ℝ (Matrix (Fin a) (Fin a) ℂ), finrank ℝ V = m ∧
      ∀ A ∈ V, A ≠ 0 → A.det ≠ 0) ↔ m ≤ 2 :=
  (hasComplexPencil_iff_subspace (a := a) (by obtain ⟨k, rfl⟩ := ha; omega)).symm.trans
    (hasComplexPencil_iff_of_odd_size ha)

end TopComb.Adams
