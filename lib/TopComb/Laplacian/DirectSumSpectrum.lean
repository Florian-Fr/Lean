module

public import TopComb.Laplacian.Compression
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The spectrum of a direct sum

Let `E i` be finitely many finite-dimensional inner product spaces with operators `T i`. The direct
sum of the operators acts on the orthogonal sum `PiLp 2 E` of the spaces.

* `directSum T`: the direct sum of the operators, `inner_directSum`, `isSymmetric_directSum`;
* `charpoly_blockDiagonal'`, `charpoly_directSum`: the characteristic polynomial of a block diagonal
  matrix, and of a direct sum, is the product of the characteristic polynomials;
* `roots_charpoly_directSum`: the multiset of the eigenvalues of the direct sum is the sum of the
  multisets of the eigenvalues of the summands;
* `eigenvalueCount T c`: the number of eigenvalues `λ ≤ c` of a real operator, with algebraic
  multiplicities; `eigenvalueCount_directSum`: these numbers are added in a direct sum;
* `localToGlobal`, `eigenvalues₀_localToGlobal_le`, `eigenvalues₀_rev_le_localToGlobal`: the local
  to global principle for matrices.

The local to global principle is Lemma 1.5 of A. Lew, *An eigenvalue interlacing approach to
Garland's method* (arXiv:2508.17279). Let `A i` be subsets of a finite set `I`, let `M i` be
symmetric matrices with rows and columns indexed by `A i`, and let `s i : A i → ℝ` be functions with
`∑_{i, σ ∈ A i} s i σ ^ 2 = 1` for all `σ ∈ I`. Then the eigenvalues of the matrix with the entries
`∑_{i, σ, τ ∈ A i} s i σ * s i τ * M i σ τ` interlace the eigenvalues of the direct sum of the
`M i`.
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace TopComb.Laplacian

/-! ### Block diagonal matrices -/

section Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {R : Type*} [CommRing R]

/-- The determinant of a block diagonal matrix with blocks of any sizes. -/
theorem det_blockDiagonal' (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : m i ≃ {x : Σ i, m i // x.1 = i} := Equiv.ofBijective (fun j => ⟨⟨i, j⟩, rfl⟩)
    ⟨fun j j' h => by simpa using h, by rintro ⟨⟨_, j⟩, rfl⟩; exact ⟨j, rfl⟩⟩
  rw [← Matrix.det_submatrix_equiv_self e]
  exact congrArg _ (Matrix.ext fun j j' => Matrix.blockDiagonal'_apply_eq M i j j')

/-- The characteristic polynomial of a block diagonal matrix is the product of the characteristic
polynomials of the blocks. -/
theorem charpoly_blockDiagonal' (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  simp_rw [Matrix.charpoly]
  rw [← det_blockDiagonal']
  refine congrArg _ (Matrix.ext ?_)
  rintro ⟨i, j⟩ ⟨i', j'⟩
  by_cases h : i = i'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.charmatrix_apply, Matrix.charmatrix_apply,
      Matrix.blockDiagonal'_apply_eq, Matrix.diagonal_apply, Matrix.diagonal_apply]
    simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.charmatrix_apply_ne _ _ _ (by simp [h]),
      Matrix.blockDiagonal'_apply_ne _ _ _ h, C_0, neg_zero]

end Block

/-! ### Direct sums of operators -/

section Operator

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace 𝕜 (E i)]

/-- The direct sum of the operators `T i`, on the orthogonal sum of the spaces `E i`. -/
def directSum (T : ∀ i, E i →ₗ[𝕜] E i) : PiLp 2 E →ₗ[𝕜] PiLp 2 E :=
  (WithLp.linearEquiv 2 𝕜 (∀ i, E i)).symm.conj (LinearMap.piMap T)

omit [Fintype ι] in
@[simp] theorem directSum_apply (T : ∀ i, E i →ₗ[𝕜] E i) (x : PiLp 2 E) (i : ι) :
    directSum T x i = T i (x i) := rfl

theorem inner_directSum (T : ∀ i, E i →ₗ[𝕜] E i) (x y : PiLp 2 E) :
    inner 𝕜 (directSum T x) y = ∑ i, inner 𝕜 (T i (x i)) (y i) := PiLp.inner_apply _ _

theorem isSymmetric_directSum {T : ∀ i, E i →ₗ[𝕜] E i} (hT : ∀ i, (T i).IsSymmetric) :
    (directSum T).IsSymmetric := fun x y => by
  rw [inner_directSum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => hT i _ _

variable [∀ i, FiniteDimensional 𝕜 (E i)]

/-- The characteristic polynomial of a direct sum is the product of the characteristic polynomials
of the summands. -/
theorem charpoly_directSum (T : ∀ i, E i →ₗ[𝕜] E i) :
    (directSum T).charpoly = ∏ i, (T i).charpoly := by
  classical
  let b := fun i => Module.finBasis 𝕜 (E i)
  rw [directSum, LinearEquiv.charpoly_conj, ← LinearMap.charpoly_toMatrix _ (Pi.basis b)]
  simp_rw [← LinearMap.charpoly_toMatrix _ (b _)]
  rw [← charpoly_blockDiagonal']
  refine congrArg _ (Matrix.ext ?_)
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [LinearMap.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, LinearMap.coe_piMap,
    Pi.map_apply]
  by_cases h : i = i'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq, LinearMap.toMatrix_apply, Pi.single_eq_same]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Pi.single_eq_of_ne h, map_zero, map_zero,
      Finsupp.zero_apply]

/-- The eigenvalues of a direct sum, with multiplicities, are those of the summands. -/
theorem roots_charpoly_directSum (T : ∀ i, E i →ₗ[𝕜] E i) :
    (directSum T).charpoly.roots = ∑ i, (T i).charpoly.roots := by
  rw [charpoly_directSum, roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
    (LinearMap.charpoly_monic _).ne_zero)]
  rfl

end Operator

/-! ### The number of eigenvalues below a bound -/

section Count

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E}

/-- The number of eigenvalues `λ ≤ c` of a real operator, counted with multiplicities as roots of
the characteristic polynomial. -/
def eigenvalueCount (T : E →ₗ[ℝ] E) (c : ℝ) : ℕ := T.charpoly.roots.countP (· ≤ c)

theorem eigenvalueCount_mono (T : E →ₗ[ℝ] E) {c c' : ℝ} (h : c ≤ c') :
    eigenvalueCount T c ≤ eigenvalueCount T c' := by
  rw [eigenvalueCount, eigenvalueCount, Multiset.countP_eq_card_filter,
    Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ hb => hb.trans h)

/-- The number of eigenvalues `λ ≤ c` is the number of indices `i` with `λ_i ≤ c` in the increasing
enumeration. -/
theorem eigenvalueCount_eq_card (hT : T.IsSymmetric) (c : ℝ) :
    eigenvalueCount T c = Finset.card {i | increasingEigenvalues hT i ≤ c} := by
  rw [eigenvalueCount, hT.roots_charpoly_eq_eigenvalues rfl, Multiset.countP_map,
    ← Finset.filter_val, Finset.card_val]
  refine Finset.card_equiv Fin.revPerm fun i => ?_
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ, increasingEigenvalues, Fin.revPerm_apply,
    Fin.rev_rev]
  rfl

/-- `λ_i ≤ c` if and only if more than `i` eigenvalues are at most `c`. The index starts at `0`. -/
theorem increasingEigenvalues_le_iff (hT : T.IsSymmetric) (i : Fin (finrank ℝ E)) (c : ℝ) :
    increasingEigenvalues hT i ≤ c ↔ (i : ℕ) < eigenvalueCount T c := by
  rw [eigenvalueCount_eq_card hT]
  constructor
  · intro h
    have h1 : Finset.Iic i ⊆ Finset.univ.filter fun j => increasingEigenvalues hT j ≤ c :=
      fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (increasingEigenvalues_monotone hT (Finset.mem_Iic.1 hj)).trans h⟩
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iic] at h2
    omega
  · intro h
    by_contra h1
    have h2 : (Finset.univ.filter fun j => increasingEigenvalues hT j ≤ c) ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra h3
      exact h1 ((increasingEigenvalues_monotone hT (not_lt.1 h3)).trans (Finset.mem_filter.1 hj).2)
    have h3 := Finset.card_le_card h2
    rw [Fin.card_Iio] at h3
    omega

/-- No eigenvalue is at most `c` if and only if all eigenvalues are greater than `c`. -/
theorem eigenvalueCount_eq_zero_iff (T : E →ₗ[ℝ] E) (c : ℝ) :
    eigenvalueCount T c = 0 ↔ ∀ ν, End.HasEigenvalue T ν → c < ν := by
  rw [eigenvalueCount, Multiset.countP_eq_zero]
  refine forall_congr' fun ν => ?_
  rw [mem_roots (LinearMap.charpoly_monic _).ne_zero, not_le,
    ← End.hasEigenvalue_iff_isRoot_charpoly]

/-- The dimension of the kernel is the number of indices with `λ_i = 0`. -/
theorem finrank_ker_eq_card (hT : T.IsSymmetric) :
    finrank ℝ (LinearMap.ker T) = Finset.card {i | increasingEigenvalues hT i = 0} := by
  rw [← End.eigenspace_zero]
  have h := hT.card_filter_eigenvalues_eq rfl (0 : ℝ)
  rw [← h]
  refine Finset.card_equiv Fin.revPerm fun i => ?_
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ, increasingEigenvalues, Fin.revPerm_apply,
    Fin.rev_rev]
  rfl

/-- **The numbers of eigenvalues are added in a direct sum.** -/
theorem eigenvalueCount_directSum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] (T : ∀ i, E i →ₗ[ℝ] E i) (c : ℝ) :
    eigenvalueCount (directSum T) c = ∑ i, eigenvalueCount (T i) c := by
  rw [eigenvalueCount, roots_charpoly_directSum, ← Multiset.coe_countPAddMonoidHom, map_sum]
  rfl

end Count

/-! ### The local to global principle for matrices -/

section LocalToGlobal

open Matrix

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] {A : ι → Finset I}
  (s : ∀ i, A i → ℝ) (M : ∀ i, Matrix (A i) (A i) ℝ)

/-- The matrix with the entries `∑_{i, σ, τ ∈ A i} s i σ * s i τ * M i σ τ`, glued from matrices
with rows and columns in the sets `A i`. -/
def localToGlobal : Matrix I I ℝ := Matrix.of fun σ τ => ∑ i,
  if h : σ ∈ A i ∧ τ ∈ A i then s i ⟨σ, h.1⟩ * s i ⟨τ, h.2⟩ * M i ⟨σ, h.1⟩ ⟨τ, h.2⟩ else 0

/-- The matrix with the entries `s i σ` in the row `(i, σ)` and the column `σ`. -/
def localization : Matrix (Σ i, A i) I ℝ :=
  Matrix.of fun p τ => if (p.2 : I) = τ then s p.1 p.2 else 0

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem localization_apply (i : ι) (ρ : A i) (τ : I) :
    localization s ⟨i, ρ⟩ τ = if (ρ : I) = τ then s i ρ else 0 := rfl

omit [DecidableEq ι] [Fintype I] in
/-- The columns of `localization s` are orthonormal if `∑_{i, σ ∈ A i} s i σ ^ 2 = 1`. -/
theorem localization_conjTranspose_mul_self
    (hs : ∀ σ, (∑ i, if h : σ ∈ A i then s i ⟨σ, h⟩ ^ 2 else 0) = 1) :
    (localization s)ᴴ * localization s = 1 := by
  ext σ τ
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left rfl, ← hs σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨σ, h⟩]
      · simp [localization, sq]
      · intro ρ _ hρ
        have : (ρ : I) ≠ σ := fun h' => hρ (Subtype.ext h')
        simp [localization, this]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    · refine Finset.sum_eq_zero fun ρ _ => ?_
      have : (ρ : I) ≠ σ := fun h' => h (h' ▸ ρ.2)
      simp [localization, this]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : (ρ : I) = σ
    · have : (ρ : I) ≠ τ := h1 ▸ h
      simp [localization, this]
    · simp [localization, h1]

omit [Fintype I] in
/-- The glued matrix is the compression `Sᴴ (⊕ M i) S` of the direct sum. -/
theorem localToGlobal_eq :
    localToGlobal s M = (localization s)ᴴ * blockDiagonal' M * localization s := by
  ext σ τ
  have h1 : ∀ (i : ι) (ρ' : A i), ((localization s)ᴴ * blockDiagonal' M) σ ⟨i, ρ'⟩ =
      if h : σ ∈ A i then s i ⟨σ, h⟩ * M i ⟨σ, h⟩ ρ' else 0 := by
    intro i ρ'
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · split_ifs with h
      · rw [Finset.sum_eq_single ⟨σ, h⟩]
        · simp [localization, blockDiagonal'_apply_eq]
        · intro ρ _ hρ
          have : (ρ : I) ≠ σ := fun h' => hρ (Subtype.ext h')
          simp [localization, this]
        · exact fun h' => absurd (Finset.mem_univ _) h'
      · refine Finset.sum_eq_zero fun ρ _ => ?_
        have : (ρ : I) ≠ σ := fun h' => h (h' ▸ ρ.2)
        simp [localization, this]
    · intro j _ hj
      exact Finset.sum_eq_zero fun ρ _ => by rw [blockDiagonal'_apply_ne _ _ _ hj, mul_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  rw [localToGlobal, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [h1]
  by_cases hτ : τ ∈ A i
  · rw [Finset.sum_eq_single ⟨τ, hτ⟩]
    · by_cases hσ : σ ∈ A i
      · rw [dite_eq_left ⟨hσ, hτ⟩, dite_eq_left hσ, localization_apply, ite_eq_left rfl]
        ring
      · simp [hσ]
    · intro ρ _ hρ
      have : (ρ : I) ≠ τ := fun h' => hρ (Subtype.ext h')
      simp [localization, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [dite_eq_right fun h => hτ h.2]
    refine (Finset.sum_eq_zero fun ρ _ => ?_).symm
    have : (ρ : I) ≠ τ := fun h' => hτ (h' ▸ ρ.2)
    simp [localization, this]

variable {s M}

omit [Fintype ι] [Fintype I] [DecidableEq I] in
theorem isHermitian_blockDiagonal' (hM : ∀ i, (M i).IsHermitian) :
    (blockDiagonal' M).IsHermitian := by
  rw [IsHermitian, blockDiagonal'_conjTranspose]
  exact congrArg _ (funext hM)

omit [Fintype I] in
theorem isHermitian_localToGlobal (hM : ∀ i, (M i).IsHermitian) :
    (localToGlobal s M).IsHermitian := by
  rw [localToGlobal_eq]
  exact isHermitian_conjTranspose_mul_mul _ (isHermitian_blockDiagonal' hM)

/-- **The local to global principle** (Lemma 1.5 of arXiv:2508.17279), for the eigenvalues in
decreasing order: the `k`-th eigenvalue of the glued matrix is at most the `k`-th eigenvalue of the
direct sum of the local matrices. -/
theorem eigenvalues₀_localToGlobal_le (hM : ∀ i, (M i).IsHermitian)
    (hs : ∀ σ, (∑ i, if h : σ ∈ A i then s i ⟨σ, h⟩ ^ 2 else 0) = 1)
    (k : Fin (Fintype.card I)) :
    (isHermitian_localToGlobal (s := s) hM).eigenvalues₀ k ≤
      (isHermitian_blockDiagonal' hM).eigenvalues₀ (Fin.castLE
        (card_le_of_conjTranspose_mul_eq_one _ (localization_conjTranspose_mul_self s hs)) k) := by
  have h := eigenvalues₀_conjTranspose_mul_mul_le (isHermitian_blockDiagonal' hM) _
    (localization_conjTranspose_mul_self s hs) k
  simpa only [← localToGlobal_eq] using h

/-- **The local to global principle** (Lemma 1.5 of arXiv:2508.17279), for the eigenvalues in
increasing order: the `k`-th eigenvalue of the glued matrix is at least the `k`-th eigenvalue of the
direct sum of the local matrices. The `k`-th eigenvalue in increasing order is
`eigenvalues₀ k.rev`. -/
theorem eigenvalues₀_rev_le_localToGlobal (hM : ∀ i, (M i).IsHermitian)
    (hs : ∀ σ, (∑ i, if h : σ ∈ A i then s i ⟨σ, h⟩ ^ 2 else 0) = 1)
    (k : Fin (Fintype.card I)) :
    (isHermitian_blockDiagonal' hM).eigenvalues₀ (Fin.castLE
        (card_le_of_conjTranspose_mul_eq_one _ (localization_conjTranspose_mul_self s hs)) k).rev ≤
      (isHermitian_localToGlobal (s := s) hM).eigenvalues₀ k.rev := by
  have h := eigenvalues₀_rev_le_conjTranspose_mul_mul (isHermitian_blockDiagonal' hM) _
    (localization_conjTranspose_mul_self s hs) k
  simpa only [← localToGlobal_eq] using h

end LocalToGlobal

end TopComb.Laplacian
