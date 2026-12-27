module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Eigenvalues of compressions

Let `T` be a symmetric operator on a finite-dimensional real or complex inner product space `E`, and
let `ι : F → E` be a linear isometry. The *compression* of `T` is the operator `ι* T ι` on `F`. Its
eigenvalues interlace those of `T`: in increasing order, with multiplicities, `λ_i(T) ≤ λ_i(ι* T ι)`
and in decreasing order `λ_i(ι* T ι) ≤ λ_i(T)`. The index `i` starts at `0`.

* `increasingEigenvalues`: the eigenvalues of a symmetric operator in increasing order. The
  decreasing order is `LinearMap.IsSymmetric.eigenvalues`;
* `add_mul_increasingEigenvalues_le`, `mul_eigenvalues_le_add_mul`: comparison of the eigenvalues
  of two operators from an inequality between the quadratic form of one of them and the form of the
  other one along a linear isometry;
* `increasingEigenvalues_le_compression`, `eigenvalues_compression_le`: the interlacing theorem for
  compressions;
* `increasingEigenvalues_add_le`, `eigenvalues_add_le_add_first`: Weyl's inequalities for
  `λ_i(S + T)` and the smallest, respectively largest, eigenvalue of one summand;
* `eigenvalues₀_conjTranspose_mul_mul_le` and `eigenvalues₀_rev_le_conjTranspose_mul_mul`: the
  interlacing theorem for the matrices `Sᴴ A S` with `Sᴴ S = 1`;
* `eigenvalues₀_add_le_add_first` and `eigenvalues₀_rev_add_le`: Weyl's inequalities for matrices.

The interlacing theorem for compressions is Theorem 2.5.1 of A. E. Brouwer, W. H. Haemers, *Spectra
of graphs*, Universitext, Springer, 2012, and Weyl's inequalities are Theorem 2.8.1 there. These are
Theorem 2.1 and Lemma 2.2 of A. Lew, *An eigenvalue interlacing approach to Garland's method*
(arXiv:2508.17279).
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.Laplacian

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The eigenvalues of a symmetric operator in increasing order, repeated by multiplicity. The
index starts at `0`. -/
def increasingEigenvalues {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (i : Fin (finrank 𝕜 E)) : ℝ :=
  hT.eigenvalues rfl i.rev

theorem increasingEigenvalues_monotone {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    Monotone (increasingEigenvalues hT) :=
  fun _ _ h => hT.eigenvalues_antitone rfl (Fin.rev_le_rev.2 h)

theorem eigenvalues_eq_increasingEigenvalues_rev {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (i : Fin (finrank 𝕜 E)) : hT.eigenvalues rfl i = increasingEigenvalues hT i.rev := by
  rw [increasingEigenvalues, Fin.rev_rev]

/-- The increasing eigenvalues depend only on the operator. -/
theorem increasingEigenvalues_congr {S T : E →ₗ[𝕜] E} (h : S = T) (hS : S.IsSymmetric)
    (hT : T.IsSymmetric) : increasingEigenvalues hS = increasingEigenvalues hT := by
  subst h; rfl

omit [FiniteDimensional 𝕜 F] in
/-- The dimension of the source of a linear isometry is at most that of the target. -/
theorem finrank_le_of_isometry (ι : F →ₗᵢ[𝕜] E) : finrank 𝕜 F ≤ finrank 𝕜 E :=
  LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective

/-! ### Comparison of quadratic forms along an isometry -/

variable {T : E →ₗ[𝕜] E} {S : F →ₗ[𝕜] F}

/-- Let `ι` be a linear isometry and `a, b ≥ 0`. If `c ‖x‖² + a ⟨T ι x, ι x⟩ ≤ b ⟨S x, x⟩` for all
`x`, then `c + a λ_i(T) ≤ b λ_i(S)` for the eigenvalues in increasing order. -/
theorem add_mul_increasingEigenvalues_le (hT : T.IsSymmetric) (hS : S.IsSymmetric) (ι : F →ₗᵢ[𝕜] E)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, c * ‖x‖ ^ 2 + a * RCLike.re ⟪T (ι x), ι x⟫ ≤ b * RCLike.re ⟪S x, x⟫)
    (i : Fin (finrank 𝕜 F)) :
    c + a * increasingEigenvalues hT (Fin.castLE (finrank_le_of_isometry ι) i) ≤
      b * increasingEigenvalues hS i := by
  have hle := finrank_le_of_isometry ι
  obtain ⟨V, hVdim, hVlow⟩ := hT.exists_submodule_forall_unit_eigenvalue_le_re_inner rfl
    (Fin.castLE hle i).rev
  have hU : (i.rev : ℕ) + 1 ≤ finrank 𝕜 (V.comap ι.toLinearMap) := by
    have h1 := Submodule.finrank_add_finrank_le_finrank_comap_add_finrank ι.toLinearMap V
    have h2 := i.2
    simp only [hVdim, Fin.val_rev, Fin.val_castLE] at h1 ⊢
    omega
  obtain ⟨x, hxV, hx1, hxle⟩ :=
    hS.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank rfl i.rev _ hU
  have h1 := h x
  rw [hx1, one_pow, mul_one] at h1
  have h2 := hVlow (ι x) hxV (by rw [ι.norm_map, hx1])
  calc _ ≤ c + a * RCLike.re ⟪T (ι x), ι x⟫ := by
        have := mul_le_mul_of_nonneg_left h2 ha
        rw [increasingEigenvalues]
        linarith
    _ ≤ b * RCLike.re ⟪S x, x⟫ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left hxle hb

/-- Let `ι` be a linear isometry and `a, b ≥ 0`. If `b ⟨S x, x⟩ ≤ c ‖x‖² + a ⟨T ι x, ι x⟩` for all
`x`, then `b λ_i(S) ≤ c + a λ_i(T)` for the eigenvalues in decreasing order. -/
theorem mul_eigenvalues_le_add_mul (hT : T.IsSymmetric) (hS : S.IsSymmetric) (ι : F →ₗᵢ[𝕜] E)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, b * RCLike.re ⟪S x, x⟫ ≤ c * ‖x‖ ^ 2 + a * RCLike.re ⟪T (ι x), ι x⟫)
    (i : Fin (finrank 𝕜 F)) :
    b * hS.eigenvalues rfl i ≤
      c + a * hT.eigenvalues rfl (Fin.castLE (finrank_le_of_isometry ι) i) := by
  obtain ⟨V, hVdim, hVlow⟩ := hS.exists_submodule_forall_unit_eigenvalue_le_re_inner rfl i
  obtain ⟨y, hyV, hy1, hyle⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue rfl
    (Fin.castLE (finrank_le_of_isometry ι) i) (V.map ι.toLinearMap)
    (by rw [← (Submodule.equivMapOfInjective _ ι.injective V).finrank_eq, hVdim]; simp)
  obtain ⟨x, hxV, rfl⟩ := Submodule.mem_map.1 hyV
  have hx1 : ‖x‖ = 1 := by rw [← ι.norm_map]; exact hy1
  have h1 := h x
  rw [hx1, one_pow, mul_one] at h1
  calc _ ≤ b * RCLike.re ⟪S x, x⟫ := mul_le_mul_of_nonneg_left (hVlow x hxV hx1) hb
    _ ≤ c + a * RCLike.re ⟪T (ι x), ι x⟫ := h1
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hyle ha
      exact add_le_add_right this c

/-! ### Compressions -/

/-- The compression `ι* T ι` of an operator `T` along a linear isometry `ι`. -/
def compression (ι : F →ₗᵢ[𝕜] E) (T : E →ₗ[𝕜] E) : F →ₗ[𝕜] F :=
  ι.toLinearMap.adjoint ∘ₗ T ∘ₗ ι.toLinearMap

theorem inner_compression (ι : F →ₗᵢ[𝕜] E) (T : E →ₗ[𝕜] E) (x y : F) :
    ⟪compression ι T x, y⟫ = ⟪T (ι x), ι y⟫ := LinearMap.adjoint_inner_left _ _ _

theorem isSymmetric_compression (ι : F →ₗᵢ[𝕜] E) (hT : T.IsSymmetric) :
    (compression ι T).IsSymmetric := fun x y => by
  rw [inner_compression, hT, ← inner_conj_symm, ← inner_compression, inner_conj_symm]

/-- **Interlacing for compressions**: `λ_i(T) ≤ λ_i(ι* T ι)` for the eigenvalues in increasing
order. -/
theorem increasingEigenvalues_le_compression (hT : T.IsSymmetric) (ι : F →ₗᵢ[𝕜] E)
    (i : Fin (finrank 𝕜 F)) :
    increasingEigenvalues hT (Fin.castLE (finrank_le_of_isometry ι) i) ≤
      increasingEigenvalues (isSymmetric_compression ι hT) i := by
  have h := add_mul_increasingEigenvalues_le hT (isSymmetric_compression ι hT) ι (c := 0)
    zero_le_one zero_le_one (fun x => by rw [inner_compression, zero_mul, zero_add]) i
  simpa using h

/-- **Interlacing for compressions**: `λ_i(ι* T ι) ≤ λ_i(T)` for the eigenvalues in decreasing
order. -/
theorem eigenvalues_compression_le (hT : T.IsSymmetric) (ι : F →ₗᵢ[𝕜] E) (i : Fin (finrank 𝕜 F)) :
    (isSymmetric_compression ι hT).eigenvalues rfl i ≤
      hT.eigenvalues rfl (Fin.castLE (finrank_le_of_isometry ι) i) := by
  have h := mul_eigenvalues_le_add_mul hT (isSymmetric_compression ι hT) ι (c := 0)
    zero_le_one zero_le_one (fun x => by rw [inner_compression, zero_mul, zero_add]) i
  simpa using h

/-! ### Weyl's inequalities -/

/-- **Weyl's inequality**: `λ_i(T) + λ_0(S) ≤ λ_i(T + S)` for the eigenvalues in increasing
order. -/
theorem increasingEigenvalues_add_le {S : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (i : Fin (finrank 𝕜 E)) :
    increasingEigenvalues hT i + increasingEigenvalues hS ⟨0, i.pos⟩ ≤
      increasingEigenvalues (hT.add hS) i :=
  hT.le_eigenvalues_add hS rfl (by simp only [Fin.val_rev]; omega)

/-- **Weyl's inequality**: `λ_i(T + S) ≤ λ_i(T) + λ_0(S)` for the eigenvalues in decreasing
order. -/
theorem eigenvalues_add_le_add_first {S : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (i : Fin (finrank 𝕜 E)) :
    (hT.add hS).eigenvalues rfl i ≤ hT.eigenvalues rfl i + hS.eigenvalues rfl ⟨0, i.pos⟩ :=
  hT.eigenvalues_add_le hS rfl (by simp)

/-! ### Matrices -/

section Matrix

open Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A matrix `S` with `Sᴴ S = 1` as a linear isometry of Euclidean spaces. -/
def isometryOfConjTransposeMul (S : Matrix J I 𝕜) (hS : Sᴴ * S = 1) :
    EuclideanSpace 𝕜 I →ₗᵢ[𝕜] EuclideanSpace 𝕜 J :=
  (toEuclideanLin S).isometryOfInner fun x y => by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same, hS, toLpLin_one,
      LinearMap.id_apply]

theorem isometryOfConjTransposeMul_apply (S : Matrix J I 𝕜) (hS : Sᴴ * S = 1)
    (x : EuclideanSpace 𝕜 I) : isometryOfConjTransposeMul S hS x = toEuclideanLin S x := rfl

theorem card_le_of_conjTranspose_mul_eq_one (S : Matrix J I 𝕜) (hS : Sᴴ * S = 1) :
    Fintype.card I ≤ Fintype.card J := by
  simpa using finrank_le_of_isometry (isometryOfConjTransposeMul S hS)

private theorem inner_conjTranspose_mul_mul {A : Matrix J J 𝕜} (hA : A.IsHermitian)
    (S : Matrix J I 𝕜) (hS : Sᴴ * S = 1) (x : EuclideanSpace 𝕜 I) :
    ⟪toEuclideanLin (Sᴴ * A * S) x, x⟫ = ⟪toEuclideanLin A (isometryOfConjTransposeMul S hS x),
      isometryOfConjTransposeMul S hS x⟫ := by
  rw [isSymmetric_toEuclideanLin_iff.2 (isHermitian_conjTranspose_mul_mul S hA),
    isSymmetric_toEuclideanLin_iff.2 hA, isometryOfConjTransposeMul_apply,
    inner_toEuclideanLin_toEuclideanLin]

/-- **Interlacing for compressions of matrices**: if `Sᴴ S = 1`, then `λ_i(Sᴴ A S) ≤ λ_i(A)` for the
eigenvalues in decreasing order (Theorem 2.1 of arXiv:2508.17279). -/
theorem eigenvalues₀_conjTranspose_mul_mul_le {A : Matrix J J 𝕜} (hA : A.IsHermitian)
    (S : Matrix J I 𝕜) (hS : Sᴴ * S = 1) (i : Fin (Fintype.card I)) :
    (isHermitian_conjTranspose_mul_mul S hA).eigenvalues₀ i ≤
      hA.eigenvalues₀ (Fin.castLE (card_le_of_conjTranspose_mul_eq_one S hS) i) :=
  LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
    (isSymmetric_toEuclideanLin_iff.2 hA) _ finrank_euclideanSpace finrank_euclideanSpace
    (isometryOfConjTransposeMul S hS) (inner_conjTranspose_mul_mul hA S hS) _ i

/-- **Interlacing for compressions of matrices**: if `Sᴴ S = 1`, then `λ_i(A) ≤ λ_i(Sᴴ A S)` for the
eigenvalues in increasing order (Theorem 2.1 of arXiv:2508.17279). The `i`-th eigenvalue in
increasing order is `eigenvalues₀ i.rev`. -/
theorem eigenvalues₀_rev_le_conjTranspose_mul_mul {A : Matrix J J 𝕜} (hA : A.IsHermitian)
    (S : Matrix J I 𝕜) (hS : Sᴴ * S = 1) (i : Fin (Fintype.card I)) :
    hA.eigenvalues₀ (Fin.castLE (card_le_of_conjTranspose_mul_eq_one S hS) i).rev ≤
      (isHermitian_conjTranspose_mul_mul S hA).eigenvalues₀ i.rev := by
  have hc := card_le_of_conjTranspose_mul_eq_one S hS
  have h := LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'
    (isSymmetric_toEuclideanLin_iff.2 hA)
    (isSymmetric_toEuclideanLin_iff.2 (isHermitian_conjTranspose_mul_mul S hA))
    finrank_euclideanSpace finrank_euclideanSpace
    (isometryOfConjTransposeMul S hS) (inner_conjTranspose_mul_mul hA S hS) hc i.rev
  refine le_trans (le_of_eq (congrArg _ (Fin.ext ?_))) h
  have := i.2
  simp only [Fin.val_rev, Fin.val_castLE, Fin.val_cast, Fin.val_addNat]
  omega

/-- **Weyl's inequality** for matrices: `λ_i(A + B) ≤ λ_i(A) + λ_0(B)` for the eigenvalues in
decreasing order (Lemma 2.2 of arXiv:2508.17279). -/
theorem eigenvalues₀_add_le_add_first {A B : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin (Fintype.card I)) :
    (hA.add hB).eigenvalues₀ i ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ ⟨0, i.pos⟩ := by
  have h := (isSymmetric_toEuclideanLin_iff.2 hA).eigenvalues_add_le
    (isSymmetric_toEuclideanLin_iff.2 hB) finrank_euclideanSpace (i := i) (j := ⟨0, i.pos⟩)
    (k := i) (by simp)
  refine le_trans (le_of_eq ?_) h
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr (map_add _ _ _) _ _ _) i

/-- **Weyl's inequality** for matrices: `λ_i(A) + λ_0(B) ≤ λ_i(A + B)` for the eigenvalues in
increasing order (Lemma 2.2 of arXiv:2508.17279). The `i`-th eigenvalue in increasing order is
`eigenvalues₀ i.rev`. -/
theorem eigenvalues₀_rev_add_le {A B : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin (Fintype.card I)) :
    hA.eigenvalues₀ i.rev + hB.eigenvalues₀ (Fin.rev ⟨0, i.pos⟩) ≤
      (hA.add hB).eigenvalues₀ i.rev := by
  have h := (isSymmetric_toEuclideanLin_iff.2 hA).le_eigenvalues_add
    (isSymmetric_toEuclideanLin_iff.2 hB) finrank_euclideanSpace (i := i.rev)
    (j := Fin.rev ⟨0, i.pos⟩) (k := i.rev) (by simp only [Fin.val_rev]; omega)
  refine le_trans h (le_of_eq ?_)
  exact (congrFun (LinearMap.IsSymmetric.eigenvalues_congr (map_add _ _ _) _ _ _) i.rev).symm

end Matrix

end TopComb.Laplacian
