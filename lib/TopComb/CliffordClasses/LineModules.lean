module

public import TopComb.ChernCharacter.OrthogonalSums
public import TopComb.CliffordClasses.OddFamilies
public import TopComb.CliffordClasses.Bundles

/-!
# The Clifford bundle `ℂ ⊕ L` of a complex line bundle

* `ComplexProjectionBundle.realify`: the real bundle that underlies a complex vector bundle;
* `ComplexProjectionBundle.HasRank.exists_unit`: a line bundle is spanned by a unit vector at each
  point;
* `CliffordBundle.colMat`: the column of the coordinates of a vector;
* `CliffordBundle.lineModule`: **the Clifford bundle** `Λ(L) = ℂ ⊕ L` for the real bundle that
  underlies a line bundle `L`, with the multiplication `c(v)(z, w) = (⟨v, w⟩, z v)`.
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

namespace TopComb

namespace ComplexProjectionBundle

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- **The real vector bundle that underlies a complex vector bundle.** -/
def realify (E : ComplexProjectionBundle X V) : ProjectionBundle X V where
  pr := ⟨fun x ↦ (E.pr x).restrictScalars ℝ,
    (ContinuousLinearMap.continuous_restrictScalars ℝ).comp E.pr.continuous⟩
  idem := E.idem
  symm x v w := congrArg Complex.re (E.symm x v w)

@[simp] theorem realify_pr (E : ComplexProjectionBundle X V) (x : X) (v : V) :
    E.realify.pr x v = E.pr x v := rfl

theorem realify_pullback (E : ComplexProjectionBundle X V) (g : C(Y, X)) :
    (E.pullback g).realify = E.realify.pullback g := rfl

/-- The rank of the underlying real bundle. -/
theorem HasRank.realify {E : ComplexProjectionBundle X V} {r : ℕ} (h : E.HasRank r) :
    E.realify.HasRank (2 * r) := fun x ↦ by
  rw [← h x]
  exact finrank_real_of_complex (E.fiber x)

/-- A line bundle is spanned by a unit vector at each point. -/
theorem HasRank.exists_unit {L : ComplexProjectionBundle X V} (hL : L.HasRank 1) (x : X) :
    ∃ e : V, ‖e‖ = 1 ∧ ∀ v, L.pr x v = inner ℂ e v • e := by
  obtain ⟨⟨e, he⟩, h₀, h⟩ := finrank_eq_one_iff'.1 (hL x)
  have h₀' : e ≠ 0 := fun h' ↦ h₀ (Subtype.ext h')
  have hn : (‖e‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h₀')
  refine ⟨(‖e‖ : ℂ)⁻¹ • e, ?_, fun v ↦ ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h₀')]
  · obtain ⟨c, hc⟩ := h ⟨L.pr x v, L.pr_mem x v⟩
    have hc' : L.pr x v = c • e := (congrArg Subtype.val hc).symm
    have h₁ : inner ℂ e (L.pr x v) = inner ℂ e v := by rw [← L.symm, L.mem_fiber.1 he]
    rw [hc', inner_smul_right, inner_self_eq_norm_sq_to_K] at h₁
    rw [inner_smul_left, ← h₁, smul_smul, hc', map_inv₀, Complex.conj_ofReal]
    congr 1
    change c = (‖e‖ : ℂ)⁻¹ * (c * (‖e‖ : ℂ) ^ 2) * (‖e‖ : ℂ)⁻¹
    field_simp

end ComplexProjectionBundle

namespace CliffordBundle

variable {X V κ : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype κ] (b : OrthonormalBasis κ ℂ V)

/-- The column of the coordinates of a vector. -/
def colMat : V →ₗ[ℂ] Matrix κ Unit ℂ where
  toFun v := .of fun i _ ↦ inner ℂ (b i) v
  map_add' _ _ := Matrix.ext fun _ _ ↦ inner_add_right _ _ _
  map_smul' _ _ := Matrix.ext fun _ _ ↦ inner_smul_right _ _ _

theorem continuous_colMat : Continuous (colMat b) :=
  continuous_matrix fun _ _ ↦ continuous_const.inner continuous_id

theorem conjTranspose_colMat_mul (v w : V) :
    (colMat b v)ᴴ * colMat b w = (inner ℂ v w) • (1 : Matrix Unit Unit ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Subsingleton.elim i j, one_apply_eq, smul_eq_mul,
    mul_one, ← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) (inner_conj_symm v (b k))

/-- The matrices of the projections onto the fibres. -/
def prMat (L : ComplexProjectionBundle X V) (x : X) : Matrix κ κ ℂ :=
  .of fun i j ↦ inner ℂ (b i) (L.pr x (b j))

theorem continuous_prMat (L : ComplexProjectionBundle X V) : Continuous (prMat b L) :=
  continuous_matrix fun _ _ ↦ continuous_const.inner (L.pr.continuous.clm_apply continuous_const)

theorem prMat_conjTranspose (L : ComplexProjectionBundle X V) (x : X) :
    (prMat b L x)ᴴ = prMat b L x := Matrix.ext fun i j ↦ by
  change star (inner ℂ (b j) (L.pr x (b i))) = inner ℂ (b i) (L.pr x (b j))
  rw [← L.symm]
  exact inner_conj_symm _ _

theorem prMat_mul_colMat (L : ComplexProjectionBundle X V) (x : X) (v : V) :
    prMat b L x * colMat b v = colMat b (L.pr x v) := Matrix.ext fun i j ↦ by
  rw [Matrix.mul_apply]
  change ∑ k, inner ℂ (b i) (L.pr x (b k)) * inner ℂ (b k) v = inner ℂ (b i) (L.pr x v)
  rw [← L.symm, ← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← L.symm]

theorem conjTranspose_colMat_mul_prMat (L : ComplexProjectionBundle X V) (x : X) (v : V) :
    (colMat b v)ᴴ * prMat b L x = (colMat b (L.pr x v))ᴴ := by
  rw [← prMat_mul_colMat, conjTranspose_mul, prMat_conjTranspose]

/-- The projection onto a line. -/
theorem prMat_eq_of_unit {L : ComplexProjectionBundle X V} {x : X} {e : V}
    (h : ∀ v, L.pr x v = inner ℂ e v • e) : prMat b L x = colMat b e * (colMat b e)ᴴ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_unique]
  change inner ℂ (b i) (L.pr x (b j)) = inner ℂ (b i) e * star (inner ℂ (b j) e)
  rw [h, inner_smul_right, mul_comm, ← inner_conj_symm e (b j)]
  rfl

theorem prMat_mul_prMat (L : ComplexProjectionBundle X V) (x : X) :
    prMat b L x * prMat b L x = prMat b L x := Matrix.ext fun i j ↦ by
  rw [Matrix.mul_apply]
  change ∑ k, inner ℂ (b i) (L.pr x (b k)) * inner ℂ (b k) (L.pr x (b j)) = _
  refine Eq.trans ?_ ((b.sum_inner_mul_inner (L.pr x (b i)) (L.pr x (b j))).trans ?_)
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [← L.symm]
  · rw [L.symm, L.idem]
    rfl

/-- The product `v v^*` for a vector of a line bundle. -/
theorem colMat_mul_conjTranspose (L : ComplexProjectionBundle X V) (hL : L.HasRank 1) (x : X)
    (v : V) : colMat b (L.pr x v) * (colMat b (L.pr x v))ᴴ =
      ((‖L.pr x v‖ : ℂ) ^ 2) • prMat b L x := by
  obtain ⟨e, he, h⟩ := hL.exists_unit x
  have h₁ : (‖L.pr x v‖ : ℂ) ^ 2 = inner ℂ e v * star (inner ℂ e v) := by
    rw [h, norm_smul, he, mul_one]
    exact (Complex.mul_conj' _).symm
  rw [prMat_eq_of_unit b h, h₁, h, map_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]

variable [DecidableEq κ] (L : ComplexProjectionBundle X V) (hL : L.HasRank 1)

/-- The matrix `c(v) = (0, ⟨v, ·⟩; v, 0)` on `ℂ ⊕ L`. -/
def lineCl (x : X) : V →ₗ[ℝ] Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ where
  toFun v := fromBlocks 0 (colMat b (L.pr x v))ᴴ (colMat b (L.pr x v)) 0
  map_add' v w := by
    rw [map_add, map_add, conjTranspose_add, fromBlocks_add, add_zero, add_zero]
  map_smul' a v := by
    have h : colMat b (L.pr x (a • v)) = a • colMat b (L.pr x v) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul]
    rw [h, conjTranspose_smul, fromBlocks_smul, smul_zero, smul_zero, star_trivial]
    rfl

omit [DecidableEq κ] in
theorem lineCl_apply (x : X) (v : V) : lineCl b L x v =
    fromBlocks 0 (colMat b (L.pr x v))ᴴ (colMat b (L.pr x v)) 0 := rfl

/-- **The Clifford bundle `Λ(L) = ℂ ⊕ L`** of a complex line bundle `L`. -/
def lineModule : CliffordBundle ℂ L.realify (Unit ⊕ κ) where
  pr x := fromBlocks 1 0 0 (prMat b L x)
  gr x := fromBlocks 1 0 0 (-prMat b L x)
  cl := lineCl b L
  continuous_pr := continuous_const.matrix_fromBlocks continuous_const continuous_const
    (continuous_prMat b L)
  continuous_gr := continuous_const.matrix_fromBlocks continuous_const continuous_const
    (continuous_prMat b L).neg
  continuous_cl := by
    have h : Continuous fun z : X × V ↦ colMat b (L.pr z.1 z.2) := (continuous_colMat b).comp
      ((L.pr.continuous.comp continuous_fst).clm_apply continuous_snd)
    exact continuous_const.matrix_fromBlocks h.matrix_conjTranspose h continuous_const
  pr_conjTranspose x := by
    rw [fromBlocks_conjTranspose, prMat_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_zero]
  gr_conjTranspose x := by
    rw [fromBlocks_conjTranspose, conjTranspose_neg, prMat_conjTranspose, conjTranspose_one,
      conjTranspose_zero, conjTranspose_zero]
  cl_conjTranspose x v := by
    change (fromBlocks _ _ _ _)ᴴ = fromBlocks _ _ _ _
    rw [fromBlocks_conjTranspose, conjTranspose_conjTranspose, conjTranspose_zero,
      conjTranspose_zero]
  pr_mul_pr x := by
    rw [diag_mul_diag, prMat_mul_prMat, Matrix.one_mul]
  gr_mul_gr x := by
    rw [diag_mul_diag, neg_mul_neg, prMat_mul_prMat, Matrix.one_mul]
  pr_mul_gr x := by
    rw [diag_mul_diag, Matrix.mul_neg, prMat_mul_prMat, Matrix.one_mul]
  pr_mul_cl x v := by
    rw [lineCl_apply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      prMat_mul_colMat, L.idem]
  gr_mul_cl x v := by
    rw [lineCl_apply, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.neg_mul, Matrix.mul_neg, prMat_mul_colMat, conjTranspose_colMat_mul_prMat,
      L.idem, neg_neg, neg_zero]
  cl_mul_self x v := by
    rw [lineCl_apply, fromBlocks_multiply, fromBlocks_smul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, conjTranspose_colMat_mul,
      smul_zero]
    rw [colMat_mul_conjTranspose b L hL, inner_self_eq_norm_sq_to_K]
    have h (a : ℝ) {m n : Type} (A : Matrix m n ℂ) : ((a : ℂ) ^ 2) • A = (a ^ 2 : ℝ) • A := by
      rw [← Complex.ofReal_pow, Complex.coe_smul]
    exact congrArg₂ (fromBlocks · 0 0 ·) (h _ _) (h _ _)

end CliffordBundle

end TopComb
