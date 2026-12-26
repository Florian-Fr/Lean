module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Cauchy–Binet formula and determinants of integer matrices

* `det_mul_eq_sum_minors`: the **Cauchy–Binet formula**: for an `ι × κ` matrix `A` and a `κ × ι`
  matrix `B` the determinant of `A * B` is the sum over the sets `T` of `|ι|` elements of `κ` of the
  products of the minors of `A` and `B` for `T`;
* `natAbs_det_eq_card_quotient`: the absolute value of the determinant of a square integer matrix is
  the number of elements of the cokernel, or `0` if the cokernel is infinite.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace TopComb.Laplacian

/-! ### The Cauchy–Binet formula -/

section CauchyBinet

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]

omit [DecidableEq κ] in
/-- The determinant of a product as a sum over all functions. -/
theorem det_mul_eq_sum_fun (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ f : ι → κ, (A.submatrix id f).det * ∏ i, B (f i) i := by
  simp only [det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ, Finset.sum_mul, submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- **The Cauchy–Binet formula.** The minors for a set `T` of `|ι|` elements of `κ` are formed with
an arbitrary bijection `e T : ι ≃ T`; their product does not depend on it. -/
theorem det_mul_eq_sum_minors (A : Matrix ι κ R) (B : Matrix κ ι R)
    (e : ∀ T : {T : Finset κ // #T = Fintype.card ι}, ι ≃ T.1) :
    (A * B).det = ∑ T, (A.submatrix id fun i => (e T i : κ)).det *
      (B.submatrix (fun i => (e T i : κ)) id).det := by
  have h1 : ∀ T : {T : Finset κ // #T = Fintype.card ι},
      (A.submatrix id fun i => (e T i : κ)).det * (B.submatrix (fun i => (e T i : κ)) id).det =
        ∑ σ : Equiv.Perm ι, (A.submatrix id fun i => (e T (σ i) : κ)).det *
          ∏ i, B (e T (σ i)) i := by
    intro T
    rw [det_apply' (B.submatrix _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 := det_permute' σ (A.submatrix id fun i => (e T i : κ))
    rw [submatrix_submatrix] at h2
    change (A.submatrix id fun i => (e T (σ i) : κ)).det = _ at h2
    rw [h2]
    simp only [submatrix_apply, id]
    ring
  rw [det_mul_eq_sum_fun, Finset.sum_congr rfl fun T _ => h1 T, Finset.sum_sigma']
  -- the functions that are not injective do not contribute
  have h3 : ∀ f : ι → κ, ¬ Function.Injective f →
      (A.submatrix id f).det * ∏ i, B (f i) i = 0 := by
    intro f hf
    rw [Function.Injective] at hf
    push Not at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    rw [det_zero_of_column_eq hne fun k => by simp [hij], zero_mul]
  symm
  refine Finset.sum_of_injOn (fun x i => (e x.1 (x.2 i) : κ)) ?_ (by simp) ?_ (fun _ _ => rfl)
  · rintro ⟨T, σ⟩ - ⟨T', σ'⟩ - h
    have hT : ∀ (T : {T : Finset κ // #T = Fintype.card ι}) (σ : Equiv.Perm ι),
        univ.image (fun i => (e T (σ i) : κ)) = T.1 := by
      intro T σ
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e T (σ i)).2
      · intro hx
        exact ⟨σ.symm ((e T).symm ⟨x, hx⟩), by simp⟩
    have h4 : T = T' := Subtype.ext (by
      rw [← hT T σ, ← hT T' σ']; exact congrArg (fun f : ι → κ => univ.image f) h)
    subst h4
    have h5 : σ = σ' := Equiv.ext fun i =>
      (e T).injective (Subtype.ext (congrFun h i))
    rw [h5]
  · intro f _ hf
    refine h3 f fun hinj => hf ?_
    let T : {T : Finset κ // #T = Fintype.card ι} :=
      ⟨univ.image f, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩
    let g : ι → T.1 := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
    have hg : Function.Bijective fun i => (e T).symm (g i) := by
      refine Finite.injective_iff_bijective.1 fun i j hij => hinj ?_
      exact congrArg Subtype.val ((e T).symm.injective hij)
    exact ⟨⟨T, Equiv.ofBijective _ hg⟩, by simp, funext fun i => by simp [g]⟩

/-- The Cauchy–Binet formula for `A * diagonal x * Aᵀ`. -/
theorem det_mul_diagonal_mul_transpose (A : Matrix ι κ R) (x : κ → R)
    (e : ∀ T : {T : Finset κ // #T = Fintype.card ι}, ι ≃ T.1) :
    (A * diagonal x * Aᵀ).det =
      ∑ T, (∏ t ∈ T.1, x t) * (A.submatrix id fun i => (e T i : κ)).det ^ 2 := by
  rw [det_mul_eq_sum_minors _ _ e]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h1 : (A * diagonal x).submatrix id (fun i => (e T i : κ)) =
      (A.submatrix id fun i => (e T i : κ)) * diagonal fun i => x (e T i) := by
    ext i j
    simp
  have h2 : ∏ i, x (e T i) = ∏ t ∈ T.1, x t := by
    rw [← Finset.prod_coe_sort T.1 x]
    exact Fintype.prod_equiv (e T) _ _ fun _ => rfl
  have h3 : (Aᵀ.submatrix (fun i => (e T i : κ)) id).det =
      (A.submatrix id fun i => (e T i : κ)).det := by
    rw [← det_transpose]; rfl
  rw [h1, h3, det_mul, det_diagonal, h2]
  ring

end CauchyBinet

/-! ### Determinants of integer matrices -/

/-- The absolute value of the determinant of a square integer matrix is the number of elements of
the cokernel (with the convention that this number is `0` for an infinite cokernel). -/
theorem natAbs_det_eq_card_quotient {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    M.det.natAbs = Nat.card ((ι → ℤ) ⧸ LinearMap.range M.mulVecLin) := by
  by_cases h : M.det = 0
  · rw [h, Int.natAbs_zero, eq_comm, Nat.card_eq_zero]
    right
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    set N := LinearMap.range M.mulVecLin
    set m := Nat.card ((ι → ℤ) ⧸ N) with hm
    have hm0 : m ≠ 0 := Nat.card_pos.ne'
    have h1 : ∀ x : ι → ℤ, (m : ℤ) • x ∈ N := fun x => by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, natCast_zsmul, hm]
      exact card_nsmul_eq_zero'
    choose y hy using fun j => h1 (Pi.single j 1)
    have h2 : M * (Matrix.of fun i j => y j i) = (m : ℤ) • (1 : Matrix ι ι ℤ) := by
      ext i j
      have h3 := congrFun (hy j) i
      rw [mulVecLin_apply, mulVec, dotProduct] at h3
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
      refine h3.trans ?_
      rw [Pi.smul_apply, Pi.single_apply]
    have h3 := congrArg det h2
    rw [det_mul, h, zero_mul, det_smul, det_one, mul_one] at h3
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hm0) h3.symm
  · have h1 : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      exact eq_zero_of_mulVec_eq_zero h hx
    have h2 := Submodule.natAbs_det_equiv (LinearMap.range M.mulVecLin)
      (LinearEquiv.ofInjective M.mulVecLin h1)
    rw [← h2]
    congr 1
    rw [← LinearMap.det_toLin' M]
    rfl

end TopComb.Laplacian
