module

public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import Mathlib.Algebra.Module.LinearMap.Polynomial

/-!
# Linear forms in face rings

For a simplicial complex `K` on a finite vertex set `ι` and a commutative ring `R`, a matrix
`Θ : Matrix (Fin d) ι R` gives the `d` linear forms `∑ v, Θ i v • x_v` in the polynomial ring and in
the face ring `K.StanleyReisnerRing R`. This file contains the restriction of polynomials to the
variables of a face and the condition on `Θ` under which these forms are a linear system of
parameters.

* `TopComb.FaceRing.toFace F`: the projection of the polynomial ring on `ι` onto the polynomial
  ring on the vertices of `F`, which sends the other variables to `0`.
* `TopComb.FaceRing.SpansFace Θ σ`: the restrictions of the linear forms to `σ` generate all linear
  forms on `σ`.
* `TopComb.FaceRing.paramMap K Θ`: the homomorphism from the polynomial ring in `d` variables to the
  face ring that sends the variables to the linear forms.
* `TopComb.FaceRing.bijective_aeval_faceForms`: if `SpansFace Θ F` and `F` has `d` elements, the
  restricted linear forms are polynomial generators of the polynomial ring on `F`.
* `TopComb.FaceRing.ParamQuotient K Θ`: the face ring modulo the linear forms.
-/

@[expose] public section

open MvPolynomial

namespace TopComb.FaceRing

variable {ι R : Type*} [CommRing R] {d : ℕ}

section ToFace

variable [DecidableEq ι]

/-- The projection of the polynomial ring on `ι` onto the polynomial ring on the vertices of `F`:
the variables outside `F` are sent to `0`. -/
noncomputable def toFace (R : Type*) [CommRing R] (F : Finset ι) :
    MvPolynomial ι R →ₐ[R] MvPolynomial F R :=
  aeval fun v => if h : v ∈ F then X ⟨v, h⟩ else 0

theorem toFace_X_of_mem {F : Finset ι} {v : ι} (h : v ∈ F) :
    toFace R F (X v) = X ⟨v, h⟩ := by
  simp [toFace, h]

theorem toFace_X_of_notMem {F : Finset ι} {v : ι} (h : v ∉ F) : toFace R F (X v) = 0 := by
  simp [toFace, h]

/-- `toFace` is a retraction of the inclusion of the polynomial ring on `F`. -/
@[simp] theorem toFace_rename (F : Finset ι) (p : MvPolynomial F R) :
    toFace R F (rename (↑) p) = p := by
  have h : (toFace R F).comp (rename (↑)) = AlgHom.id R (MvPolynomial F R) := by
    ext v : 1
    simp [toFace_X_of_mem v.2]
  exact DFunLike.congr_fun h p

theorem toFace_surjective (F : Finset ι) : Function.Surjective (toFace R F) :=
  fun p => ⟨_, toFace_rename F p⟩

/-- `toFace F` kills the monomials that involve a variable outside `F`. -/
theorem toFace_monomial_of_not_subset {F : Finset ι} {m : ι →₀ ℕ} (h : ¬ m.support ⊆ F) (r : R) :
    toFace R F (monomial m r) = 0 := by
  obtain ⟨v, hv, hvF⟩ := Finset.not_subset.mp h
  rw [toFace, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
  simp [hvF, Finsupp.mem_support_iff.mp hv]

/-- A polynomial minus its restriction to `F` lies in every ideal that contains the variables
outside `F`. -/
theorem sub_rename_toFace_mem {F : Finset ι} {I : Ideal (MvPolynomial ι R)}
    (hI : ∀ v ∉ F, X v ∈ I) (p : MvPolynomial ι R) : p - rename (↑) (toFace R F p) ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : p + q - rename (↑) (toFace R F (p + q)) =
        (p - rename (↑) (toFace R F p)) + (q - rename (↑) (toFace R F q)) := by
      simp only [map_add]; ring
    rw [this]; exact I.add_mem hp hq
  | mul_X p v hp =>
    by_cases hv : v ∈ F
    · have : p * X v - rename (↑) (toFace R F (p * X v)) =
          (p - rename (↑) (toFace R F p)) * X v := by
        rw [map_mul, toFace_X_of_mem hv, map_mul, rename_X]; ring
      rw [this]; exact I.mul_mem_right _ hp
    · rw [map_mul, toFace_X_of_notMem hv, mul_zero, map_zero, sub_zero]
      exact I.mul_mem_left _ (hI v hv)

end ToFace

open scoped Classical in
/-- The linear forms with coefficient matrix `Θ` generate all linear forms on the vertices of `σ`:
the matrix of their restrictions to `σ` has a left inverse. Over a field this says that the columns
`Θ · v`, `v ∈ σ`, are linearly independent. -/
def SpansFace (Θ : Matrix (Fin d) ι R) (σ : Finset ι) : Prop :=
  ∃ N : Matrix σ (Fin d) R, N * Θ.submatrix id ((↑) : σ → ι) = 1

theorem spansFace_iff [DecidableEq ι] {Θ : Matrix (Fin d) ι R} {σ : Finset ι} :
    SpansFace Θ σ ↔ ∃ N : Matrix σ (Fin d) R, N * Θ.submatrix id ((↑) : σ → ι) = 1 := by
  unfold SpansFace
  convert Iff.rfl

theorem SpansFace.mono {Θ : Matrix (Fin d) ι R} {σ τ : Finset ι} (h : SpansFace Θ σ)
    (hτ : τ ⊆ σ) : SpansFace Θ τ := by
  classical
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  refine spansFace_iff.mpr ⟨N.submatrix (fun v => ⟨v.1, hτ v.2⟩) id, ?_⟩
  ext v w
  have := congrFun (congrFun hN ⟨v.1, hτ v.2⟩) ⟨w.1, hτ w.2⟩
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, id, Subtype.mk.injEq]
    at this ⊢
  rw [this]
  exact if_congr Subtype.ext_iff.symm rfl rfl

variable [Fintype ι]

theorem toFace_toMvPolynomial [DecidableEq ι] (Θ : Matrix (Fin d) ι R) (F : Finset ι) (i : Fin d) :
    toFace R F (Θ.toMvPolynomial i) =
      (Θ.submatrix id ((↑) : F → ι)).toMvPolynomial i := by
  simp only [Matrix.toMvPolynomial, map_sum, ← C_mul_X_eq_monomial, map_mul, Matrix.submatrix_apply,
    id]
  rw [← Finset.sum_subset (Finset.subset_univ F), ← Finset.sum_coe_sort F]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [toFace_X_of_mem v.2, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  · intro v _ hv
    rw [toFace_X_of_notMem hv, mul_zero]

/-- If a matrix has a left inverse, its linear forms generate the polynomial ring. -/
theorem surjective_aeval_toMvPolynomial {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix (Fin d) σ R} {N : Matrix σ (Fin d) R} (h : N * A = 1) :
    Function.Surjective (aeval (R := R) A.toMvPolynomial) := by
  rw [← AlgHom.range_eq_top, ← top_le_iff, ← adjoin_range_X (R := R) (σ := σ)]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨N.toMvPolynomial v, ?_⟩
  have := Matrix.toMvPolynomial_mul N A v
  rw [h, Matrix.toMvPolynomial_one] at this
  exact this.symm

/-- If a matrix has a two-sided inverse, its linear forms are polynomial generators. -/
theorem bijective_aeval_toMvPolynomial {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix (Fin d) σ R} {N : Matrix σ (Fin d) R} (h : N * A = 1) (h' : A * N = 1) :
    Function.Bijective (aeval (R := R) A.toMvPolynomial) := by
  refine ⟨?_, surjective_aeval_toMvPolynomial h⟩
  have : (aeval (R := R) N.toMvPolynomial).comp (aeval (R := R) A.toMvPolynomial) =
      AlgHom.id R _ := by
    ext i : 1
    have := Matrix.toMvPolynomial_mul A N i
    rw [h', Matrix.toMvPolynomial_one] at this
    rw [AlgHom.comp_apply, aeval_X]
    exact this.symm
  exact Function.LeftInverse.injective (g := aeval (R := R) N.toMvPolynomial)
    fun p => DFunLike.congr_fun this p

theorem toFace_aeval_toMvPolynomial [DecidableEq ι] (Θ : Matrix (Fin d) ι R) (F : Finset ι)
    (c : MvPolynomial (Fin d) R) :
    toFace R F (aeval Θ.toMvPolynomial c) =
      aeval (Θ.submatrix id ((↑) : F → ι)).toMvPolynomial c := by
  have : (toFace R F).comp (aeval (R := R) Θ.toMvPolynomial) =
      aeval (R := R) (Θ.submatrix id ((↑) : F → ι)).toMvPolynomial := by
    ext i : 1
    simp [toFace_toMvPolynomial]
  exact DFunLike.congr_fun this c

omit [Fintype ι] in
/-- If the linear forms span the linear forms on `F` and `F` has `d` elements, their restrictions
to `F` are polynomial generators of the polynomial ring on `F`. -/
theorem bijective_aeval_faceForms {Θ : Matrix (Fin d) ι R} {F : Finset ι}
    (h : SpansFace Θ F) (hF : F.card = d) :
    Function.Bijective (aeval (R := R) (Θ.submatrix id ((↑) : F → ι)).toMvPolynomial) := by
  classical
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  have e : F ≃ Fin d := F.equivFinOfCardEq hF
  exact bijective_aeval_toMvPolynomial hN ((Matrix.mul_eq_one_comm_of_equiv e).mp hN)

/-- The homomorphism from the polynomial ring in `d` variables to the face ring of `K` that sends
the variables to the linear forms with coefficient matrix `Θ`. -/
noncomputable def paramMap (K : PreAbstractSimplicialComplex ι) (Θ : Matrix (Fin d) ι R) :
    MvPolynomial (Fin d) R →ₐ[R] K.StanleyReisnerRing R :=
  (stanleyReisnerMk R K.faceIdeal).comp (aeval Θ.toMvPolynomial)

theorem paramMap_apply (K : PreAbstractSimplicialComplex ι) (Θ : Matrix (Fin d) ι R)
    (c : MvPolynomial (Fin d) R) :
    paramMap K Θ c = stanleyReisnerMk R K.faceIdeal (aeval Θ.toMvPolynomial c) := rfl

theorem paramMap_X (K : PreAbstractSimplicialComplex ι) (Θ : Matrix (Fin d) ι R) (i : Fin d) :
    paramMap K Θ (X i) = ∑ v, Θ i v • stanleyReisnerVar R K.faceIdeal v := by
  simp [paramMap_apply, Matrix.toMvPolynomial, ← C_mul_X_eq_monomial, ← smul_eq_C_mul]

omit [Fintype ι] in
theorem mk_eq_zero_iff {K : PreAbstractSimplicialComplex ι} {p : MvPolynomial ι R} :
    stanleyReisnerMk R K.faceIdeal p = 0 ↔ p ∈ K.stanleyReisnerIdeal R := by
  rw [stanleyReisnerMk_eq_zero_iff, PreAbstractSimplicialComplex.stanleyReisnerIdeal_def]

/-! ### The quotient by the linear forms -/

/-- The ideal of the face ring generated by the linear forms with coefficient matrix `Θ`. -/
noncomputable def paramIdeal (K : PreAbstractSimplicialComplex ι)
    (Θ : Matrix (Fin d) ι R) : Ideal (K.StanleyReisnerRing R) :=
  Ideal.span (Set.range fun i => paramMap K Θ (X i))

/-- The face ring modulo the linear forms with coefficient matrix `Θ`. -/
def ParamQuotient (K : PreAbstractSimplicialComplex ι) (Θ : Matrix (Fin d) ι R) :=
  K.StanleyReisnerRing R ⧸ paramIdeal K Θ

noncomputable instance (K : PreAbstractSimplicialComplex ι) (Θ : Matrix (Fin d) ι R) :
    CommRing (ParamQuotient K Θ) :=
  inferInstanceAs (CommRing (K.StanleyReisnerRing R ⧸ paramIdeal K Θ))

noncomputable instance (K : PreAbstractSimplicialComplex ι) (Θ : Matrix (Fin d) ι R) :
    Algebra R (ParamQuotient K Θ) :=
  inferInstanceAs (Algebra R (K.StanleyReisnerRing R ⧸ paramIdeal K Θ))

/-- The projection of the face ring onto its quotient by the linear forms. -/
noncomputable def paramQuotientMk (K : PreAbstractSimplicialComplex ι)
    (Θ : Matrix (Fin d) ι R) : K.StanleyReisnerRing R →ₐ[R] ParamQuotient K Θ :=
  Ideal.Quotient.mkₐ R (paramIdeal K Θ)

theorem paramQuotientMk_eq_zero_iff {K : PreAbstractSimplicialComplex ι}
    {Θ : Matrix (Fin d) ι R} {x : K.StanleyReisnerRing R} :
    paramQuotientMk K Θ x = 0 ↔ x ∈ paramIdeal K Θ :=
  Ideal.Quotient.eq_zero_iff_mem

theorem paramQuotientMk_surjective (K : PreAbstractSimplicialComplex ι)
    (Θ : Matrix (Fin d) ι R) : Function.Surjective (paramQuotientMk K Θ) :=
  Ideal.Quotient.mk_surjective

theorem paramQuotientMk_paramMap (K : PreAbstractSimplicialComplex ι)
    (Θ : Matrix (Fin d) ι R) (c : MvPolynomial (Fin d) R) :
    paramQuotientMk K Θ (paramMap K Θ c) = constantCoeff c • 1 := by
  have h : (paramQuotientMk K Θ).comp (paramMap K Θ) =
      (Algebra.ofId R (ParamQuotient K Θ)).comp (aeval (R := R) fun _ : Fin d => (0 : R)) := by
    ext i : 1
    simp only [AlgHom.comp_apply, aeval_X, map_zero]
    exact paramQuotientMk_eq_zero_iff.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have h' := DFunLike.congr_fun h c
  have hc : aeval (R := R) (fun _ : Fin d => (0 : R)) c = constantCoeff c := by
    rw [aeval_zero']; rfl
  rw [Algebra.smul_def, mul_one]
  simp only [AlgHom.comp_apply, hc] at h'
  exact h'

end TopComb.FaceRing
