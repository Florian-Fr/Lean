module

public import TopComb.FaceRing.LinearForms
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Linear systems of parameters: existence, and the size of the quotient

* `TopComb.FaceRing.spansFace_powers`: over a field with at least as many elements as `K` has
  vertices, the forms `∑ v, t_v ^ i • x_v`, `i < d`, for distinct `t_v`, span the linear forms on
  every set of at most `d` vertices (Vandermonde matrices).
* `TopComb.FaceRing.exists_spansFace_of_infinite`: such forms exist over every infinite field.
* `TopComb.FaceRing.gradedPiece K Θ i`: the classes of the homogeneous polynomials of degree `i` in
  the face ring modulo `d` linear forms.
* `TopComb.FaceRing.finrank_gradedPiece_le`: if the `d` linear forms are a basis of the linear forms
  on some set of `d` vertices, the dimension of `gradedPiece K Θ i` is at most the number
  `binom (n - d + i - 1) i` of monomials of degree `i` in `n - d` variables, where `n` is the number
  of vertices.
-/

@[expose] public section

open MvPolynomial

namespace TopComb.FaceRing

variable {ι : Type*} {d : ℕ}

/-! ### Existence -/

/-- **Existence of linear systems of parameters.** For distinct elements `t_v` of a field, the `d`
linear forms `∑ v, t_v ^ i • x_v`, `i < d`, span the linear forms on every set of at most `d`
vertices. -/
theorem spansFace_powers {k : Type*} [Field k] {t : ι → k} (ht : Function.Injective t)
    {σ : Finset ι} (hσ : σ.card ≤ d) :
    SpansFace (Matrix.of fun (i : Fin d) v => t v ^ (i : ℕ)) σ := by
  classical
  refine spansFace_iff.mpr ⟨Matrix.of fun v i => (Lagrange.basis σ t v).coeff i, ?_⟩
  ext v w
  have hdeg : (Lagrange.basis σ t v).natDegree < d := by
    have h1 := Lagrange.natDegree_basis (s := σ) (v := t) ht.injOn v.2
    have h2 : 0 < σ.card := Finset.card_pos.mpr ⟨v, v.2⟩
    omega
  have := Polynomial.eval_eq_sum_range' hdeg (t w)
  rw [Finset.sum_range] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rw [← this, Matrix.one_apply]
  split_ifs with h
  · rw [h]; exact Lagrange.eval_basis_self ht.injOn w.2
  · exact Lagrange.eval_basis_of_ne (fun h' => h (Subtype.ext h')) w.2

/-- Over an infinite field there are `d` linear forms that span the linear forms on every set of at
most `d` vertices of a finite vertex set. -/
theorem exists_spansFace_of_infinite [Finite ι] (k : Type*) [Field k] [Infinite k] (d : ℕ) :
    ∃ Θ : Matrix (Fin d) ι k, ∀ σ : Finset ι, σ.card ≤ d → SpansFace Θ σ := by
  let e : ι ↪ k := (Finite.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding k))
  exact ⟨_, fun σ hσ => spansFace_powers e.injective hσ⟩

/-! ### The size of the quotient -/

variable [Fintype ι] {R : Type*} [CommRing R]

/-- The classes of the homogeneous polynomials of degree `i` in the face ring modulo the linear
forms. -/
noncomputable def gradedPiece (K : PreAbstractSimplicialComplex ι) (Θ : Matrix (Fin d) ι R)
    (i : ℕ) : Submodule R (ParamQuotient K Θ) :=
  (homogeneousSubmodule ι R i).map
    ((paramQuotientMk K Θ).comp (stanleyReisnerMk R K.faceIdeal)).toLinearMap

/-- Elimination of variables: if the linear forms are a basis of the linear forms on `σ`, every
class of degree `i` is represented by a polynomial of degree `i` in the variables outside `σ`. -/
theorem gradedPiece_le_map_rename [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    {Θ : Matrix (Fin d) ι R} {σ : Finset ι} (hσ : SpansFace Θ σ) (i : ℕ) :
    gradedPiece K Θ i ≤ (homogeneousSubmodule {v // v ∉ σ} R i).map
      (((paramQuotientMk K Θ).comp (stanleyReisnerMk R K.faceIdeal)).comp
        (rename (↑))).toLinearMap := by
  obtain ⟨N, hN⟩ := spansFace_iff.mp hσ
  set π := (paramQuotientMk K Θ).comp (stanleyReisnerMk R K.faceIdeal) with hπ
  -- The elimination homomorphism.
  let g : ι → MvPolynomial {v // v ∉ σ} R := fun v =>
    if h : v ∈ σ then - ∑ w : {v // v ∉ σ}, C ((N * Θ) ⟨v, h⟩ w) * X w else X ⟨v, h⟩
  have hg : ∀ v, (g v).IsHomogeneous 1 := by
    intro v
    simp only [g]
    split_ifs with h
    · exact (IsHomogeneous.sum _ _ _ fun w _ => isHomogeneous_C_mul_X _ _).neg
    · exact isHomogeneous_X _ _
  have hθ : ∀ i, π (Θ.toMvPolynomial i) = 0 := by
    intro i
    have := paramQuotientMk_paramMap K Θ (X i)
    rw [paramMap_apply, aeval_X, constantCoeff_X, zero_smul] at this
    exact this
  have key : (π.comp (rename (↑))).comp (aeval g) = π := by
    ext v : 1
    simp only [AlgHom.comp_apply, aeval_X]
    simp only [g]
    split_ifs with h
    · -- The combination of the linear forms with coefficients `N v`.
      have h0 : π ((N * Θ).toMvPolynomial ⟨v, h⟩) = 0 := by
        rw [Matrix.toMvPolynomial_mul]
        have : (π.comp (bind₁ Θ.toMvPolynomial)) (N.toMvPolynomial ⟨v, h⟩) = 0 := by
          simp only [Matrix.toMvPolynomial, map_sum, AlgHom.comp_apply, ← C_mul_X_eq_monomial,
            map_mul, bind₁_X_right]
          refine Finset.sum_eq_zero fun i _ => ?_
          have := hθ i
          simp only [Matrix.toMvPolynomial, ← C_mul_X_eq_monomial, map_sum, map_mul] at this
          rw [this, mul_zero]
        exact this
      have h1 : (N * Θ).toMvPolynomial ⟨v, h⟩ = X v +
          ∑ w : {v // v ∉ σ}, C ((N * Θ) ⟨v, h⟩ w) * X (w : ι) := by
        simp only [Matrix.toMvPolynomial, ← C_mul_X_eq_monomial]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun w => w ∈ σ)]
        congr 1
        have hent : ∀ w : {w // w ∈ σ}, (N * Θ) ⟨v, h⟩ w = if (⟨v, h⟩ : σ) = w then 1 else 0 := by
          intro w
          have := congrFun (congrFun hN ⟨v, h⟩) w
          rw [Matrix.one_apply] at this
          rw [← this]
          simp [Matrix.mul_apply]
        simp only [hent]
        rw [Finset.sum_eq_single (⟨v, h⟩ : {w // w ∈ σ})]
        · simp
        · intro w _ hw
          rw [ite_eq_right (Ne.symm hw), C_0, zero_mul]
        · simp
      rw [h1, map_add] at h0
      rw [map_neg, map_neg, neg_eq_iff_add_eq_zero, add_comm]
      simpa [map_sum, map_mul] using h0
    · simp
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨aeval g p, ?_, ?_⟩
  · have := IsHomogeneous.aeval hp g hg
    rwa [one_mul] at this
  · exact DFunLike.congr_fun key p

/-- **The quotient is no larger than a polynomial ring in `n - d` variables.** Let `K` be a complex
on `n` vertices. If the `d` linear forms are a basis of the linear forms on a set `σ` of `d`
vertices, then the part of degree `i` of the face ring modulo the linear forms has dimension at most
`binom (n - d + i - 1) i`. -/
theorem finrank_gradedPiece_le {k : Type*} [Field k] (K : PreAbstractSimplicialComplex ι)
    {Θ : Matrix (Fin d) ι k} {σ : Finset ι} (hσ : SpansFace Θ σ) (hd : σ.card = d) (i : ℕ) :
    Module.finrank k (gradedPiece K Θ i) ≤ (Fintype.card ι - d + i - 1).choose i := by
  classical
  have : FiniteDimensional k (homogeneousSubmodule {v // v ∉ σ} k i) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ i)
  refine (Submodule.finrank_mono (gradedPiece_le_map_rename K hσ i)).trans
    ((Submodule.finrank_map_le _ _).trans ?_)
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_eq,
    Fintype.card_subtype_compl]
  simp [hd]

instance finite_gradedPiece {k : Type*} [Field k] (K : PreAbstractSimplicialComplex ι)
    (Θ : Matrix (Fin d) ι k) (i : ℕ) : FiniteDimensional k (gradedPiece K Θ i) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg _ _ i).map _)

end TopComb.FaceRing
