module

public import TopComb.FaceRing.KrullDim
public import TopComb.FaceRing.ParameterSystem
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RingHom.Integral
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Linear systems of parameters of a face ring

The linear forms `θ_1, …, θ_d` with coefficient matrix `Θ` make the face ring of a finite complex `K`
a module over the polynomial ring in `d` variables (`TopComb.FaceRing.paramMap K Θ`). They are a
linear system of parameters if `d` is the Krull dimension and this module is finite.

* `TopComb.FaceRing.finite_paramMap_iff`: over a field, the face ring is finite over the polynomial
  ring if and only if for each face `σ` the restrictions of the forms to `σ` span the linear forms
  on `σ`. This is the criterion of B. Kind and P. Kleinschmidt, *Schälbare Cohen-Macauley-Komplexe
  und ihre Parametrisierung*, Math. Z. 167 (1979), 173–179; see R. P. Stanley, *Combinatorics and
  Commutative Algebra*, chapter III.
* `TopComb.FaceRing.finite_paramMap`: the sufficiency over every commutative ring.
* `TopComb.FaceRing.exists_finite_paramMap`: **existence** of `d` such forms over an infinite field,
  if the faces of `K` have at most `d` vertices.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex

namespace TopComb.FaceRing

variable {ι : Type*} [Fintype ι] {d : ℕ} {K : PreAbstractSimplicialComplex ι}

section

variable {R : Type*} [CommRing R]

/-- The variables are integral over the forms: `∏_σ (x_v - p_σ(θ)) = 0`, where the product is over
the faces and `p_σ(θ)` restricts to `x_v` on `σ`. -/
theorem isIntegralElem_var {Θ : Matrix (Fin d) ι R} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) (v : ι) :
    (paramMap K Θ).toRingHom.IsIntegralElem (stanleyReisnerMk R K.faceIdeal (X v)) := by
  classical
  have hΘ' : ∀ σ : {σ : Finset ι // σ = ∅ ∨ σ ∈ K}, ∃ p : MvPolynomial (Fin d) R,
      toFace R σ.1 (aeval Θ.toMvPolynomial p) = toFace R σ.1 (X v) := by
    rintro ⟨σ, hσ⟩
    have hs : SpansFace Θ σ := by
      rcases hσ with rfl | hσ
      · exact spansFace_iff.mpr ⟨0, Matrix.ext fun i => absurd i.2 (Finset.notMem_empty _)⟩
      · exact hΘ σ hσ
    obtain ⟨N, hN⟩ := spansFace_iff.mp hs
    obtain ⟨p, hp⟩ := surjective_aeval_toMvPolynomial hN (toFace R σ (X v))
    exact ⟨p, by rw [toFace_aeval_toMvPolynomial, hp]⟩
  choose p hp using hΘ'
  have := Fintype.ofFinite {σ : Finset ι // σ = ∅ ∨ σ ∈ K}
  refine ⟨∏ σ, (Polynomial.X - Polynomial.C (p σ)), Polynomial.monic_prod_X_sub_C _ _, ?_⟩
  rw [Polynomial.eval₂_finsetProd]
  refine eq_zero_of_forall_faceProj fun σ hσ => ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨σ, hσ⟩) ?_
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_sub, sub_eq_zero]
  change faceProj R hσ _ = faceProj R hσ (stanleyReisnerMk R K.faceIdeal (aeval _ (p ⟨σ, hσ⟩)))
  rw [faceProj_mk, faceProj_mk]
  exact (hp ⟨σ, hσ⟩).symm

/-- **Sufficiency of the criterion for linear systems of parameters**, over every commutative ring:
if for each face the restrictions of the forms span the linear forms on the face, the face ring is a
finite module over the polynomial ring of the forms. -/
theorem finite_paramMap {Θ : Matrix (Fin d) ι R} (hΘ : ∀ σ ∈ K, SpansFace Θ σ) :
    (paramMap K Θ).toRingHom.Finite := by
  have hint : (paramMap K Θ).toRingHom.IsIntegral := by
    intro x
    obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective R K.faceIdeal x
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h : stanleyReisnerMk R K.faceIdeal (C a) = (paramMap K Θ).toRingHom (C a) := by
        change _ = paramMap K Θ (C a)
        rw [paramMap_apply, aeval_C]
        rfl
      rw [h]
      exact RingHom.isIntegralElem_map _
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact RingHom.IsIntegralElem.mul _ hp (isIntegralElem_var hΘ v)
  refine hint.to_finite ?_
  have h1 : (stanleyReisnerMk R K.faceIdeal).toRingHom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (stanleyReisnerMk_surjective R K.faceIdeal)
  have h2 : ((stanleyReisnerMk R K.faceIdeal).toRingHom.comp
      (C : R →+* MvPolynomial ι R)).FiniteType :=
    h1.comp ((RingHom.finiteType_algebraMap (A := R) (B := MvPolynomial ι R)).mpr inferInstance)
  refine RingHom.FiniteType.of_comp_finiteType (f := (C : R →+* MvPolynomial (Fin d) R)) ?_
  convert h2 using 1
  ext a
  change paramMap K Θ (C a) = _
  rw [paramMap_apply, aeval_C]
  rfl

end

variable {k : Type*} [Field k]

/-- **The criterion for linear systems of parameters** (B. Kind and P. Kleinschmidt). Over a field,
the face ring is a finite module over the polynomial ring of the linear forms if and only if for each
face the restrictions of the forms to the face span the linear forms on it. -/
theorem finite_paramMap_iff {Θ : Matrix (Fin d) ι k} :
    (paramMap K Θ).toRingHom.Finite ↔ ∀ σ ∈ K, SpansFace Θ σ := by
  classical
  refine ⟨fun hfin σ hσ => ?_, finite_paramMap⟩
  by_contra hns
  -- A linear dependence between the columns of the vertices of `σ`.
  obtain ⟨a, ha, ha0⟩ : ∃ a : σ → k, (Θ.submatrix id ((↑) : σ → ι)).mulVec a = 0 ∧ a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hns (spansFace_iff.mpr ?_)
    obtain ⟨g, hg⟩ := (Matrix.toLin' (Θ.submatrix id ((↑) : σ → ι))).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.mpr fun a h => hcon a (by rwa [Matrix.toLin'_apply] at h))
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  obtain ⟨v, hv⟩ := Function.ne_iff.mp ha0
  -- The restriction to the line in direction `a`.
  let φ : MvPolynomial σ k →ₐ[k] Polynomial k := aeval fun w => Polynomial.C (a w) * Polynomial.X
  let ψ : K.StanleyReisnerRing k →ₐ[k] Polynomial k := φ.comp (faceProj k (Or.inr hσ))
  have hψmk : ∀ p, ψ (stanleyReisnerMk k K.faceIdeal p) = φ (toFace k σ p) := fun p => by
    rw [← faceProj_mk (Or.inr hσ)]
    rfl
  have hφ : ∀ w, φ (X w) = Polynomial.C (a w) * Polynomial.X := fun w => aeval_X _ _
  have hψ : ψ.comp (paramMap K Θ) = (Algebra.ofId k (Polynomial k)).comp
      (aeval (R := k) fun _ : Fin d => (0 : k)) := by
    ext i : 1
    rw [AlgHom.comp_apply, paramMap_apply, hψmk, toFace_aeval_toMvPolynomial, aeval_X,
      AlgHom.comp_apply, aeval_X,
      map_zero, Matrix.toMvPolynomial, map_sum]
    have h2 : ∀ w : σ, φ (monomial (Finsupp.single w 1) (Θ.submatrix id ((↑) : σ → ι) i w)) =
        Polynomial.C (Θ i w * a w) * Polynomial.X := by
      intro w
      rw [← C_mul_X_eq_monomial, map_mul, hφ, ← algebraMap_eq, AlgHom.commutes,
        Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
      rfl
    rw [Finset.sum_congr rfl fun w _ => h2 w, ← Finset.sum_mul, ← map_sum]
    have h3 : ∑ w : σ, Θ i w * a w = 0 := congrFun ha i
    rw [h3, map_zero, zero_mul]
  -- The composition is finite and factors through the constants.
  have hsurj : Function.Surjective ψ := by
    refine AlgHom.range_eq_top _ |>.mp (top_le_iff.mp ?_)
    rw [← Polynomial.adjoin_X, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    refine ⟨stanleyReisnerMk k K.faceIdeal (C (a v)⁻¹ * X (v : ι)), ?_⟩
    change ψ _ = _
    rw [hψmk, map_mul, map_mul, toFace_X_of_mem v.2, hφ, ← algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
    rw [inv_mul_cancel₀ hv, Polynomial.C_1, one_mul]
  have hfin' : (ψ.comp (paramMap K Θ)).toRingHom.Finite :=
    (RingHom.Finite.of_surjective ψ.toRingHom hsurj).comp hfin
  rw [hψ] at hfin'
  have : (algebraMap k (Polynomial k)).Finite := RingHom.Finite.of_comp_finite
    (f := (aeval (R := k) fun _ : Fin d => (0 : k)).toRingHom) hfin'
  exact Polynomial.not_finite (RingHom.finite_algebraMap.mp this)

/-- **Existence of linear systems of parameters** over infinite fields: if the faces of `K` have at
most `d` vertices, there are `d` linear forms over whose polynomial ring the face ring is finite. -/
theorem exists_finite_paramMap [Infinite k] (hd : ∀ σ ∈ K, σ.card ≤ d) :
    ∃ Θ : Matrix (Fin d) ι k, (paramMap K Θ).toRingHom.Finite :=
  let ⟨Θ, hΘ⟩ := exists_spansFace_of_infinite (ι := ι) k d
  ⟨Θ, finite_paramMap fun σ hσ => hΘ σ (hd σ hσ)⟩

end TopComb.FaceRing
