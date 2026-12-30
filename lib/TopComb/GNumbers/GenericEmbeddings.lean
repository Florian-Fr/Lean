module

public import TopComb.GNumbers.AffineStresses
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

/-!
# The dimensions of the spaces of affine stresses for generic embeddings

Let `L` be a finite complex on the vertex set `ι`. A map `p` from `ι` to `ℝ^d` is *generic*, as in
Section 2 of arXiv:2604.16905, if its `#ι · d` coordinates are algebraically independent over the
rational numbers.

* `TopComb.GNumbers.exists_polynomial_linearIndependent`: if vectors with polynomial entries are
  linearly independent at one point, then they are linearly independent at all points at which some
  polynomial with rational coefficients does not vanish; this polynomial does not vanish at the
  given point.
* `TopComb.GNumbers.exists_polynomial_finrank_quotientPiece_le`: **semicontinuity.** For every map
  `p₀` and every degree `i` there is such a polynomial `q` in the coordinates, `q(p₀) ≠ 0`, with
  `dim A_i(p) ≤ dim A_i(p₀)` for all `p` with `q(p) ≠ 0`. Here `A(p)` is the quotient by
  `affineIdeal L p`.
* `TopComb.GNumbers.exists_algebraicIndependent_real`: generic maps exist.

A nonzero polynomial with rational coefficients does not vanish at a generic `p`.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.GTheorem Module Finset

namespace TopComb.GNumbers

/-! ### Linear independence of vectors with polynomial entries -/

/-- Let `w a`, `a` in a finite type, be vectors whose entries are polynomials with rational
coefficients. If their values at `y₀` are linearly independent over `ℝ`, then there is a polynomial
`q` with `q(y₀) ≠ 0` such that the values at `y` are linearly independent for all `y` with
`q(y) ≠ 0`. -/
theorem exists_polynomial_linearIndependent {σ κ τ : Type*} [Finite κ]
    (w : τ → κ → MvPolynomial σ ℚ) {y₀ : σ → ℝ}
    (h : LinearIndependent ℝ fun a j => aeval y₀ (w a j)) :
    ∃ q : MvPolynomial σ ℚ, aeval y₀ q ≠ 0 ∧ ∀ y : σ → ℝ, aeval y q ≠ 0 →
      LinearIndependent ℝ fun a j => aeval y (w a j) := by
  classical
  have := Fintype.ofFinite κ
  -- the vectors are completed to a basis by unit vectors
  let w' : τ ⊕ κ → κ → MvPolynomial σ ℚ := Sum.elim w fun k j => if k = j then 1 else 0
  let e (y : σ → ℝ) (a : τ ⊕ κ) (j : κ) : ℝ := aeval y (w' a j)
  have h1 : LinearIndepOn ℝ (e y₀) (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective _).mpr h
  obtain ⟨b, -, hb, hspan, hbi⟩ := exists_linearIndepOn_extension h1 (Set.subset_univ _)
  have hunit (k : κ) : e y₀ (Sum.inr k) = Pi.single k 1 := by
    funext j
    change aeval y₀ (if k = j then 1 else 0 : MvPolynomial σ ℚ) = _
    rw [Pi.single_apply]
    by_cases hkj : k = j
    · rw [ite_eq_left hkj, ite_eq_left hkj.symm, map_one]
    · rw [ite_eq_right hkj, ite_eq_right (Ne.symm hkj), map_zero]
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range fun a : b => e y₀ a) := by
    rw [← (Pi.basisFun ℝ κ).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [Pi.basisFun_apply, ← hunit, Set.range_comp' (e y₀) Subtype.val, Subtype.range_coe]
    exact hspan ⟨_, Set.mem_univ _, rfl⟩
  let B : Basis b ℝ (κ → ℝ) := Basis.mk hbi htop
  let φ : κ ≃ b := (Pi.basisFun ℝ κ).indexEquiv B
  let M : Matrix κ κ (MvPolynomial σ ℚ) := Matrix.of fun k j => w' (φ k) j
  have hM (y : σ → ℝ) : aeval y M.det = (Matrix.of fun k j => e y (φ k) j).det := by
    rw [AlgHom.map_det]
    rfl
  refine ⟨M.det, ?_, fun y hy => ?_⟩
  · rw [hM]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp (hbi.comp φ φ.injective))).ne_zero
  · rw [hM] at hy
    have h2 := Matrix.linearIndependent_rows_of_det_ne_zero hy
    have h3 : LinearIndepOn ℝ (e y) b := by
      have h4 := h2.comp φ.symm φ.symm.injective
      have h5 : (Matrix.of fun k j => e y (φ k) j).row ∘ φ.symm = fun a : b => e y a :=
        funext fun a => congrArg (fun a : b => e y a) (φ.apply_symm_apply a)
      rwa [h5] at h4
    exact (linearIndepOn_range_iff Sum.inl_injective _).mp (h3.mono hb)

/-! ### Semicontinuity -/

section Semicontinuity

variable {ι : Type*} [Fintype ι] {d : ℕ} (L : PreAbstractSimplicialComplex ι)

open Classical in
/-- The generators of the vector space `affineIdeal L p`, for the coefficient matrix `A`: the
monomials of the nonfaces and the products of the monomials with the linear forms. -/
noncomputable def idealGenerator {κ R : Type*} [CommRing R] (A : κ → ι → R) :
    (ι →₀ ℕ) ⊕ (ι →₀ ℕ) × κ → MvPolynomial ι R
  | .inl m => if m.support ∈ augFaces L then 0 else monomial m 1
  | .inr (m, r) => monomial m 1 * ∑ v, C (A r v) * X v

variable {L}

theorem idealGenerator_mem {κ R : Type*} [CommRing R] (A : κ → ι → R)
    (t : (ι →₀ ℕ) ⊕ (ι →₀ ℕ) × κ) : idealGenerator L A t ∈ faceFormIdeal L A := by
  rcases t with m | ⟨m, r⟩
  · rw [idealGenerator]
    split_ifs with hm
    · exact Ideal.zero_mem _
    · exact monomial_mem_faceFormIdeal hm 1
  · exact Ideal.mul_mem_left _ _ (row_mem_faceFormIdeal r)

theorem map_idealGenerator {κ R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (A : κ → ι → R) (t : (ι →₀ ℕ) ⊕ (ι →₀ ℕ) × κ) :
    map f (idealGenerator L A t) = idealGenerator L (fun r v => f (A r v)) t := by
  rcases t with m | ⟨m, r⟩
  · rw [idealGenerator, idealGenerator]
    split_ifs with hm
    · exact map_zero _
    · rw [map_monomial, map_one]
  · simp only [idealGenerator, map_mul, map_sum, map_monomial, map_one, map_C, map_X]

/-- The degree of a generator. -/
def generatorDegree {κ : Type*} : (ι →₀ ℕ) ⊕ (ι →₀ ℕ) × κ → ℕ
  | .inl m => m.degree
  | .inr (m, _) => m.degree + 1

theorem idealGenerator_isHomogeneous {κ R : Type*} [CommRing R] (A : κ → ι → R)
    (t : (ι →₀ ℕ) ⊕ (ι →₀ ℕ) × κ) : (idealGenerator L A t).IsHomogeneous (generatorDegree t) := by
  rcases t with m | ⟨m, r⟩
  · rw [idealGenerator]
    split_ifs with hm
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_monomial 1 rfl
  · exact (isHomogeneous_monomial (1 : R) rfl).mul
      (IsHomogeneous.sum _ _ _ fun v _ => (zero_add 1) ▸
        (isHomogeneous_C ι (A r v)).mul (isHomogeneous_X R v))

/-- The homogeneous polynomials of degree `i` in the ideal are linear combinations of generators of
degree `i`. -/
theorem mem_span_idealGenerator {κ K : Type*} [Field K] {A : κ → ι → K} {i : ℕ}
    {f : MvPolynomial ι K} (hf : f.IsHomogeneous i) (hfI : f ∈ faceFormIdeal L A) :
    f ∈ Submodule.span K
      (Set.range fun t : {t : (ι →₀ ℕ) ⊕ (ι →₀ ℕ) × κ // generatorDegree t = i} =>
        idealGenerator L A t) := by
  let N := Submodule.span K (Set.range fun t : {t : (ι →₀ ℕ) ⊕ (ι →₀ ℕ) × κ //
    generatorDegree t = i} => idealGenerator L A t)
  have key (t) : (N.mkQ ∘ₗ homogeneousComponent i) (idealGenerator L A t) = 0 := by
    rw [LinearMap.comp_apply, homogeneousComponent_of_mem (idealGenerator_isHomogeneous A t)]
    split_ifs with hij
    · exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨⟨t, hij.symm⟩, rfl⟩)
    · exact map_zero _
  have h := eq_zero_of_mem_faceFormIdeal (N.mkQ ∘ₗ homogeneousComponent i) (fun m hm => ?_)
    (fun m r => key (.inr (m, r))) hfI
  · rw [LinearMap.comp_apply, homogeneousComponent_of_mem hf, ite_eq_left rfl] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  · have h1 := key (.inl m)
    rwa [idealGenerator, ite_eq_right hm] at h1

/-- The dimension of the ideal in degree `i`. -/
theorem finrank_quotientPiece_add {K : Type*} [Field K] (I : Ideal (MvPolynomial ι K)) (i : ℕ) :
    finrank K (quotientPiece I i) +
      finrank K ↥(I.restrictScalars K ⊓ homogeneousSubmodule ι K i) =
        finrank K (homogeneousSubmodule ι K i) := by
  let f := (I.restrictScalars K).mkQ.domRestrict (homogeneousSubmodule ι K i)
  have h1 : (LinearMap.ker f).map (homogeneousSubmodule ι K i).subtype =
      I.restrictScalars K ⊓ homogeneousSubmodule ι K i := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(Submodule.Quotient.mk_eq_zero _).mp hq, q.2⟩
    · exact fun h => ⟨⟨p, h.2⟩, (Submodule.Quotient.mk_eq_zero _).mpr h.1, rfl⟩
  rw [← h1, ← (Submodule.equivMapOfInjective (homogeneousSubmodule ι K i).subtype
    Subtype.val_injective (LinearMap.ker f)).finrank_eq,
    ← f.finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  rfl

/-- **Semicontinuity of the dimensions.** For every map `p₀` from the vertices to `ℝ^d` and every
degree `i` there is a polynomial `q` with rational coefficients in the coordinates such that
`q(p₀) ≠ 0` and `dim A_i(p) ≤ dim A_i(p₀)` for all `p` with `q(p) ≠ 0`. -/
theorem exists_polynomial_finrank_quotientPiece_le (p₀ : ι → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    ∃ q : MvPolynomial (ι × Fin d) ℚ, aeval (fun x : ι × Fin d => p₀ x.1 x.2) q ≠ 0 ∧
      ∀ p : ι → EuclideanSpace ℝ (Fin d), aeval (fun x : ι × Fin d => p x.1 x.2) q ≠ 0 →
        finrank ℝ (quotientPiece (affineIdeal L p) i) ≤
          finrank ℝ (quotientPiece (affineIdeal L p₀) i) := by
  classical
  let T := (ι →₀ ℕ) ⊕ (ι →₀ ℕ) × Option (Fin d)
  let D := {m : ι →₀ ℕ // m ∈ finsuppAntidiag univ i}
  have : Finite D := inferInstanceAs (Finite ↥(finsuppAntidiag univ i))
  -- the coefficients in degree `i`
  let c : MvPolynomial ι ℝ →ₗ[ℝ] (D → ℝ) := LinearMap.pi fun m => lcoeff ℝ m.1
  have hc {f : MvPolynomial ι ℝ} (hf : f.IsHomogeneous i) (h : c f = 0) : f = 0 := by
    ext m
    by_cases hm : m.degree = i
    · exact congrFun h ⟨m, mem_finsuppAntidiag.mpr
        ⟨by rw [← hm, Finsupp.degree_eq_sum], subset_univ _⟩⟩
    · exact hf.coeff_eq_zero hm
  -- the generators for a matrix of variables
  let A : Option (Fin d) → ι → MvPolynomial (ι × Fin d) ℚ := fun r v =>
    r.elim 1 fun j => X (v, j)
  have hA (p : ι → EuclideanSpace ℝ (Fin d)) (t : T) (m : D) :
      aeval (R := ℚ) (S₁ := ℝ) (fun x : ι × Fin d => (p x.1 x.2 : ℝ))
        ((idealGenerator L A t).coeff m.1) =
        c (idealGenerator L (affineRows p) t) m := by
    have h1 : affineRows p = fun r v => (aeval (R := ℚ) (S₁ := ℝ)
        (fun x : ι × Fin d => (p x.1 x.2 : ℝ))).toRingHom (A r v) := by
      funext r v
      cases r with
      | none => exact (map_one _).symm
      | some j => exact (aeval_X (R := ℚ) (fun x : ι × Fin d => (p x.1 x.2 : ℝ)) (v, j)).symm
    rw [h1, ← map_idealGenerator]
    exact (coeff_map _ _ _).symm
  -- a basis of the ideal in degree `i` at `p₀`
  let g : {t : T // generatorDegree t = i} → MvPolynomial ι ℝ :=
    fun t => idealGenerator L (affineRows p₀) t
  obtain ⟨b, -, -, hspan, hbi⟩ := exists_linearIndepOn_extension (K := ℝ) (v := g)
    (s := ∅) (linearIndepOn_empty _ _) (Set.subset_univ _)
  have hker {f : MvPolynomial ι ℝ} (hf : f ∈ Submodule.span ℝ (Set.range fun t : b => g t)) :
      f.IsHomogeneous i := by
    refine (Submodule.span_le (p := homogeneousSubmodule ι ℝ i)).mpr ?_ hf
    rintro _ ⟨t, rfl⟩
    have h := idealGenerator_isHomogeneous (L := L) (affineRows p₀) t.1.1
    rwa [t.1.2] at h
  have h0 : LinearIndependent ℝ (c ∘ fun t : b => g t) := by
    refine hbi.map (Submodule.disjoint_def.mpr fun f hf h => hc (hker hf) h)
  obtain ⟨q, hq, h⟩ := exists_polynomial_linearIndependent
    (y₀ := fun x : ι × Fin d => p₀ x.1 x.2)
    (fun (t : b) (m : D) => (idealGenerator L A t.1.1).coeff m.1) (by
      simp only [hA]
      exact h0)
  refine ⟨q, hq, fun p hp => ?_⟩
  have h2 := h _ hp
  simp only [hA] at h2
  have := h0.finite
  have := Fintype.ofFinite b
  -- the generators in `b` are linearly independent in the ideal at `p`
  let N (p : ι → EuclideanSpace ℝ (Fin d)) : Submodule ℝ (MvPolynomial ι ℝ) :=
    (affineIdeal L p).restrictScalars ℝ ⊓ homogeneousSubmodule ι ℝ i
  have hN (p₁) : FiniteDimensional ℝ (N p₁) := Submodule.finiteDimensional_of_le inf_le_right
  have h3 : Fintype.card b ≤ finrank ℝ (N p) := by
    have h9 (t : b) : idealGenerator L (affineRows p) t.1.1 ∈ N p := by
      have h := idealGenerator_isHomogeneous (L := L) (affineRows p) t.1.1
      rw [t.1.2] at h
      exact ⟨idealGenerator_mem _ _, h⟩
    let g' : b → N p := fun t => ⟨idealGenerator L (affineRows p) t.1.1, h9 t⟩
    have h4 : LinearIndependent ℝ g' :=
      LinearIndependent.of_comp (c ∘ₗ (N p).subtype) h2
    exact h4.fintype_card_le_finrank
  have h5 : finrank ℝ (N p₀) ≤ Fintype.card b := by
    have h6 : N p₀ ≤ Submodule.span ℝ (Set.range fun t : b => g t) := fun f hf => by
      refine Submodule.span_le.mpr ?_ (mem_span_idealGenerator hf.2 hf.1)
      rintro _ ⟨t, rfl⟩
      rw [Set.range_comp' g Subtype.val, Subtype.range_coe]
      exact hspan ⟨t, Set.mem_univ _, rfl⟩
    have := FiniteDimensional.span_of_finite ℝ (Set.finite_range fun t : b => g t)
    exact (Submodule.finrank_mono h6).trans (finrank_range_le_card _)
  have h7 := finrank_quotientPiece_add (affineIdeal L p) i
  have h8 := finrank_quotientPiece_add (affineIdeal L p₀) i
  change _ + finrank ℝ (N p) = _ at h7
  change _ + finrank ℝ (N p₀) = _ at h8
  omega

end Semicontinuity

/-! ### Generic points -/

open Cardinal in
/-- There are finite families of real numbers of every size that are algebraically independent over
the rational numbers. -/
theorem exists_algebraicIndependent_real (σ : Type*) [Finite σ] :
    ∃ x : σ → ℝ, AlgebraicIndependent ℚ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have : Algebra.Transcendental ℚ ℝ := Algebra.transcendental_iff_not_isAlgebraic.mpr fun _ => by
    have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
    rw [mk_real, Cardinal.mkRat, max_self] at h
    exact aleph0_lt_continuum.not_ge h
  have : Nonempty s := hs.nonempty_iff_transcendental.mpr this
  have h1 : ℵ₀ ≤ #s := by
    by_contra! h
    have h2 := hs.lift_cardinalMk_eq_max_lift
    simp only [lift_id, mk_real, Cardinal.mkRat, max_eq_left h.le, max_self] at h2
    exact aleph0_lt_continuum.ne' h2
  have : Infinite s := Cardinal.infinite_iff.mpr h1
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  exact ⟨fun a => (Infinite.natEmbedding s (e a) : ℝ), hs.1.comp _
    ((Infinite.natEmbedding s).injective.comp (Fin.val_injective.comp e.injective))⟩

end TopComb.GNumbers
