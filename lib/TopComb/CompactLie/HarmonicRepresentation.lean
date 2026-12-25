module

public import TopComb.BurnsideRingLie.Characters.SphereUnits
public import TopComb.CompactLie.SpecialOrthogonalTorus
public import TopComb.RealAlg.HarmonicPolynomials

/-!
# The representation of the rotation group on spherical harmonics

The rotation group `SO(ι)` acts on the space `H(ι, l)` of the homogeneous harmonic polynomials of
degree `l` with real coefficients by `(g f)(u) = f(g⁻¹ u)`.

* `TopComb.Harmonic.harmonicRep`: this representation, with `eval_harmonicRep`;
* `TopComb.Harmonic.exists_orthogonal_model`: there is an invariant inner product, that is, an
  isomorphic orthogonal representation;
* `TopComb.Harmonic.exists_differentiable_action`: the action of an orthogonal representation
  isomorphic to `H(ι, l)` is the restriction of a differentiable map defined for all matrices.
-/

@[expose] public section

noncomputable section

open MvPolynomial Matrix Module Finset

namespace TopComb.Harmonic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The representation of `SO(ι)` on the harmonic polynomials of degree `l`,
`(g f)(u) = f(g⁻¹ u)`. -/
def harmonicRep (l : ℕ) : Representation ℝ (specialOrthogonalGroup ι ℝ) (harmonics ι ℝ l) where
  toFun g := (subst (g : Matrix ι ι ℝ)ᵀ).toLinearMap.restrict fun _ hp =>
    subst_mem_harmonics (by rw [transpose_transpose, BlockTorus.coe_transpose_mul]) hp
  map_one' := LinearMap.ext fun p => Subtype.ext (by
    change subst ((1 : Matrix ι ι ℝ)ᵀ) p.1 = p.1
    rw [transpose_one, subst_one])
  map_mul' g h := LinearMap.ext fun p => Subtype.ext (by
    change subst (((g : Matrix ι ι ℝ) * (h : Matrix ι ι ℝ))ᵀ) p.1 =
      subst ((g : Matrix ι ι ℝ)ᵀ) (subst ((h : Matrix ι ι ℝ)ᵀ) p.1)
    rw [transpose_mul, subst_subst])

theorem coe_harmonicRep {l : ℕ} (g : specialOrthogonalGroup ι ℝ) (p : harmonics ι ℝ l) :
    (harmonicRep ι l g p : MvPolynomial ι ℝ) = subst (g : Matrix ι ι ℝ)ᵀ p := rfl

/-- The action on the harmonic polynomials is `(g f)(u) = f(g⁻¹ u)`. -/
theorem eval_harmonicRep {l : ℕ} (g : specialOrthogonalGroup ι ℝ) (p : harmonics ι ℝ l)
    (u : ι → ℝ) : eval u (harmonicRep ι l g p : MvPolynomial ι ℝ) =
      eval (((g⁻¹ : specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) *ᵥ u) (p : MvPolynomial ι ℝ) := by
  rw [coe_harmonicRep, eval_subst, BlockTorus.coe_inv_eq]

omit [DecidableEq ι] in
theorem differentiable_coeff_subst (p : MvPolynomial ι ℝ) (d : ι →₀ ℕ) :
    Differentiable ℝ fun A : Matrix ι ι ℝ => (subst A p).coeff d := by
  classical
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    simp only [algHom_C, algebraMap_eq]
    exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    open scoped Matrix.Norms.Operator in
    exact (hp d).fun_add (hq d)
  | mul_X p i hp =>
    simp only [map_mul, subst_X, mul_sum, MvPolynomial.coeff_sum]
    open scoped Matrix.Norms.Operator in
    refine Differentiable.fun_sum fun j _ => ?_
    have h (A : Matrix ι ι ℝ) : (subst A p * (C (A i j) * X j)).coeff d =
        A i j * if j ∈ d.support then (subst A p).coeff (d - Finsupp.single j 1) else 0 := by
      rw [mul_left_comm, coeff_C_mul, coeff_mul_X']
    simp only [h]
    have h1 : Differentiable ℝ fun A : Matrix ι ι ℝ => A i j :=
      (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).differentiable
    split_ifs
    · open scoped Matrix.Norms.Operator in
      exact h1.fun_mul (hp _)
    · simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [DecidableEq ι] [FiniteDimensional ℝ V] in
theorem differentiable_linearMap_subst (T : MvPolynomial ι ℝ →ₗ[ℝ] V) {l : ℕ}
    {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous l) :
    Differentiable ℝ fun A : Matrix ι ι ℝ => T (subst A p) := by
  classical
  have h (A : Matrix ι ι ℝ) : T (subst A p) = ∑ d ∈ univ.finsuppAntidiag l,
      (subst A p).coeff d • T (monomial d 1) := by
    conv_lhs => rw [(subst A p).as_sum, map_sum]
    refine (sum_subset (fun d hd => ?_) fun d _ hd => ?_).trans
      (sum_congr rfl fun d _ => ?_)
    · have h1 := isHomogeneous_subst A hp (mem_support_iff.1 hd)
      have h2 : d.degree = l := by rwa [Finsupp.degree_eq_weight_one]
      exact mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum d).symm.trans h2, subset_univ _⟩
    · rw [notMem_support_iff.1 hd, monomial_zero, map_zero]
    · rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  simp only [h]
  open scoped Matrix.Norms.Operator in
  exact Differentiable.fun_sum fun d _ => (differentiable_coeff_subst p d).smul_const _

/-- The action on a representation isomorphic to `H(ι, l)` is the restriction of a differentiable
map `Φ`, defined for all matrices. -/
theorem exists_differentiable_action {l : ℕ} (e : V ≃ₗ[ℝ] harmonics ι ℝ l) :
    ∃ Φ : Matrix ι ι ℝ × V → V, Differentiable ℝ Φ ∧
      ∀ (g : specialOrthogonalGroup ι ℝ) (v : V),
        Φ ((g : Matrix ι ι ℝ), v) = e.symm (harmonicRep ι l g (e v)) := by
  obtain ⟨T, hT⟩ := e.symm.toLinearMap.exists_extend
  let b := finBasis ℝ V
  refine ⟨fun p => ∑ i, b.repr p.2 i • T (subst p.1ᵀ (e (b i)).1), ?_, fun g v => ?_⟩
  · open scoped Matrix.Norms.Operator in
    refine Differentiable.fun_sum fun i _ => ?_
    open scoped Matrix.Norms.Operator in
    have h1 : Differentiable ℝ fun p : Matrix ι ι ℝ × V => b.repr p.2 i :=
      (LinearMap.toContinuousLinearMap ((Finsupp.lapply i).comp b.repr.toLinearMap)
        ).differentiable.comp differentiable_snd
    open scoped Matrix.Norms.Operator in
    have h2 : Differentiable ℝ fun p : Matrix ι ι ℝ × V => p.1ᵀ :=
      (LinearMap.toContinuousLinearMap
        (transposeLinearEquiv ι ι ℝ ℝ).toLinearMap).differentiable.comp differentiable_fst
    open scoped Matrix.Norms.Operator in
    exact h1.fun_smul ((differentiable_linearMap_subst T (e (b i)).2.1).comp h2)
  · have h1 (p : harmonics ι ℝ l) : e.symm p = T p.1 := (LinearMap.congr_fun hT p).symm
    rw [h1, coe_harmonicRep]
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]

/-- There is an orthogonal representation isomorphic to `H(ι, l)`. -/
theorem exists_orthogonal_model (l : ℕ) :
    ∃ (N : ℕ) (ρ : specialOrthogonalGroup ι ℝ →* (EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin N))) (e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] harmonics ι ℝ l),
      ∀ g v, e (ρ g v) = harmonicRep ι l g (e v) := by
  obtain ⟨N, τ, e, hτ, -, he⟩ := exists_orthogonal_representation (harmonicRep ι l)
    fun f v => by
      obtain ⟨T, hT⟩ := f.exists_extend
      have h (g : specialOrthogonalGroup ι ℝ) :
          f (harmonicRep ι l g v) = T (subst (g : Matrix ι ι ℝ)ᵀ v.1) :=
        (LinearMap.congr_fun hT _).symm
      simp only [h]
      exact (differentiable_linearMap_subst T v.2.1).continuous.comp
        (continuous_subtype_val.matrix_transpose)
  refine ⟨N, ⟨⟨fun g => ⟨.ofLinearMap (τ g) (τ g⁻¹) ?_ ?_, hτ g⟩, ?_⟩, ?_⟩, e.symm, fun g v => ?_⟩
  · rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  · rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  · ext1 v
    change τ 1 v = v
    rw [map_one]
    rfl
  · intro g h
    ext1 v
    change τ (g * h) v = τ g (τ h v)
    rw [map_mul]
    rfl
  · have h := he g (e.symm v)
    rw [e.apply_symm_apply] at h
    exact e.symm_apply_eq.2 h.symm

end TopComb.Harmonic
