module

public import TopComb.GNumbers.LevelAlgebras
public import TopComb.GNumbers.Stars
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Affine stresses as polynomials

Let `L` be a finite complex on the vertex set `ι` and `A` a matrix with rows indexed by `κ` and
columns indexed by `ι`, over a field `K` of characteristic zero. Each row gives a linear form
`θ_r = ∑ A r v x_v` and a differential operator `∂_{θ_r} = ∑ A r v ∂/∂x_v`.

* `TopComb.GNumbers.affineStress L A i`: the space of the homogeneous polynomials `ω` of degree `i`
  whose monomials are supported on faces of `L` and that satisfy `∂_{θ_r} ω = 0` for all rows.
* `TopComb.GNumbers.affineRows p`: the rows `(p v)_1, …, (p v)_d` and `1, …, 1` for a map `p` from
  the vertices to `ℝ^d`. With these rows `affineStress` is the space of affine `i`-stresses of
  `(L, p)` in arXiv:2604.16905 (`TopComb.GNumbers.mem_affineStress_affineRows`), and
  `TopComb.GNumbers.affineIdeal L p` is the ideal of the ring `A(L)`, the quotient of the face ring
  by the forms `∑ (p v)_j x_v` and `∑ x_v`.
* `TopComb.GNumbers.mem_faceFormIdeal_iff_forall_affineStress`: **duality.** The pairing
  `⟨x^m, x^n⟩ = m!` for `m = n`, and `0` otherwise, identifies the stresses of degree `i` with the
  linear functionals on the part `A_i` of the quotient by `faceFormIdeal L A`.
* `TopComb.GNumbers.finrank_affineStress`: the dimension of the space of stresses is `dim A_i`.
* `TopComb.GNumbers.affineStress_eq_span_pderiv_iff`: **every `i`-stress is a linear combination of
  partial derivatives of `(i + 1)`-stresses if and only if the socle of `A` is zero in degree `i`**.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905, Section 3.1 and Section 6.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.GTheorem Module Finset

namespace TopComb.GNumbers

/-! ### The ideal of the nonfaces and of linear forms as a vector space -/

section Generators

variable {ι κ K W : Type*} [Fintype ι] [Field K] [AddCommGroup W] [Module K W]
  {L : PreAbstractSimplicialComplex ι} {A : κ → ι → K}

/-- A linear map vanishes on the ideal if it vanishes on the monomials of the nonfaces and on the
products of the monomials with the linear forms. -/
theorem eq_zero_of_mem_faceFormIdeal (φ : MvPolynomial ι K →ₗ[K] W)
    (h1 : ∀ m : ι →₀ ℕ, m.support ∉ augFaces L → φ (monomial m 1) = 0)
    (h2 : ∀ (m : ι →₀ ℕ) (r : κ), φ (monomial m 1 * ∑ v, C (A r v) * X v) = 0)
    {f : MvPolynomial ι K} (hf : f ∈ faceFormIdeal L A) : φ f = 0 := by
  have key : ∀ s : MvPolynomial ι K, (∀ m : ι →₀ ℕ, φ (monomial m 1 * s) = 0) →
      ∀ g, φ (g * s) = 0 := fun s hs g => by
    have h : φ ∘ₗ LinearMap.mulRight K s = 0 := (basisMonomials ι K).ext fun m => by
      rw [coe_basisMonomials]
      exact hs m
    exact LinearMap.congr_fun h g
  suffices h : ∀ g, φ (g * f) = 0 by simpa using h 1
  rw [faceFormIdeal] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    refine key f fun m => ?_
    rcases hf with ⟨m', hm', rfl⟩ | ⟨r, rfl⟩
    · rw [monomial_mul_monomial, one_mul]
      refine h1 _ fun h => hm' (augFaces_down _ h _ fun v hv => ?_)
      rw [Finsupp.mem_support_iff] at hv ⊢
      rw [Finsupp.add_apply]
      omega
    · exact h2 m r
  | zero => simp
  | add f f' _ _ hf hf' => exact fun g => by rw [mul_add, map_add, hf, hf', add_zero]
  | smul a f _ hf => exact fun g => by rw [smul_eq_mul, ← mul_assoc, hf]

theorem monomial_mul_row (m : ι →₀ ℕ) (a : ι → K) :
    monomial m 1 * ∑ v, C (a v) * X v = ∑ v, a v • monomial (m + Finsupp.single v 1) (1 : K) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [X, C_mul_monomial, monomial_mul_monomial, smul_monomial, one_mul, mul_one, smul_eq_mul,
    mul_one]

end Generators

/-! ### The pairing -/

section Pairing

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The product of the factorials of the exponents. -/
def exponentFactorial (m : ι →₀ ℕ) : ℕ := ∏ v, (m v).factorial

theorem exponentFactorial_add_single (m : ι →₀ ℕ) (v : ι) :
    exponentFactorial (m + Finsupp.single v 1) = exponentFactorial m * (m v + 1) := by
  classical
  rw [exponentFactorial, exponentFactorial, ← Finset.mul_prod_erase _ _ (mem_univ v),
    ← Finset.mul_prod_erase _ _ (mem_univ v)]
  have h : ∏ w ∈ univ.erase v, ((m + Finsupp.single v 1 : ι →₀ ℕ) w).factorial =
      ∏ w ∈ univ.erase v, (m w).factorial :=
    Finset.prod_congr rfl fun w hw => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hw), add_zero]
  rw [h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ring

variable (ι K) in
/-- The symmetric bilinear form on polynomials with `⟨x^m, x^n⟩ = m!` for `m = n` and `0` otherwise.
For polynomials `f` and `ω` of the same degree it is the result of the differential operator
`f(∂)` applied to `ω`. -/
noncomputable def stressPairing : MvPolynomial ι K →ₗ[K] MvPolynomial ι K →ₗ[K] K :=
  (basisMonomials ι K).constr K fun m => (exponentFactorial m : K) • lcoeff K m

theorem stressPairing_monomial (m : ι →₀ ℕ) (ω : MvPolynomial ι K) :
    stressPairing ι K (monomial m 1) ω = exponentFactorial m * ω.coeff m := by
  have h := (basisMonomials ι K).constr_basis K
    (fun m => (exponentFactorial m : K) • lcoeff K m) m
  rw [coe_basisMonomials] at h
  exact LinearMap.congr_fun h ω

theorem stressPairing_symm (f g : MvPolynomial ι K) :
    stressPairing ι K f g = stressPairing ι K g f := by
  classical
  have h : stressPairing ι K = (stressPairing ι K).flip :=
    (basisMonomials ι K).ext fun m => (basisMonomials ι K).ext fun n => by
      rw [coe_basisMonomials, LinearMap.flip_apply, stressPairing_monomial, stressPairing_monomial,
        coeff_monomial, coeff_monomial]
      by_cases hmn : m = n
      · rw [hmn]
      · rw [ite_eq_right hmn, ite_eq_right (Ne.symm hmn), mul_zero, mul_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun h f) g

/-- The multiplication by a variable is adjoint to the partial derivative. -/
theorem stressPairing_X_mul (v : ι) (f ω : MvPolynomial ι K) :
    stressPairing ι K (X v * f) ω = stressPairing ι K f (pderiv v ω) := by
  have h : ((stressPairing ι K).flip ω).comp (LinearMap.mulLeft K (X v)) =
      (stressPairing ι K).flip (pderiv v ω) :=
    (basisMonomials ι K).ext fun m => by
      rw [coe_basisMonomials, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
        LinearMap.mulLeft_apply, X, monomial_mul_monomial, one_mul, add_comm,
        stressPairing_monomial,
        stressPairing_monomial, coeff_pderiv, exponentFactorial_add_single, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      ring
  exact LinearMap.congr_fun h f

theorem stressPairing_monomial_mul_row (m : ι →₀ ℕ) (a : ι → K) (ω : MvPolynomial ι K) :
    stressPairing ι K (monomial m 1 * ∑ v, C (a v) * X v) ω =
      exponentFactorial m * (∑ v, a v • pderiv v ω).coeff m := by
  rw [← stressPairing_monomial, Finset.mul_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← smul_eq_C_mul, mul_smul_comm, map_smul, LinearMap.smul_apply, mul_comm (monomial m 1),
    stressPairing_X_mul, map_smul]

/-- Homogeneous polynomials of different degrees are orthogonal. -/
theorem stressPairing_eq_zero_of_ne {f ω : MvPolynomial ι K} {i j : ℕ} (hf : f.IsHomogeneous j)
    (hω : ω.IsHomogeneous i) (hij : j ≠ i) : stressPairing ι K f ω = 0 := by
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h1 : m.degree = j := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  rw [← mul_one (f.coeff m), ← smul_eq_mul, ← smul_monomial, map_smul, LinearMap.smul_apply,
    stressPairing_monomial, hω.coeff_eq_zero (h1 ▸ hij), mul_zero, smul_zero]

variable [CharZero K]

theorem exponentFactorial_ne_zero (m : ι →₀ ℕ) : (exponentFactorial m : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)

/-- The homogeneous polynomial of degree `i` that represents the functional `φ`. -/
noncomputable def representingPolynomial (φ : MvPolynomial ι K →ₗ[K] K) (i : ℕ) :
    MvPolynomial ι K := by
  classical
  exact ∑ m ∈ finsuppAntidiag univ i,
    monomial m ((exponentFactorial m : K)⁻¹ * φ (monomial m 1))

omit [CharZero K] in
theorem isHomogeneous_representingPolynomial (φ : MvPolynomial ι K →ₗ[K] K) (i : ℕ) :
    (representingPolynomial φ i).IsHomogeneous i := by
  classical
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_sum]
  exact (mem_finsuppAntidiag.mp hm).1

/-- The representation of functionals by polynomials. -/
theorem stressPairing_representingPolynomial (φ : MvPolynomial ι K →ₗ[K] K) {i : ℕ}
    {f : MvPolynomial ι K} (hf : f.IsHomogeneous i) :
    stressPairing ι K f (representingPolynomial φ i) = φ f := by
  classical
  rw [f.as_sum, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : m.degree = i := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  have h2 : m ∈ finsuppAntidiag univ i :=
    mem_finsuppAntidiag.mpr ⟨by rw [← h1, Finsupp.degree_eq_sum], subset_univ _⟩
  rw [← mul_one (f.coeff m), ← smul_eq_mul, ← smul_monomial, map_smul, map_smul,
    LinearMap.smul_apply, stressPairing_monomial, representingPolynomial, coeff_sum,
    Finset.sum_eq_single m (fun n _ hn => by rw [coeff_monomial, ite_eq_right hn])
      (fun h => absurd h2 h), coeff_monomial, ite_eq_left rfl,
    mul_inv_cancel_left₀ (exponentFactorial_ne_zero m)]

end Pairing

/-! ### The space of affine stresses -/

section Stress

variable {ι κ K : Type*} [Fintype ι] [Field K]

/-- **Affine stresses.** The homogeneous polynomials `ω` of degree `i` such that each monomial of
`ω` is supported on a face of `L`, and `∑ A r v ∂ω/∂x_v = 0` for all rows `r` of the matrix `A`. For
the rows `affineRows p` these are the affine `i`-stresses of `(L, p)` in Section 3.1 of
arXiv:2604.16905. -/
noncomputable def affineStress (L : PreAbstractSimplicialComplex ι) (A : κ → ι → K) (i : ℕ) :
    Submodule K (MvPolynomial ι K) where
  carrier := {ω | ω.IsHomogeneous i ∧ (∀ m, ω.coeff m ≠ 0 → m.support ∈ augFaces L) ∧
    ∀ r, ∑ v, A r v • pderiv v ω = 0}
  add_mem' := fun {ω ω'} h h' => ⟨h.1.add h'.1, fun m hm => by
    by_cases h0 : ω.coeff m = 0
    · refine h'.2.1 m fun h1 => hm ?_
      rw [coeff_add, h0, h1, add_zero]
    · exact h.2.1 m h0, fun r => by
    simp only [map_add, smul_add, Finset.sum_add_distrib, h.2.2 r, h'.2.2 r, add_zero]⟩
  zero_mem' := ⟨isHomogeneous_zero _ _ _, fun m hm => absurd rfl hm, fun r => by
    simp only [map_zero, smul_zero, Finset.sum_const_zero]⟩
  smul_mem' := fun a ω h => ⟨(homogeneousSubmodule ι K i).smul_mem a h.1, fun m hm =>
    h.2.1 m fun h0 => hm (by rw [coeff_smul, h0, smul_zero]), fun r => by
    have h1 := congrArg (a • ·) (h.2.2 r)
    simpa only [Derivation.map_smul, smul_comm a, Finset.smul_sum, smul_zero] using h1⟩

variable {L : PreAbstractSimplicialComplex ι} {A : κ → ι → K} {i : ℕ} {ω : MvPolynomial ι K}

theorem mem_affineStress : ω ∈ affineStress L A i ↔ ω.IsHomogeneous i ∧
    (∀ m, ω.coeff m ≠ 0 → m.support ∈ augFaces L) ∧ ∀ r, ∑ v, A r v • pderiv v ω = 0 := Iff.rfl

theorem affineStress_le : affineStress L A i ≤ homogeneousSubmodule ι K i := fun _ h => h.1

instance : FiniteDimensional K (affineStress L A i) :=
  Submodule.finiteDimensional_of_le affineStress_le

/-- The stresses are orthogonal to the ideal. -/
theorem stressPairing_eq_zero_of_mem (hω : ω ∈ affineStress L A i) {f : MvPolynomial ι K}
    (hf : f ∈ faceFormIdeal L A) : stressPairing ι K f ω = 0 := by
  refine eq_zero_of_mem_faceFormIdeal ((stressPairing ι K).flip ω) (fun m hm => ?_)
    (fun m r => ?_) hf
  · rw [LinearMap.flip_apply, stressPairing_monomial,
      not_not.mp fun h => hm (hω.2.1 m h), mul_zero]
  · rw [LinearMap.flip_apply, stressPairing_monomial_mul_row, hω.2.2 r]
    exact mul_zero _

/-- A monomial in the ideal does not occur in the stresses. -/
theorem coeff_eq_zero_of_monomial_mem [CharZero K] (hω : ω ∈ affineStress L A i) {m : ι →₀ ℕ}
    (hm : monomial m 1 ∈ faceFormIdeal L A) : ω.coeff m = 0 := by
  have h := stressPairing_eq_zero_of_mem hω hm
  rw [stressPairing_monomial] at h
  exact (mul_eq_zero.mp h).resolve_left (exponentFactorial_ne_zero m)

/-- The partial derivatives of an `(i + 1)`-stress are `i`-stresses. -/
theorem pderiv_mem_affineStress (hω : ω ∈ affineStress L A (i + 1)) (v : ι) :
    pderiv v ω ∈ affineStress L A i := by
  classical
  refine ⟨hω.1.pderiv, fun m hm => ?_, fun r => ?_⟩
  · rw [coeff_pderiv] at hm
    refine augFaces_down _ (hω.2.1 _ (left_ne_zero_of_mul hm)) _ fun w hw => ?_
    rw [Finsupp.mem_support_iff] at hw ⊢
    rw [Finsupp.add_apply]
    omega
  · have h : ∀ w, pderiv w (pderiv v ω) = pderiv v (pderiv w ω) := fun w => by
      ext m
      simp only [coeff_pderiv, Finsupp.add_apply]
      rw [add_right_comm]
      by_cases hvw : v = w
      · rw [hvw]
      · rw [Finsupp.single_eq_of_ne hvw, Finsupp.single_eq_of_ne (Ne.symm hvw), add_zero, add_zero]
        ring
    have h1 := congrArg (pderiv v) (hω.2.2 r)
    rw [map_sum, map_zero] at h1
    simpa only [h, Derivation.map_smul] using h1

variable [CharZero K]

/-- A functional that vanishes on the ideal is represented by a stress. -/
theorem representingPolynomial_mem {φ : MvPolynomial ι K →ₗ[K] K}
    (hφ : ∀ f ∈ faceFormIdeal L A, φ f = 0) : representingPolynomial φ i ∈ affineStress L A i := by
  have key : ∀ {f : MvPolynomial ι K} {j : ℕ}, f.IsHomogeneous j → f ∈ faceFormIdeal L A →
      stressPairing ι K f (representingPolynomial φ i) = 0 := fun {f j} hf hfI => by
    by_cases hij : j = i
    · subst hij
      rw [stressPairing_representingPolynomial φ hf, hφ f hfI]
    · exact stressPairing_eq_zero_of_ne hf (isHomogeneous_representingPolynomial φ i) hij
  refine ⟨isHomogeneous_representingPolynomial φ i, fun m hm => ?_, fun r => ?_⟩
  · by_contra h
    have h1 := key (isHomogeneous_monomial 1 rfl) (monomial_mem_faceFormIdeal h 1)
    rw [stressPairing_monomial] at h1
    exact hm ((mul_eq_zero.mp h1).resolve_left (exponentFactorial_ne_zero m))
  · ext m
    have hrow : (∑ v, C (A r v) * X v : MvPolynomial ι K).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun v _ => (zero_add 1) ▸
        (isHomogeneous_C ι (A r v)).mul (isHomogeneous_X K v)
    have h1 := key ((isHomogeneous_monomial (1 : K) (rfl : m.degree = _)).mul hrow)
      ((faceFormIdeal L A).mul_mem_left _ (row_mem_faceFormIdeal r))
    rw [stressPairing_monomial_mul_row] at h1
    exact (mul_eq_zero.mp h1).resolve_left (exponentFactorial_ne_zero m)

/-- **Duality of stresses and the quotient ring.** A homogeneous polynomial of degree `i` is in the
ideal of the nonfaces and of the linear forms if and only if it is orthogonal to all `i`-stresses.
-/
theorem mem_faceFormIdeal_iff_forall_affineStress {f : MvPolynomial ι K} (hf : f.IsHomogeneous i) :
    f ∈ faceFormIdeal L A ↔ ∀ ω ∈ affineStress L A i, stressPairing ι K f ω = 0 := by
  refine ⟨fun h ω hω => stressPairing_eq_zero_of_mem hω h, fun h => ?_⟩
  by_contra hfI
  obtain ⟨φ, hφ, hI⟩ := Submodule.exists_le_ker_of_notMem
    (p := (faceFormIdeal L A).restrictScalars K) hfI
  refine hφ ?_
  rw [← stressPairing_representingPolynomial φ hf]
  exact h _ (representingPolynomial_mem fun g hg => hI hg)

/-- **The dimension of the space of `i`-stresses** is the dimension of the part of degree `i` of the
quotient ring. -/
theorem finrank_affineStress :
    finrank K (affineStress L A i) = finrank K (quotientPiece (faceFormIdeal L A) i) := by
  let f : homogeneousSubmodule ι K i →ₗ[K] Dual K (affineStress L A i) :=
    ((LinearMap.lcomp K K (affineStress L A i).subtype).comp (stressPairing ι K)).domRestrict _
  have hf : ∀ p ω, f p ω = stressPairing ι K p ω := fun _ _ => rfl
  rw [finrank_quotientPiece_eq_finrank_range f fun p => ?_]
  · have h : (LinearMap.range f).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro ω hω
      rw [Submodule.mem_dualCoannihilator] at hω
      rw [Submodule.mem_bot]
      ext m
      by_cases hm : m.degree = i
      · have h1 := hω _ ⟨⟨monomial m 1, isHomogeneous_monomial 1 hm⟩, rfl⟩
        rw [hf, stressPairing_monomial] at h1
        exact (mul_eq_zero.mp h1).resolve_left (exponentFactorial_ne_zero m)
      · exact ω.2.1.coeff_eq_zero hm
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range f)
    rw [h, finrank_bot, add_zero] at h1
    exact h1.symm
  · rw [mem_faceFormIdeal_iff_forall_affineStress p.2]
    exact ⟨fun h ω hω => LinearMap.congr_fun h ⟨ω, hω⟩, fun h => LinearMap.ext fun ω => h ω ω.2⟩

/-- **Derivatives of stresses and the socle.** Every `i`-stress is a linear combination of partial
derivatives of `(i + 1)`-stresses if and only if the socle of the quotient ring is zero in degree
`i`. -/
theorem affineStress_eq_span_pderiv_iff :
    affineStress L A i =
        Submodule.span K {η | ∃ ω ∈ affineStress L A (i + 1), ∃ v, η = pderiv v ω} ↔
      soclePiece (faceFormIdeal L A) i = ⊥ := by
  have hsoc : soclePiece (faceFormIdeal L A) i = ⊥ ↔
      ∀ p, IsSocle (faceFormIdeal L A) i p → p ∈ faceFormIdeal L A := by
    rw [soclePiece, Submodule.eq_bot_iff]
    constructor
    · exact fun h p hp => (Submodule.Quotient.mk_eq_zero _).mp (h _ ⟨p, hp, rfl⟩)
    · rintro h _ ⟨p, hp, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (h p hp)
  rw [hsoc]
  have hle : Submodule.span K {η | ∃ ω ∈ affineStress L A (i + 1), ∃ v, η = pderiv v ω} ≤
      affineStress L A i := Submodule.span_le.mpr (by
    rintro _ ⟨ω, hω, v, rfl⟩
    exact pderiv_mem_affineStress hω v)
  constructor
  · intro h p hp
    rw [mem_faceFormIdeal_iff_forall_affineStress hp.1, h]
    intro η hη
    induction hη using Submodule.span_induction with
    | mem η hη =>
      obtain ⟨ω, hω, v, rfl⟩ := hη
      rw [← stressPairing_X_mul]
      exact stressPairing_eq_zero_of_mem hω (hp.2 v)
    | zero => rw [map_zero]
    | add η η' _ _ h h' => rw [map_add, h, h', add_zero]
    | smul a η _ h => rw [map_smul, h, smul_zero]
  · intro h
    refine le_antisymm (fun ω hω => ?_) hle
    by_contra hωD
    obtain ⟨φ, hφ, hD⟩ := Submodule.exists_le_ker_of_notMem hωD
    have h1 := isHomogeneous_representingPolynomial φ i
    refine hφ ?_
    rw [← stressPairing_representingPolynomial φ hω.1, stressPairing_symm]
    refine stressPairing_eq_zero_of_mem hω (h _ ⟨h1, fun v => ?_⟩)
    rw [mem_faceFormIdeal_iff_forall_affineStress (i := i + 1)
      (by simpa [add_comm] using (isHomogeneous_X K v).mul h1)]
    intro η hη
    have h2 := stressPairing_representingPolynomial φ (hη.1.pderiv (i := v))
    rw [Nat.add_sub_cancel] at h2
    rw [stressPairing_X_mul, stressPairing_symm, h2]
    exact hD (Submodule.subset_span ⟨η, hη, v, rfl⟩)

end Stress

/-! ### The rows of an embedding -/

section Embedding

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The coefficients of the linear forms `∑ x_v` (for `none`) and `θ_j = ∑ (p v)_j x_v` of a map `p`
from the vertices to `ℝ^d`. -/
def affineRows (p : ι → EuclideanSpace ℝ (Fin d)) : Option (Fin d) → ι → ℝ
  | none, _ => 1
  | some j, v => p v j

/-- The ideal generated by the monomials of the nonfaces of `L`, the linear forms
`θ_j = ∑ (p v)_j x_v` and the form `∑ x_v`. The quotient is the ring `A(L)` of Section 6 of
arXiv:2604.16905. -/
noncomputable abbrev affineIdeal (L : PreAbstractSimplicialComplex ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) : Ideal (MvPolynomial ι ℝ) := faceFormIdeal L (affineRows p)

variable {L : PreAbstractSimplicialComplex ι} {p : ι → EuclideanSpace ℝ (Fin d)}

/-- The affine `i`-stresses of `(L, p)` as in Section 3.1 of arXiv:2604.16905: the homogeneous
polynomials `ω` of degree `i` that are supported on faces and are annihilated by the operators
`∑ (p v)_j ∂/∂x_v` and `∑ ∂/∂x_v`. -/
theorem mem_affineStress_affineRows {i : ℕ} {ω : MvPolynomial ι ℝ} :
    ω ∈ affineStress L (affineRows p) i ↔ ω.IsHomogeneous i ∧
      (∀ m, ω.coeff m ≠ 0 → m.support ∈ augFaces L) ∧
      (∀ j, ∑ v, p v j • pderiv v ω = 0) ∧ ∑ v, pderiv v ω = 0 := by
  rw [mem_affineStress, Option.forall]
  simp only [affineRows, one_smul]
  exact and_congr_right fun _ => and_congr_right fun _ => and_comm

/-- The values of an affine functional at the points `p v` are the coefficients of a linear form in
the ideal. -/
theorem sum_mem_affineIdeal (l : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ) :
    ∑ v, C (l (p v) + c) * X v ∈ affineIdeal L p := by
  have h : ∑ v, C (l (p v) + c) * X v = (∑ j, C (l (EuclideanSpace.single j 1)) *
      ∑ v, C (affineRows p (some j) v) * X v) + C c * ∑ v, C (affineRows p none v) * X v := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : l (p v) = ∑ j, l (EuclideanSpace.single j 1) * p v j := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (p v)]
      simp [mul_comm]
    rw [h1]
    simp only [affineRows, map_add, map_sum, map_mul, map_one, one_mul, add_mul, Finset.sum_mul,
      mul_assoc]
  rw [h]
  exact Ideal.add_mem _
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (row_mem_faceFormIdeal _))
    (Ideal.mul_mem_left _ _ (row_mem_faceFormIdeal _))

end Embedding

/-! ### Squarefree monomials -/

/-- The product of the variables of a set divides the monomials whose support contains the set. -/
theorem prod_X_dvd_monomial {ι R : Type*} [CommRing R] {s : Finset ι} {m : ι →₀ ℕ}
    (h : s ⊆ m.support) : ∏ v ∈ s, (X v : MvPolynomial ι R) ∣ monomial m 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun v hv => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ h)
  exact dvd_pow_self _ (Finsupp.mem_support_iff.mp (h hv))

/-- The product of the variables of a nonface is in the ideal. -/
theorem prod_X_mem_faceFormIdeal {ι κ R : Type*} [Fintype ι] [CommRing R]
    {L : PreAbstractSimplicialComplex ι} {A : κ → ι → R} {s : Finset ι} (hs : s ∉ augFaces L) :
    ∏ v ∈ s, (X v : MvPolynomial ι R) ∈ faceFormIdeal L A := by
  classical
  have h : ∏ v ∈ s, (X v : MvPolynomial ι R) =
      monomial (Finsupp.indicator s fun _ _ => 1) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
      ← Finset.prod_subset (subset_univ s) fun v _ hv => by
        rw [Finsupp.indicator_of_notMem hv, pow_zero]]
    exact Finset.prod_congr rfl fun v hv => by rw [Finsupp.indicator_of_mem hv, pow_one]
  rw [h]
  refine monomial_mem_faceFormIdeal (fun h' => hs ?_) 1
  refine augFaces_down _ h' s fun v hv => ?_
  rw [Finsupp.mem_support_iff, Finsupp.indicator_of_mem hv]
  exact one_ne_zero

end TopComb.GNumbers
