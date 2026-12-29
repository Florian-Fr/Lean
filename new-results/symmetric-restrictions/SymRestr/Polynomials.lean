module

public import SymRestr.Products
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic

/-!
# Forms as homogeneous polynomials

* `SymRestr.mem_formSpace_iff_polynomial`: the forms of degree `d` on `ℝⁿ` are the functions given
  by the homogeneous polynomials of degree `d` in `n` variables;
* `SymRestr.exists_complex_polynomial`: a form on `ℂˢ = ℝ^{2s}` is a homogeneous polynomial in the
  coordinates `z_j` and their conjugates, unique by `SymRestr.eq_zero_of_eval_conjPoint`;
* `SymRestr.re_eval_conjPoint_mem_formSpace`: the real part of such a polynomial is a form.
-/

@[expose] public section

noncomputable section

open Set Module MvPolynomial ComplexConjugate

namespace SymRestr

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
  {ι : Type*}

/-- A form is a homogeneous polynomial in the coordinates with respect to a basis. -/
theorem exists_polynomial [Fintype ι] (b : Basis ι ℝ V) (Q : Form V d) :
    ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous d ∧ ∀ y, Q y = eval (b.repr y) p := by
  classical
  obtain ⟨M, hM⟩ := mem_formSpace_iff.1 Q.2
  refine ⟨∑ f : Fin d → ι, C (M fun i => b (f i)) * ∏ i, X (f i), ?_, fun y => ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun f _ => ?_
    have h := (isHomogeneous_C ι (M fun i => b (f i))).mul
      (IsHomogeneous.prod Finset.univ (fun i => (X (f i) : MvPolynomial ι ℝ)) (fun _ => 1)
        fun i _ => isHomogeneous_X ℝ _)
    simpa using h
  · rw [hM]
    conv_lhs => rw [← b.sum_repr y]
    have h := M.toMultilinearMap.map_sum fun (_ : Fin d) (j : ι) => b.repr y j • b j
    refine h.trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    refine (M.toMultilinearMap.map_smul_univ _ _).trans ?_
    simp [mul_comm]

/-- Homogeneous polynomials in linear functionals are forms. -/
theorem eval_functionals_mem_formSpace (ℓ : ι → V →L[ℝ] ℝ) {p : MvPolynomial ι ℝ}
    (hp : p.IsHomogeneous d) {f : C(V, ℝ)} (hf : ∀ y, f y = eval (fun i => ℓ i y) p) :
    f ∈ formSpace V d := by
  classical
  have hmon (m : ι →₀ ℕ) : ∀ t : Finset ι, (∏ i ∈ t, (ℓ i : C(V, ℝ)) ^ m i) ∈
      formSpace V (∑ i ∈ t, m i) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using one_mem_formSpace
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul_mem_formSpace (by simpa using pow_mem_formSpace (functional_mem_formSpace (ℓ i)) _)
        ih
  have h : f = ∑ m ∈ p.support, p.coeff m • ∏ i ∈ m.support, (ℓ i : C(V, ℝ)) ^ m i := by
    ext y
    rw [hf, eval_eq, ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ContinuousMap.smul_apply, ContinuousMap.prod_apply]
    rfl
  rw [h]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have hd : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.1 hm)
  exact hd ▸ hmon m m.support

/-- **The forms of degree `d` on `ℝⁿ` are the homogeneous polynomials of degree `d`.** -/
theorem mem_formSpace_iff_polynomial {n : ℕ} {f : C(EuclideanSpace ℝ (Fin n), ℝ)} :
    f ∈ formSpace (EuclideanSpace ℝ (Fin n)) d ↔
      ∃ p : MvPolynomial (Fin n) ℝ, p.IsHomogeneous d ∧ ∀ y, f y = eval y p := by
  constructor
  · intro hf
    exact exists_polynomial (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ⟨f, hf⟩
  · rintro ⟨p, hp, h⟩
    let ℓ (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact eval_functionals_mem_formSpace ℓ hp h

/-- The coefficients of a polynomial after multiplying the variables by constants. -/
theorem coeff_aeval_C_mul_X {σ R : Type*} [Fintype σ] [CommRing R] (c : σ → R)
    (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) : (aeval (fun i => C (c i) * X i) p : MvPolynomial σ R).coeff m =
      (∏ i, c i ^ m i) * p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp_rw [mul_pow, ← C_pow]
    rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← C_mul]
    have h : ∏ i, (X i : MvPolynomial σ R) ^ u i = monomial u 1 := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [h, C_mul_monomial, mul_one, coeff_monomial, coeff_monomial]
    split_ifs with hu
    · rw [hu, mul_comm]
    · rw [mul_zero]
  | add p q hp hq =>
    have h (p q : MvPolynomial σ R) : (p + q).coeff m = p.coeff m + q.coeff m :=
      map_add (coeffAddMonoidHom m) p q
    rw [map_add, h, hp, hq, h, mul_add]

/-! ### Complex coordinates -/

variable {s : ℕ}

/-- The space `ℂˢ` with its real inner product, which is `ℝ^{2s} = ℝ² ⊕ … ⊕ ℝ²`. -/
abbrev CSpace (s : ℕ) : Type := PiLp 2 fun _ : Fin s => ℂ

/-- The point `(z, z̄)` for `z ∈ ℂˢ`. -/
def conjPoint (z : CSpace s) : Fin s ⊕ Fin s → ℂ := Sum.elim (fun j => z j) fun j => conj (z j)

@[simp] theorem conjPoint_inl (z : CSpace s) (j : Fin s) : conjPoint z (.inl j) = z j := rfl

@[simp] theorem conjPoint_inr (z : CSpace s) (j : Fin s) : conjPoint z (.inr j) = conj (z j) := rfl

/-- The real and imaginary parts of the coordinates as functionals on `ℂˢ`. -/
def reIm (s : ℕ) : Fin s ⊕ Fin s → CSpace s →L[ℝ] ℝ :=
  Sum.elim (fun j => Complex.reCLM ∘L PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin s => ℂ) j)
    fun j => Complex.imCLM ∘L PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin s => ℂ) j

@[simp] theorem reIm_inl (j : Fin s) (z : CSpace s) : reIm s (.inl j) z = (z j).re := rfl

@[simp] theorem reIm_inr (j : Fin s) (z : CSpace s) : reIm s (.inr j) z = (z j).im := rfl

/-- The real basis of `ℂˢ` dual to the real and imaginary parts of the coordinates. -/
def reImBasis (s : ℕ) : Basis (Fin s ⊕ Fin s) ℝ (CSpace s) :=
  .ofEquivFun
    { toFun := fun z i => reIm s i z
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _
      invFun := fun x => WithLp.toLp 2 fun j => ⟨x (.inl j), x (.inr j)⟩
      left_inv := fun z => rfl
      right_inv := fun x => funext fun i => by rcases i with j | j <;> rfl }

theorem reImBasis_repr (z : CSpace s) (i : Fin s ⊕ Fin s) :
    (reImBasis s).repr z i = reIm s i z := by
  rw [← Basis.equivFun_apply, reImBasis, Basis.equivFun_ofEquivFun]
  rfl

theorem finrank_cspace (s : ℕ) : finrank ℝ (CSpace s) = 2 * s := by
  rw [finrank_eq_card_basis (reImBasis s)]
  simp [two_mul]

/-- The substitution `x_j = (z_j + z̄_j)/2`, `y_j = (z_j - z̄_j)/(2i)`. -/
def toConj (s : ℕ) : MvPolynomial (Fin s ⊕ Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s ⊕ Fin s) ℂ :=
  aeval (Sum.elim (fun j => C (1 / 2) * (X (.inl j) + X (.inr j)))
    fun j => C (-Complex.I / 2) * (X (.inl j) - X (.inr j)))

/-- The substitution `z_j = x_j + i y_j`, `z̄_j = x_j - i y_j`. -/
def ofConj (s : ℕ) : MvPolynomial (Fin s ⊕ Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s ⊕ Fin s) ℂ :=
  aeval (Sum.elim (fun j => X (.inl j) + C Complex.I * X (.inr j))
    fun j => X (.inl j) - C Complex.I * X (.inr j))

theorem toConj_ofConj (p : MvPolynomial (Fin s ⊕ Fin s) ℂ) : toConj s (ofConj s p) = p := by
  have h : (toConj s).comp (ofConj s) = AlgHom.id ℂ _ := by
    have h1 : (C (1 / 2) + C (1 / 2) : MvPolynomial (Fin s ⊕ Fin s) ℂ) = 1 := by
      rw [← C_add]; norm_num
    have h2 : (C Complex.I * C (-Complex.I / 2) : MvPolynomial (Fin s ⊕ Fin s) ℂ) = C (1 / 2) := by
      rw [← C_mul]
      congr 1
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
    ext i : 1
    rcases i with j | j
    · simp only [toConj, ofConj, AlgHom.comp_apply, aeval_X, Sum.elim_inl, map_add, map_mul,
        Sum.elim_inr, algHom_C, AlgHom.id_apply, algebraMap_eq]
      linear_combination X (.inl j) * h1 + (X (.inl j) - X (.inr j)) * h2
    · simp only [toConj, ofConj, AlgHom.comp_apply, aeval_X, Sum.elim_inl, map_sub, map_mul,
        Sum.elim_inr, algHom_C, AlgHom.id_apply, algebraMap_eq]
      linear_combination X (.inr j) * h1 - (X (.inl j) - X (.inr j)) * h2
  exact DFunLike.congr_fun h p

theorem eval_ofConj (p : MvPolynomial (Fin s ⊕ Fin s) ℂ) (z : CSpace s) :
    eval (fun i => (reIm s i z : ℂ)) (ofConj s p) = eval (conjPoint z) p := by
  rw [ofConj, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  change ((aeval _).comp (aeval _)) p = aeval _ p
  rw [comp_aeval]
  congr 2
  funext i
  rcases i with j | j
  · simpa [mul_comm] using Complex.re_add_im (z j)
  · apply Complex.ext <;> simp

theorem eval_toConj (p : MvPolynomial (Fin s ⊕ Fin s) ℂ) (z : CSpace s) :
    eval (conjPoint z) (toConj s p) = eval (fun i => (reIm s i z : ℂ)) p := by
  rw [toConj, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  change ((aeval _).comp (aeval _)) p = aeval _ p
  rw [comp_aeval]
  congr 2
  funext i
  rcases i with j | j
  · simp only [Sum.elim_inl, map_mul, map_add, aeval_C, aeval_X, conjPoint_inl, conjPoint_inr,
      reIm_inl, Complex.re_eq_add_conj, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  · simp only [Sum.elim_inr, map_mul, map_sub, aeval_C, aeval_X, conjPoint_inl, conjPoint_inr,
      reIm_inr, Complex.im_eq_sub_conj, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
    linear_combination (-(z j) + conj (z j)) * Complex.I_sq

/-- A polynomial in `z` and `z̄` which vanishes on `ℂˢ` is zero. -/
theorem eq_zero_of_eval_conjPoint {p : MvPolynomial (Fin s ⊕ Fin s) ℂ}
    (h : ∀ z : CSpace s, eval (conjPoint z) p = 0) : p = 0 := by
  rw [← toConj_ofConj p]
  convert map_zero (toConj s)
  refine funext_set (fun _ => range ((↑) : ℝ → ℂ)) (fun _ => infinite_range_of_injective
    Complex.ofReal_injective) fun x hx => ?_
  choose y hy using fun i => hx i (mem_univ i)
  have h2 := h (WithLp.toLp 2 fun j => ⟨y (.inl j), y (.inr j)⟩)
  rw [← eval_ofConj] at h2
  rw [map_zero, ← h2]
  congr 2
  funext i
  rw [← hy]
  rcases i with j | j <;> rfl

theorem isHomogeneous_toConj {p : MvPolynomial (Fin s ⊕ Fin s) ℂ} (hp : p.IsHomogeneous d) :
    (toConj s p).IsHomogeneous d := by
  have h := hp.aeval (n := 1) (Sum.elim (fun j => C (1 / 2) * (X (.inl j) + X (.inr j)))
    fun j => C (-Complex.I / 2) * (X (.inl j) - X (.inr j)) :
      Fin s ⊕ Fin s → MvPolynomial (Fin s ⊕ Fin s) ℂ) fun i => by
    rcases i with j | j
    · exact ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).C_mul _
    · exact ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)).C_mul _
  simpa [toConj] using h

theorem isHomogeneous_ofConj {p : MvPolynomial (Fin s ⊕ Fin s) ℂ} (hp : p.IsHomogeneous d) :
    (ofConj s p).IsHomogeneous d := by
  have h := hp.aeval (n := 1) (Sum.elim (fun j => X (.inl j) + C Complex.I * X (.inr j))
    fun j => X (.inl j) - C Complex.I * X (.inr j) :
      Fin s ⊕ Fin s → MvPolynomial (Fin s ⊕ Fin s) ℂ) fun i => by
    rcases i with j | j
    · exact (isHomogeneous_X _ _).add ((isHomogeneous_X _ _).C_mul _)
    · exact (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)
  simpa [ofConj] using h

/-- A form on `ℂˢ` is a homogeneous polynomial in `z` and `z̄`. -/
theorem exists_complex_polynomial (Q : Form (CSpace s) d) :
    ∃ p : MvPolynomial (Fin s ⊕ Fin s) ℂ, p.IsHomogeneous d ∧
      ∀ z, (Q z : ℂ) = eval (conjPoint z) p := by
  obtain ⟨p, hp, h⟩ := exists_polynomial (reImBasis s) Q
  refine ⟨toConj s (map Complex.ofRealHom p), isHomogeneous_toConj (hp.map _), fun z => ?_⟩
  rw [eval_toConj, h]
  have h1 := eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) (fun i => reIm s i z) p
  rw [eval_map]
  rw [show ((reImBasis s).repr z : Fin s ⊕ Fin s → ℝ) = fun i => reIm s i z from
    funext (reImBasis_repr z)]
  exact h1

/-- The real part of a homogeneous polynomial in `z` and `z̄` is a form on `ℂˢ`. -/
theorem re_eval_conjPoint_mem_formSpace {p : MvPolynomial (Fin s ⊕ Fin s) ℂ}
    (hp : p.IsHomogeneous d) {f : C(CSpace s, ℝ)}
    (hf : ∀ z, f z = (eval (conjPoint z) p).re) : f ∈ formSpace (CSpace s) d := by
  classical
  set q := ofConj s p with hq
  have hqh : q.IsHomogeneous d := isHomogeneous_ofConj hp
  let r : MvPolynomial (Fin s ⊕ Fin s) ℝ := ∑ m ∈ q.support, monomial m (q.coeff m).re
  have hr : r.IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m hm =>
    isHomogeneous_monomial _ (by
      simpa [Finsupp.weight_apply, Finsupp.sum] using! hqh (mem_support_iff.1 hm))
  refine eval_functionals_mem_formSpace (reIm s) hr fun z => ?_
  rw [hf, ← eval_ofConj, eval_eq, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod]
  have : (∏ i ∈ m.support, (reIm s i z : ℂ) ^ m i) =
      ((∏ i ∈ m.support, reIm s i z ^ m i : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_mul_ofReal]

end SymRestr
