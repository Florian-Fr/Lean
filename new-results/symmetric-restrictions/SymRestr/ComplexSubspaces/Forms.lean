module

public import SymRestr.Lib.GenericZeros
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex forms and their restrictions to subspaces

* `SymRestr.CForm n d`: the space of complex forms of degree `d` on `ℂⁿ`, given by their
  coefficients at the monomials `y^ℓ`, `|ℓ| = d`, with the product topology;
* `SymRestr.CForm.equivHomogeneous`: it is the space of homogeneous polynomials of degree `d`;
* `SymRestr.finrank_cform`: its dimension is `C(d + n - 1, n - 1)`;
* `SymRestr.CForm.comp f z`: the form `t ↦ f(∑_j t_j z_j)` in `k` variables, for vectors
  `z₁, …, z_k`, and `SymRestr.CForm.comp_smul`: the effect of `z_j ↦ t_j z_j` on its coefficients;
* `SymRestr.isFormSystem_evalTuple`, `SymRestr.finrank_vanishing_evalTuple`: the space of all tuples
  of forms of given degrees satisfies the hypotheses of `SymRestr/Lib/GenericZeros.lean`.
-/

@[expose] public section

noncomputable section

open Module MvPolynomial

namespace SymRestr

/-- The exponents `ℓ ∈ ℕᵏ` with `|ℓ| = d`. -/
abbrev Exponents (k d : ℕ) : Type :=
  Finset.piAntidiag (Finset.univ : Finset (Fin k)) d

variable {n k p d m : ℕ}

theorem Exponents.sum_eq (ℓ : Exponents k d) : ∑ j, ℓ.1 j = d :=
  (Finset.mem_piAntidiag.1 ℓ.2).1

/-- The exponent `ℓ` as a finitely supported function. -/
def Exponents.toFinsupp (ℓ : Exponents k d) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm ℓ.1

@[simp] theorem Exponents.toFinsupp_apply (ℓ : Exponents k d) (j : Fin k) :
    ℓ.toFinsupp j = ℓ.1 j := rfl

theorem Exponents.degree_toFinsupp (ℓ : Exponents k d) : ℓ.toFinsupp.degree = d := by
  rw [Finsupp.degree_eq_sum]
  exact ℓ.sum_eq

theorem Exponents.toFinsupp_injective :
    Function.Injective (Exponents.toFinsupp : Exponents k d → Fin k →₀ ℕ) := fun _ _ h ↦
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem Exponents.exists_toFinsupp {μ : Fin k →₀ ℕ} (h : μ.degree = d) :
    ∃ ℓ : Exponents k d, ℓ.toFinsupp = μ :=
  ⟨⟨μ, Finset.mem_piAntidiag.2 ⟨by rw [← h, Finsupp.degree_eq_sum], fun _ _ ↦ Finset.mem_univ _⟩⟩,
    Finsupp.ext fun _ ↦ rfl⟩

/-- There are `C(d + k - 1, k - 1)` monomials of degree `d` in `k ≥ 1` variables. -/
theorem card_exponents (hk : 1 ≤ k) :
    Fintype.card (Exponents k d) = (d + k - 1).choose (k - 1) := by
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin k))) d
  rw [Finset.finsuppAntidiag, Finset.card_map, Finset.card_attach, Finset.card_univ,
    Fintype.card_fin] at h
  rw [Fintype.card_coe, h, add_comm d k]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- The space of **complex forms** of degree `d` on `ℂⁿ`, given by the coefficients of the monomials
`y^ℓ`, `|ℓ| = d`. -/
abbrev CForm (n d : ℕ) : Type := Exponents n d → ℂ

theorem finrank_cform (hn : 1 ≤ n) : finrank ℂ (CForm n d) = (d + n - 1).choose (n - 1) := by
  rw [finrank_fintype_fun_eq_card, card_exponents hn]

namespace CForm

/-- The value `∑_ℓ c_ℓ y^ℓ` of a form. -/
def eval (c : CForm n d) (y : Fin n → ℂ) : ℂ := ∑ ℓ, c ℓ * ∏ j, y j ^ ℓ.1 j

/-- The form as a polynomial. -/
def toPoly (c : CForm n d) : MvPolynomial (Fin n) ℂ := ∑ ℓ, monomial ℓ.toFinsupp (c ℓ)

theorem isHomogeneous_toPoly (c : CForm n d) : (toPoly c).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun ℓ _ ↦ isHomogeneous_monomial _ ℓ.degree_toFinsupp

theorem eval_toPoly (c : CForm n d) (y : Fin n → ℂ) :
    MvPolynomial.eval y (toPoly c) = eval c y := by
  simp only [toPoly, eval, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

theorem coeff_toPoly (c : CForm n d) (ℓ : Exponents n d) : (toPoly c).coeff ℓ.toFinsupp = c ℓ := by
  classical
  rw [toPoly, coeff_sum, Finset.sum_eq_single ℓ]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro ℓ' _ h
    rw [coeff_monomial, ite_eq_right (Exponents.toFinsupp_injective.ne h)]
  · simp

/-- The coefficients of a polynomial in degree `d`. -/
def ofPoly (d : ℕ) (P : MvPolynomial (Fin n) ℂ) : CForm n d := fun ℓ ↦ P.coeff ℓ.toFinsupp

theorem ofPoly_toPoly (c : CForm n d) : ofPoly d (toPoly c) = c := funext (coeff_toPoly c)

theorem toPoly_ofPoly {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous d) :
    toPoly (ofPoly d P) = P := by
  ext μ
  by_cases h : μ.degree = d
  · obtain ⟨ℓ, rfl⟩ := Exponents.exists_toFinsupp h
    exact coeff_toPoly _ ℓ
  · rw [hP.coeff_eq_zero h, (isHomogeneous_toPoly _).coeff_eq_zero h]

/-- **Forms are homogeneous polynomials.** -/
def equivHomogeneous (n d : ℕ) : CForm n d ≃ₗ[ℂ] homogeneousSubmodule (Fin n) ℂ d :=
  LinearEquiv.symm
    { toFun := fun P ↦ ofPoly d P.1
      map_add' := fun P Q ↦ funext fun _ ↦ map_add (coeffAddMonoidHom _) P.1 Q.1
      map_smul' := fun _ _ ↦ funext fun _ ↦ coeff_smul _ _ _
      invFun := fun c ↦ ⟨toPoly c, isHomogeneous_toPoly c⟩
      left_inv := fun P ↦ Subtype.ext (toPoly_ofPoly P.2)
      right_inv := ofPoly_toPoly }

theorem eval_equivHomogeneous (c : CForm n d) (y : Fin n → ℂ) :
    MvPolynomial.eval y (equivHomogeneous n d c).1 = eval c y := eval_toPoly c y

theorem eval_ofPoly {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous d) (y : Fin n → ℂ) :
    eval (ofPoly d P) y = MvPolynomial.eval y P := by rw [← eval_toPoly, toPoly_ofPoly hP]

theorem eval_injective : Function.Injective (eval : CForm n d → _) := fun c c' h ↦ by
  rw [← ofPoly_toPoly c, ← ofPoly_toPoly c']
  congr 1
  exact MvPolynomial.funext fun y ↦ by rw [eval_toPoly, eval_toPoly, h]

/-- The evaluation as a linear map. -/
def evalₗ (n d : ℕ) : CForm n d →ₗ[ℂ] (Fin n → ℂ) → ℂ where
  toFun := eval
  map_add' c c' := funext fun y ↦ by simp [eval, add_mul, Finset.sum_add_distrib]
  map_smul' a c := funext fun y ↦ by simp [eval, Finset.mul_sum, mul_assoc]

@[simp] theorem evalₗ_apply (c : CForm n d) (y : Fin n → ℂ) : evalₗ n d c y = eval c y := rfl

theorem contDiff_eval (c : CForm n d) {r : WithTop ℕ∞} : ContDiff ℂ r (eval c) := by
  unfold eval
  fun_prop

/-- The form `t ↦ f(∑_j t_j z_j)` in `k` variables. -/
def comp (c : CForm n d) (z : Fin k → Fin n → ℂ) : CForm k d :=
  ofPoly d (aeval (fun i ↦ ∑ j, C (z j i) * X j) (toPoly c))

theorem eval_comp (c : CForm n d) (z : Fin k → Fin n → ℂ) (t : Fin k → ℂ) :
    eval (comp c z) t = eval c (∑ j, t j • z j) := by
  rw [comp, eval_ofPoly, ← eval_toPoly]
  · have h : (MvPolynomial.eval t).comp
        (aeval fun i ↦ ∑ j, C (z j i) * X j : MvPolynomial (Fin n) ℂ →ₐ[ℂ] _).toRingHom =
        MvPolynomial.eval (∑ j, t j • z j) := by
      refine MvPolynomial.ringHom_ext (fun a ↦ by simp) fun i ↦ ?_
      simp [Finset.sum_apply, mul_comm]
    exact RingHom.congr_fun h _
  · have h := (isHomogeneous_toPoly c).aeval
      (fun i ↦ ∑ j, C (z j i) * X j : _ → MvPolynomial (Fin k) ℂ) (n := 1)
      fun i ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _
    rwa [one_mul] at h

theorem comp_comp (c : CForm n d) (z : Fin k → Fin n → ℂ) (w : Fin p → Fin k → ℂ) :
    comp (comp c z) w = comp c fun i ↦ ∑ j, w i j • z j := by
  refine eval_injective (funext fun t ↦ ?_)
  rw [eval_comp, eval_comp, eval_comp]
  congr 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, Finset.sum_smul,
    mul_smul]
  exact Finset.sum_comm

theorem comp_single (c : CForm n d) : (comp c fun i ↦ Pi.single i 1) = c := by
  refine eval_injective (funext fun t ↦ ?_)
  rw [eval_comp]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- The substitution `f ↦ f(∑_j t_j z_j)` as a linear map. -/
def compₗ (z : Fin k → Fin n → ℂ) : CForm n d →ₗ[ℂ] CForm k d where
  toFun c := comp c z
  map_add' c c' := eval_injective (funext fun t ↦ by
    rw [eval_comp, ← evalₗ_apply, map_add, ← evalₗ_apply, map_add]
    simp [eval_comp])
  map_smul' a c := eval_injective (funext fun t ↦ by
    rw [eval_comp, ← evalₗ_apply, map_smul, ← evalₗ_apply, map_smul]
    simp [eval_comp])

/-- **Weights.** The substitution `z_j ↦ t_j z_j` multiplies the coefficient at `ℓ` by `t^ℓ`. -/
theorem comp_smul (c : CForm n d) (t : Fin k → ℂ) (z : Fin k → Fin n → ℂ) (ℓ : Exponents k d) :
    comp c (fun j ↦ t j • z j) ℓ = (∏ j, t j ^ ℓ.1 j) * comp c z ℓ := by
  have h : comp c (fun j ↦ t j • z j) = fun ℓ ↦ (∏ j, t j ^ ℓ.1 j) * comp c z ℓ := by
    refine eval_injective (funext fun s ↦ ?_)
    have h1 : eval (fun ℓ ↦ (∏ j, t j ^ ℓ.1 j) * comp c z ℓ) s =
        eval (comp c z) fun j ↦ s j * t j := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [mul_pow, Finset.prod_mul_distrib]
      ring
    rw [h1, eval_comp, eval_comp]
    simp only [smul_smul]
  exact congrFun h ℓ

/-- A map into a space of forms is `C^r` if its values at all points are. -/
theorem contDiff_of_eval {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {r : WithTop ℕ∞}
    {Φ : Z → CForm n d} (hΦ : ∀ y, ContDiff ℂ r fun x ↦ eval (Φ x) y) : ContDiff ℂ r Φ := by
  obtain ⟨s, L, hL⟩ := exists_finset_leftInverse (ev := evalₗ n d) eval_injective
  have h1 : Φ = fun x ↦ L.toContinuousLinearMap fun y : s ↦ eval (Φ x) y :=
    funext fun x ↦ (hL (Φ x)).symm
  rw [h1]
  exact L.toContinuousLinearMap.contDiff.comp (contDiff_pi.2 fun y ↦ hΦ y)

end CForm

/-! ### Tuples of forms -/

/-- The values `(f₁(y), …, f_m(y))` of a tuple of forms of degrees `d₁, …, d_m` on `ℂⁿ`. -/
def evalTuple (n : ℕ) (d : Fin m → ℕ) :
    (∀ i, CForm n (d i)) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) → Fin m → ℂ where
  toFun f y i := (f i).eval y
  map_add' _ _ := funext fun y ↦ funext fun i ↦ congrFun ((CForm.evalₗ n (d i)).map_add _ _) y
  map_smul' _ _ := funext fun y ↦ funext fun i ↦ congrFun ((CForm.evalₗ n (d i)).map_smul _ _) y

@[simp] theorem evalTuple_apply {d : Fin m → ℕ} (f : ∀ i, CForm n (d i))
    (y : EuclideanSpace ℂ (Fin n)) (i : Fin m) : evalTuple n d f y i = (f i).eval y := rfl

/-- A linear map on `ℂⁿ` in coordinates. -/
theorem sum_smul_apply_single {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] W) (y : EuclideanSpace ℂ (Fin n)) :
    ∑ j, y j • A (EuclideanSpace.single j 1) = A y := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr y, map_sum]
  simp

theorem isFormSystem_evalTuple (n : ℕ) (d : Fin m → ℕ) : IsFormSystem (evalTuple n d) where
  injective f g h := funext fun i ↦ CForm.eval_injective (funext fun y ↦
    congrFun (congrFun h (WithLp.toLp 2 y)) i)
  contDiff f := contDiff_pi.2 fun i ↦ ((f i).contDiff_eval).comp
    (EuclideanSpace.equiv (Fin n) ℂ).contDiff
  exists_comp f A := by
    refine ⟨fun i ↦ (f i).comp fun j ↦ A (EuclideanSpace.single j 1), fun y ↦ funext fun i ↦ ?_⟩
    simp only [evalTuple_apply, CForm.eval_comp]
    congr 1
    exact sum_smul_apply_single ((EuclideanSpace.equiv (Fin n) ℂ).toLinearMap ∘ₗ A.toLinearMap) y

/-- Let `V ⊆ ℂⁿ` have the dimension `k`. The tuples of forms which vanish on `V` have the
codimension `∑_i C(d_i + k - 1, k - 1)`. -/
theorem finrank_vanishing_evalTuple (d : Fin m → ℕ) (hk : 1 ≤ k)
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hV : finrank ℂ V = k) :
    finrank ℂ (vanishing (evalTuple n d) V) + ∑ i, (d i + k - 1).choose (k - 1) =
      finrank ℂ (∀ i, CForm n (d i)) := by
  let b := finBasisOfFinrankEq ℂ V hV
  let z (j : Fin k) : Fin n → ℂ := (b j : EuclideanSpace ℂ (Fin n))
  have hz (t : Fin k → ℂ) : (b.equivFun.symm t : EuclideanSpace ℂ (Fin n)).ofLp =
      ∑ j, t j • z j := by
    rw [b.equivFun_symm_apply, Submodule.coe_sum, WithLp.ofLp_sum]
    rfl
  let R : (∀ i, CForm n (d i)) →ₗ[ℂ] ∀ i, CForm k (d i) :=
    LinearMap.pi fun i ↦ CForm.compₗ z ∘ₗ LinearMap.proj i
  have hR (f i) : R f i = (f i).comp z := rfl
  have hker : LinearMap.ker R = vanishing (evalTuple n d) V := by
    ext f
    rw [LinearMap.mem_ker, mem_vanishing]
    constructor
    · intro h y hy
      funext i
      obtain ⟨t, ht⟩ := b.equivFun.symm.surjective ⟨y, hy⟩
      have h1 := hz t
      rw [ht] at h1
      change (f i).eval y.ofLp = 0
      rw [h1, ← CForm.eval_comp, ← hR, h]
      exact congrFun (map_zero (CForm.evalₗ k (d i))) _
    · intro h
      funext i
      refine CForm.eval_injective (funext fun t ↦ ?_)
      rw [hR, CForm.eval_comp, ← hz]
      exact (congrFun (h _ (Subtype.prop _)) i).trans
        (congrFun (map_zero (CForm.evalₗ k (d i))) t).symm
  have hsurj : LinearMap.range R = ⊤ := by
    obtain ⟨A, hA⟩ := LinearMap.exists_leftInverse_of_injective
      (V.subtype ∘ₗ (b.equivFun.symm : (Fin k → ℂ) →ₗ[ℂ] V)) (LinearMap.ker_eq_bot.2
        (V.injective_subtype.comp b.equivFun.symm.injective))
    refine LinearMap.range_eq_top.2 fun g ↦ ⟨fun i ↦
      (g i).comp fun j ↦ A (EuclideanSpace.single j 1), funext fun i ↦ ?_⟩
    rw [hR, CForm.comp_comp]
    conv_rhs => rw [← (g i).comp_single]
    congr 1
    funext j
    refine (sum_smul_apply_single A (b j : EuclideanSpace ℂ (Fin n))).trans ?_
    simpa using LinearMap.congr_fun hA (Pi.single j 1)
  have h := LinearMap.finrank_range_add_finrank_ker R
  rw [hker, hsurj, finrank_top, finrank_pi_fintype] at h
  simp only [finrank_cform hk] at h
  rw [← h, add_comm]

end SymRestr
