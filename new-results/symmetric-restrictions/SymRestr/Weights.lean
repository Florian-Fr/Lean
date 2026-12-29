module

public import SymRestr.Polynomials
public import SymRestr.Lib.Torus.Isometries

/-!
# The torus weights on forms

A form `Q` of degree `d` on `ℂˢ` is a polynomial `∑ c_{αβ} z^α z̄^β` with `|α| + |β| = d` and
`c_{βα} = conj c_{αβ}`. The coefficient `c_{αβ}` of `Q ∘ t`, for `t` in the torus `Tˢ`, is
`t^{α-β} c_{αβ}`. So the forms orthogonal to the `Tˢ`-invariant ones are described by the
coefficients `c_{αβ}` for which `α - β` is positive, that is, its first nonzero entry is positive.

* `SymRestr.coeffForm m Q`: the coefficient of `Q` at the pair of exponents `m = (α, β)`;
* `SymRestr.isInvariant_torus_iff`: `Q` is `Tˢ`-invariant if and only if `c_{αβ} = 0` for `α ≠ β`;
* `SymRestr.weightMap`: the coefficients at the pairs with positive weight; it is onto
  (`SymRestr.weightMap_surjective`), its kernel is the space of the invariant forms
  (`SymRestr.weightMap_eq_zero_iff`), and it is equivariant (`SymRestr.weightMap_comp_rotation`).
-/

@[expose] public section

noncomputable section

open Set Module MvPolynomial ComplexConjugate

namespace SymRestr

variable {s d : ℕ}

/-- Pairs `(α, β)` of exponents, for the monomials `z^α z̄^β`. -/
abbrev ExpPair (s : ℕ) : Type := Fin s ⊕ Fin s →₀ ℕ

/-! ### The coefficients of a form -/

/-- The polynomial in `z` and `z̄` of a form on `ℂˢ`. -/
def poly (Q : Form (CSpace s) d) : MvPolynomial (Fin s ⊕ Fin s) ℂ :=
  (exists_complex_polynomial Q).choose

theorem isHomogeneous_poly (Q : Form (CSpace s) d) : (poly Q).IsHomogeneous d :=
  (exists_complex_polynomial Q).choose_spec.1

theorem eval_poly (Q : Form (CSpace s) d) (z : CSpace s) :
    eval (conjPoint z) (poly Q) = (Q z : ℂ) :=
  ((exists_complex_polynomial Q).choose_spec.2 z).symm

theorem eq_poly {Q : Form (CSpace s) d} {p : MvPolynomial (Fin s ⊕ Fin s) ℂ}
    (h : ∀ z, eval (conjPoint z) p = (Q z : ℂ)) : p = poly Q :=
  sub_eq_zero.1 (eq_zero_of_eval_conjPoint fun z => by rw [map_sub, h, eval_poly, sub_self])

/-- The coefficient of the form `Q` at the monomial `z^α z̄^β`. -/
def coeffForm (m : ExpPair s) : Form (CSpace s) d →ₗ[ℝ] ℂ where
  toFun Q := (poly Q).coeff m
  map_add' Q R := by
    refine Eq.trans ?_ (map_add (coeffAddMonoidHom m) _ _)
    refine congrArg (coeffAddMonoidHom m) ?_
    exact (eq_poly fun z => by
      rw [map_add, eval_poly, eval_poly, Form.add_apply, Complex.ofReal_add]).symm
  map_smul' c Q := by
    have h : C (c : ℂ) * poly Q = poly (c • Q) := eq_poly fun z => by
      rw [map_mul, eval_C, eval_poly, Form.smul_apply, Complex.ofReal_mul]
    rw [RingHom.id_apply, Complex.real_smul, ← h, coeff_C_mul]

theorem coeffForm_apply (m : ExpPair s) (Q : Form (CSpace s) d) :
    coeffForm m Q = (poly Q).coeff m := rfl

theorem ext_coeffForm {Q R : Form (CSpace s) d} (h : ∀ m, coeffForm m Q = coeffForm m R) :
    Q = R := by
  have h1 : poly Q = poly R := MvPolynomial.ext _ _ h
  exact Form.ext fun z => by
    have := eval_poly Q z
    rw [h1, eval_poly] at this
    exact_mod_cast this.symm

theorem coeffForm_eq_zero {m : ExpPair s} (hm : m.degree ≠ d) (Q : Form (CSpace s) d) :
    coeffForm m Q = 0 :=
  (isHomogeneous_poly Q).coeff_eq_zero hm

/-- The weight `α - β` of the pair `(α, β)`. -/
def weight (m : ExpPair s) (j : Fin s) : ℤ := m (.inl j) - m (.inr j)

/-- The coefficients of `Q ∘ t` for `t` in the torus. -/
theorem coeffForm_comp_rotation (t : Fin s → Circle) (m : ExpPair s) (Q : Form (CSpace s) d) :
    coeffForm m (Q.comp (torusRotation s t).toLinearIsometry.toContinuousLinearMap) =
      (∏ j, (t j : ℂ) ^ weight m j) * coeffForm m Q := by
  have h : aeval (fun i => C (Sum.elim (fun j => (t j : ℂ)) (fun j => conj (t j : ℂ)) i) * X i)
      (poly Q) = poly (Q.comp (torusRotation s t).toLinearIsometry.toContinuousLinearMap) := by
    refine eq_poly fun z => ?_
    refine Eq.trans ?_ (eval_poly Q (torusRotation s t z))
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    change ((aeval _).comp (aeval _)) _ = aeval _ _
    rw [comp_aeval]
    congr 2
    funext i
    rcases i with j | j <;> simp
  rw [coeffForm_apply, ← h, coeff_aeval_C_mul_X, coeffForm_apply, Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have ht : (t j : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [Sum.elim_inl, Sum.elim_inr, ← Circle.coe_inv_eq_conj, Circle.coe_inv, weight,
    zpow_sub₀ ht, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- The pair `(β, α)`. -/
def swapPair (m : ExpPair s) : ExpPair s := m.mapDomain Sum.swap

@[simp] theorem swapPair_inl (m : ExpPair s) (j : Fin s) : swapPair m (.inl j) = m (.inr j) :=
  Finsupp.mapDomain_apply_of_injective Sum.swap_leftInverse.injective m (Sum.inr j)

@[simp] theorem swapPair_inr (m : ExpPair s) (j : Fin s) : swapPair m (.inr j) = m (.inl j) :=
  Finsupp.mapDomain_apply_of_injective Sum.swap_leftInverse.injective m (Sum.inl j)

@[simp] theorem swapPair_swapPair (m : ExpPair s) : swapPair (swapPair m) = m := by
  ext i
  rcases i with j | j <;> simp

theorem swapPair_injective : Function.Injective (swapPair (s := s)) :=
  Function.LeftInverse.injective swapPair_swapPair

theorem weight_swapPair (m : ExpPair s) : weight (swapPair m) = -weight m := by
  funext j
  simp [weight]

theorem degree_eq_sum (m : ExpPair s) : m.degree = ∑ j, m (.inl j) + ∑ j, m (.inr j) := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]

theorem degree_swapPair (m : ExpPair s) : (swapPair m).degree = m.degree := by
  rw [degree_eq_sum, degree_eq_sum, add_comm]
  simp

/-- The polynomial with the conjugate coefficients, with `z` and `z̄` exchanged. -/
def conjPoly (p : MvPolynomial (Fin s ⊕ Fin s) ℂ) : MvPolynomial (Fin s ⊕ Fin s) ℂ :=
  rename Sum.swap (map (starRingEnd ℂ) p)

theorem coeff_conjPoly (p : MvPolynomial (Fin s ⊕ Fin s) ℂ) (m : ExpPair s) :
    (conjPoly p).coeff (swapPair m) = conj (p.coeff m) := by
  rw [conjPoly, swapPair, coeff_rename_mapDomain _ Sum.swap_leftInverse.injective, coeff_map]

theorem eval_conjPoly (p : MvPolynomial (Fin s ⊕ Fin s) ℂ) (z : CSpace s) :
    eval (conjPoint z) (conjPoly p) = conj (eval (conjPoint z) p) := by
  rw [conjPoly, eval_rename, eval_map]
  refine Eq.trans ?_ (eval₂_comp_left (starRingEnd ℂ) (RingHom.id ℂ) (conjPoint z) p).symm
  congr 1
  funext i
  rcases i with j | j <;> simp

/-- The coefficients at `(α, β)` and `(β, α)` are conjugate. -/
theorem coeffForm_swapPair (m : ExpPair s) (Q : Form (CSpace s) d) :
    coeffForm (swapPair m) Q = conj (coeffForm m Q) := by
  have h : conjPoly (poly Q) = poly Q := eq_poly fun z => by
    rw [eval_conjPoly, eval_poly, Complex.conj_ofReal]
  rw [coeffForm_apply, ← h, coeff_conjPoly, coeffForm_apply]

/-! ### Invariant forms -/

/-- The torus `Tˢ` of the rotations in the coordinate planes, as a group of isometries of `ℂˢ`. -/
def torusGroup (s : ℕ) : Subgroup (CSpace s ≃ₗᵢ[ℝ] CSpace s) := (torusRotation s).range

/-- A vector of integers is positive if its first nonzero entry is positive. -/
def IsPos (w : Fin s → ℤ) : Prop := ∃ j, 0 < w j ∧ ∀ i < j, w i = 0

theorem isPos_or_neg {w : Fin s → ℤ} (hw : w ≠ 0) : IsPos w ∨ IsPos (-w) := by
  have h : ∃ j, w j ≠ 0 := Function.ne_iff.1 hw
  obtain ⟨j, hj, hmin⟩ := (Set.toFinite {j | w j ≠ 0}).exists_minimal h
  have h0 (i : Fin s) (hi : i < j) : w i = 0 := by
    by_contra h
    exact absurd (hmin h hi.le) (not_le.2 hi)
  rcases lt_or_gt_of_ne (show w j ≠ 0 from hj) with h | h
  · exact .inr ⟨j, by simpa using h, fun i hi => by simp [h0 i hi]⟩
  · exact .inl ⟨j, h, h0⟩

theorem IsPos.not_neg {w : Fin s → ℤ} (hw : IsPos w) : ¬IsPos (-w) := by
  rintro ⟨i, hi, hi0⟩
  obtain ⟨j, hj, hj0⟩ := hw
  rcases lt_trichotomy i j with h | h | h
  · simp [hj0 i h] at hi
  · subst h
    simp at hi
    omega
  · have := hi0 j h
    simp at this
    omega

theorem IsPos.ne_zero {w : Fin s → ℤ} (hw : IsPos w) : w ≠ 0 := by
  rintro rfl
  obtain ⟨j, hj, _⟩ := hw
  simp at hj

/-- For `w ≠ 0` the character `t ↦ t^w` of the torus is not trivial. -/
theorem exists_character_ne_one {w : Fin s → ℤ} (hw : w ≠ 0) :
    ∃ t : Fin s → Circle, ∏ j, (t j : ℂ) ^ w j ≠ 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  refine ⟨Pi.mulSingle j (Circle.exp (Real.pi / w j)), ?_⟩
  rw [Finset.prod_eq_single j]
  · rw [Pi.mulSingle_eq_same, ← Circle.coe_zpow, ← Circle.exp_zsmul, zsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hj), Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num
  · intro i _ hi
    rw [Pi.mulSingle_eq_of_ne hi]
    simp
  · simp

theorem isInvariant_torus_iff {Q : Form (CSpace s) d} :
    IsInvariant (torusGroup s) Q ↔ ∀ m, weight m ≠ 0 → coeffForm m Q = 0 := by
  have key (t : Fin s → Circle) : (∀ z, Q (torusRotation s t z) = Q z) ↔
      Q.comp (torusRotation s t).toLinearIsometry.toContinuousLinearMap = Q :=
    ⟨fun h => Form.ext h, fun h z => congrArg (fun R : Form (CSpace s) d => R z) h⟩
  constructor
  · intro h m hm
    obtain ⟨t, ht⟩ := exists_character_ne_one hm
    have h1 := coeffForm_comp_rotation t m Q
    rw [(key t).1 (h _ ⟨t, rfl⟩)] at h1
    by_contra h0
    exact ht (mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm))
  · rintro h _ ⟨t, rfl⟩
    refine (key t).2 (ext_coeffForm fun m => ?_)
    rw [coeffForm_comp_rotation]
    by_cases hm : weight m = 0
    · simp [hm]
    · rw [h m hm, mul_zero]

/-- The pairs `(α, β)` with `|α| + |β| = d` for which `α - β` is positive. -/
abbrev WeightIndex (s d : ℕ) : Type := {m : ExpPair s // m.degree = d ∧ IsPos (weight m)}

theorem finite_degree_eq (s d : ℕ) : {m : ExpPair s | m.degree = d}.Finite :=
  Finsupp.finite_of_degree_eq (σ := Fin s ⊕ Fin s) d

instance : Finite (WeightIndex s d) :=
  have h : {m : ExpPair s | m.degree = d ∧ IsPos (weight m)}.Finite :=
    (finite_degree_eq s d).subset fun _ h => h.1
  h.to_subtype

instance : Fintype (WeightIndex s d) := .ofFinite _

/-- The coefficients of a form at the pairs with positive weight. -/
def weightMap (s d : ℕ) : Form (CSpace s) d →ₗ[ℝ] (WeightIndex s d → ℂ) :=
  LinearMap.pi fun l => coeffForm l.1

theorem weightMap_apply (Q : Form (CSpace s) d) (l : WeightIndex s d) :
    weightMap s d Q l = coeffForm l.1 Q := rfl

/-- The map `weightMap` is equivariant. -/
theorem weightMap_comp_rotation (t : Fin s → Circle) (Q : Form (CSpace s) d)
    (l : WeightIndex s d) :
    weightMap s d (Q.comp (torusRotation s t).toLinearIsometry.toContinuousLinearMap) l =
      (∏ j, (t j : ℂ) ^ weight l.1 j) * weightMap s d Q l :=
  coeffForm_comp_rotation t l.1 Q

/-- The kernel of `weightMap` consists of the `Tˢ`-invariant forms. -/
theorem weightMap_eq_zero_iff {Q : Form (CSpace s) d} :
    weightMap s d Q = 0 ↔ IsInvariant (torusGroup s) Q := by
  rw [isInvariant_torus_iff]
  refine ⟨fun h m hm => ?_, fun h => funext fun l => h _ l.2.2.ne_zero⟩
  by_cases hd : m.degree = d
  · rcases isPos_or_neg hm with hp | hp
    · exact congrFun h ⟨m, hd, hp⟩
    · have h1 := congrFun h ⟨swapPair m, by rwa [degree_swapPair], by rwa [weight_swapPair]⟩
      rw [weightMap_apply, coeffForm_swapPair] at h1
      exact (map_eq_zero (starRingEnd ℂ)).1 h1
  · exact coeffForm_eq_zero hd Q

/-- The map `weightMap` is onto. -/
theorem weightMap_surjective : Function.Surjective (weightMap s d) := by
  classical
  intro c
  let p : MvPolynomial (Fin s ⊕ Fin s) ℂ := ∑ l : WeightIndex s d, monomial l.1 (c l)
  have hp : p.IsHomogeneous d := IsHomogeneous.sum _ _ _ fun l _ => isHomogeneous_monomial _ l.2.1
  have hcoeff (l : WeightIndex s d) : p.coeff l.1 = c l := by
    simp only [p, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single l (fun l' _ h => ite_eq_right fun h' => h (Subtype.ext h')) (by simp)]
    simp
  have hcoeff' (l : WeightIndex s d) : p.coeff (swapPair l.1) = 0 := by
    simp only [p, coeff_sum, coeff_monomial]
    refine Finset.sum_eq_zero fun l' _ => ite_eq_right fun h => ?_
    have := l'.2.2
    rw [h, weight_swapPair] at this
    exact l.2.2.not_neg this
  have hcont : Continuous fun z : CSpace s => (eval (conjPoint z) p).re := by
    refine Complex.continuous_re.comp ((MvPolynomial.continuous_eval p).comp ?_)
    refine continuous_pi fun i => ?_
    rcases i with j | j
    · exact PiLp.continuous_apply 2 _ j
    · exact Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ j)
  let Q : Form (CSpace s) d :=
    ⟨⟨_, hcont⟩, re_eval_conjPoint_mem_formSpace hp fun _ => rfl⟩
  have hQ : p + conjPoly p = poly ((2 : ℝ) • Q) := eq_poly fun z => by
    rw [map_add, eval_conjPoly, Complex.add_conj]
    rfl
  refine ⟨(2 : ℝ) • Q, funext fun l => ?_⟩
  rw [weightMap_apply, coeffForm_apply, ← hQ]
  refine (map_add (coeffAddMonoidHom l.1) _ _).trans ?_
  change p.coeff l.1 + (conjPoly p).coeff l.1 = c l
  rw [hcoeff, ← swapPair_swapPair l.1,
    coeff_conjPoly, hcoeff', map_zero, add_zero]

end SymRestr
