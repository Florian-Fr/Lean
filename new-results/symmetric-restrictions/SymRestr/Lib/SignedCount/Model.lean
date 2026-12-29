module

public import SymRestr.Lib.SignedCount.Degree
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# A model with a known signed number of zeros

For weights `w_l ∈ ℤᴶ` let `G_l (z) = ∏_j ∏_{i = 1}^{|w_{l j}|} e_{l, i} (z_j)`, with the
conjugate factors if `w_{l j} < 0`, where the linear functionals `e_{l, i}(x) = ∑_k x_k τ^k` belong
to pairwise different numbers `τ = τ_{l, i}`. A vector of `ℂⁿ` on which `n` of these functionals
vanish is zero. If there are `|J| (n - 1)` components, then at every zero of `G` in the product of
the unit spheres exactly one factor of every `G_l` vanishes, and for every `j` exactly `n - 1` of
these factors belong to `z_j`. These data determine the orbit of the zero, and its sign is the
product of the signs of the corresponding `w_{l j}`.

* `SymRestr.modelMap w`: the map `G`;
* `SymRestr.exists_model_transversal`: all zeros of `G` are nondegenerate, and the sum of their
  signs over the orbits is the coefficient of `∏_j x_j^{n-1}` in `∏_l ∑_j w_{l j} x_j`.
-/

@[expose] public section

noncomputable section

open Module Topology Filter Set
open scoped InnerProductSpace ComplexConjugate

namespace SymRestr

variable {J ι : Type*} {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-! ### Linear functionals in general position -/

/-- The linear functional `x ↦ ∑_k x_k τ^k` on `ℂⁿ`. -/
def momentForm (n : ℕ) (τ : ℂ) : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
  ∑ k : Fin n, τ ^ (k : ℕ) • EuclideanSpace.proj k

theorem momentForm_apply (τ : ℂ) (x : 𝔼 n) : momentForm n τ x = ∑ k : Fin n, τ ^ (k : ℕ) * x k := by
  simp [momentForm]

/-- A vector on which `n` of the functionals vanish is zero. -/
theorem eq_zero_of_momentForm {T : Finset ℂ} (hT : n ≤ T.card) {x : 𝔼 n}
    (h : ∀ τ ∈ T, momentForm n τ x = 0) : x = 0 := by
  let P : Polynomial ℂ := ∑ k : Fin n, Polynomial.C (x k) * Polynomial.X ^ (k : ℕ)
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero T
      ((Polynomial.degree_sum_fin_lt _).trans_le (by exact_mod_cast hT)) fun τ hτ ↦ ?_
    rw [← h τ hτ, momentForm_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  refine PiLp.ext fun k ↦ ?_
  have h1 := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff (k : ℕ)) hP
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj] using h1

/-- Fewer than `n` of the functionals have a common zero of norm `1`. -/
theorem exists_momentForm_eq_zero {T : Finset ℂ} (hT : T.card < n) :
    ∃ x : 𝔼 n, ‖x‖ = 1 ∧ ∀ τ ∈ T, momentForm n τ x = 0 := by
  let f : (𝔼 n) →ₗ[ℂ] (T → ℂ) := LinearMap.pi fun τ ↦ (momentForm n τ.1).toLinearMap
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simpa using hT))
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, fun τ hτ ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  · rw [map_smul, show momentForm n τ x = 0 from congrFun hx ⟨τ, hτ⟩, smul_zero]

/-- The common zeros of `n - 1` functionals form a line. -/
theorem exists_smul_eq_of_momentForm {T : Finset ℂ} (hT : n ≤ T.card + 1) {x y : 𝔼 n} (hx : x ≠ 0)
    (h : ∀ τ ∈ T, momentForm n τ x = 0) (h' : ∀ τ ∈ T, momentForm n τ y = 0) :
    ∃ c : ℂ, y = c • x := by
  classical
  obtain ⟨σ, hσ⟩ := Infinite.exists_notMem_finset T
  have hcard : n ≤ (insert σ T).card := by rwa [Finset.card_insert_of_notMem hσ]
  have h0 : momentForm n σ x ≠ 0 := fun h0 ↦ hx <| eq_zero_of_momentForm hcard fun τ hτ ↦ by
    rcases Finset.mem_insert.1 hτ with rfl | hτ
    exacts [h0, h τ hτ]
  refine ⟨momentForm n σ y / momentForm n σ x, sub_eq_zero.1 <|
    eq_zero_of_momentForm hcard fun τ hτ ↦ ?_⟩
  rw [map_sub, map_smul, smul_eq_mul]
  rcases Finset.mem_insert.1 hτ with rfl | hτ
  · rw [div_mul_cancel₀ _ h0, sub_self]
  · rw [h τ hτ, h' τ hτ, mul_zero, sub_zero]

/-! ### The model map -/

/-- The identity of `ℂ` if `k ≥ 0`, and the complex conjugation if `k < 0`. -/
def signConj (k : ℤ) : ℂ →L[ℝ] ℂ := if k < 0 then Complex.conjCLE else .id ℝ ℂ

theorem signConj_mul (k : ℤ) (x y : ℂ) : signConj k (x * y) = signConj k x * signConj k y := by
  unfold signConj
  split_ifs <;> simp

theorem signConj_eq_zero {k : ℤ} {x : ℂ} : signConj k x = 0 ↔ x = 0 := by
  unfold signConj
  split_ifs <;> simp

theorem signConj_circle_pow (k : ℤ) (t : Circle) : signConj k t ^ k.natAbs = (t : ℂ) ^ k := by
  unfold signConj
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -m := ⟨k.natAbs, by omega⟩
    simp [← Circle.coe_inv_eq_conj]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.natAbs, by omega⟩
    simp

theorem orientSign_signConj {k : ℤ} (hk : k ≠ 0) :
    orientSign (signConj k).toLinearMap = k.sign := by
  unfold signConj
  split_ifs with h
  · rw [Int.sign_eq_neg_one_of_neg h]
    exact orientSign_conj
  · rw [Int.sign_eq_one_of_pos (by omega)]
    exact orientSign_id

/-- The factors of the component `G_l`: the pairs `(j, i)` with `1 ≤ i ≤ |w_{l j}|`. -/
abbrev Factor (w : ι → J → ℤ) (l : ι) : Type _ := Σ j : J, Fin (w l j).natAbs

variable (w : ι → J → ℤ) (τ : ι × ℕ → ℂ)

/-- The linear functional of a factor, before conjugation. -/
def factorForm (l : ι) (p : Factor w l) : (J → EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] ℂ :=
  (momentForm n (τ (l, p.2))).toLinearMap ∘ₗ LinearMap.proj p.1

/-- The real linear functional of a factor. -/
def factorMap (l : ι) (p : Factor w l) : (J → EuclideanSpace ℂ (Fin n)) →L[ℝ] ℂ :=
  signConj (w l p.1) ∘L ((momentForm n (τ (l, p.2))).restrictScalars ℝ) ∘L
    ContinuousLinearMap.proj p.1

variable {w τ}

theorem factorMap_apply (l : ι) (p : Factor w l) (z : J → 𝔼 n) :
    factorMap w τ l p z = signConj (w l p.1) (momentForm n (τ (l, p.2)) (z p.1)) := rfl

theorem factorMap_eq_zero {l : ι} {p : Factor w l} {z : J → 𝔼 n} :
    factorMap w τ l p z = 0 ↔ momentForm n (τ (l, p.2)) (z p.1) = 0 := signConj_eq_zero

theorem factorMap_smul (l : ι) (p : Factor w l) (t : J → Circle) (z : J → 𝔼 n) :
    factorMap w τ l p (t • z) = signConj (w l p.1) (t p.1) * factorMap w τ l p z := by
  rw [factorMap_apply, factorMap_apply, ← signConj_mul, Pi.smul_apply', Circle.smul_def, map_smul,
    smul_eq_mul]

variable [Fintype J]

variable (w τ) in
/-- The model map `G_l (z) = ∏_j ∏_i e_{l, i} (z_j)`, with conjugate factors for `w_{l j} < 0`. -/
def modelMap (z : J → EuclideanSpace ℂ (Fin n)) (l : ι) : ℂ :=
  ∏ p : Factor w l, factorMap w τ l p z

theorem isTorusEquivariant_modelMap :
    IsTorusEquivariant w (modelMap w τ : (J → 𝔼 n) → ι → ℂ) := fun t z _ l ↦ by
  simp only [modelMap, factorMap_smul, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [signConj_circle_pow]

theorem modelMap_eq_zero {z : J → 𝔼 n} {l : ι} :
    modelMap w τ z l = 0 ↔ ∃ p, factorMap w τ l p z = 0 := by
  simp [modelMap, Finset.prod_eq_zero_iff]

/-- The derivative of the model map where exactly one factor of every component vanishes. -/
theorem hasFDerivAt_modelMap [Fintype ι] [DecidableEq J] {z : J → 𝔼 n} {κ : ∀ l, Factor w l}
    (h : ∀ l, factorMap w τ l (κ l) z = 0) :
    ∃ A : (J → 𝔼 n) →L[ℝ] (ι → ℂ), HasFDerivAt (modelMap w τ) A z ∧
      ∀ v l, A v l = (∏ p ∈ Finset.univ.erase (κ l), factorMap w τ l p z) *
        factorMap w τ l (κ l) v := by
  refine ⟨ContinuousLinearMap.pi fun l ↦ (∏ p ∈ Finset.univ.erase (κ l), factorMap w τ l p z) •
    factorMap w τ l (κ l), hasFDerivAt_pi.2 fun l ↦ ?_, fun v l ↦ rfl⟩
  refine (HasFDerivAt.finsetProd fun p _ ↦ (factorMap w τ l p).hasFDerivAt).congr_fderiv ?_
  refine Finset.sum_eq_single (κ l) (fun p _ hp ↦ ?_) (by simp)
  rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hp.symm, Finset.mem_univ _⟩) (h l)]
  exact ContinuousLinearMap.ext fun v ↦ zero_mul (factorMap w τ l p v)

theorem differentiable_modelMap [Fintype ι] :
    Differentiable ℝ (modelMap w τ : (J → 𝔼 n) → ι → ℂ) := by
  classical
  refine differentiable_pi.2 fun l z ↦ ?_
  exact (HasFDerivAt.finsetProd fun p _ ↦ (factorMap w τ l p).hasFDerivAt).differentiableAt

/-! ### The zeros of the model -/

variable [Fintype ι] [DecidableEq J]

/-- A **selection** of one factor of every component such that `n - 1` factors belong to every
`j`. -/
def IsSelection (n : ℕ) (κ : ∀ l, Factor w l) : Prop :=
  ∀ j, (Finset.univ.filter fun l ↦ (κ l).1 = j).card = n - 1

/-- The numbers `τ` of the selected factors that belong to `j`. -/
def selectedNodes (τ : ι × ℕ → ℂ) (κ : ∀ l, Factor w l) (j : J) : Finset ℂ :=
  (Finset.univ.filter fun l ↦ (κ l).1 = j).image fun l ↦ τ (l, (κ l).2)

omit [Fintype J] in
theorem card_selectedNodes (hτ : Function.Injective τ) (κ : ∀ l, Factor w l) (j : J) :
    (selectedNodes τ κ j).card = (Finset.univ.filter fun l ↦ (κ l).1 = j).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst (hτ h)

omit [Fintype J] in
theorem momentForm_selectedNodes {κ : ∀ l, Factor w l} {z : J → 𝔼 n} :
    (∀ l, factorMap w τ l (κ l) z = 0) ↔
      ∀ j, ∀ σ ∈ selectedNodes τ κ j, momentForm n σ (z j) = 0 := by
  simp only [selectedNodes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    factorMap_eq_zero]
  refine ⟨?_, fun h l ↦ h _ _ ⟨l, rfl, rfl⟩⟩
  rintro h j _ ⟨l, rfl, rfl⟩
  exact h l

/-- At a zero of the model exactly one factor of every component vanishes, and these factors form a
selection. -/
theorem exists_selection (hn : 1 ≤ n) (hcard : Fintype.card ι = Fintype.card J * (n - 1))
    (hτ : Function.Injective τ) {z : J → 𝔼 n} (hz : ∀ j, z j ≠ 0) (h0 : modelMap w τ z = 0) :
    ∃ κ : ∀ l, Factor w l, IsSelection n κ ∧ ∀ l p, factorMap w τ l p z = 0 ↔ p = κ l := by
  classical
  choose κ hκ using fun l ↦ modelMap_eq_zero.1 (congrFun h0 l)
  have hnodes := momentForm_selectedNodes.1 hκ
  have hle (j : J) : (Finset.univ.filter fun l ↦ (κ l).1 = j).card ≤ n - 1 := by
    by_contra! h
    exact hz j (eq_zero_of_momentForm (by rw [card_selectedNodes hτ]; omega) (hnodes j))
  have hsum : ∑ j, (Finset.univ.filter fun l ↦ (κ l).1 = j).card = ∑ _j : J, (n - 1) := by
    rw [← Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _, Finset.sum_const,
      Finset.card_univ, Finset.card_univ, hcard, smul_eq_mul]
  have hsel : IsSelection n κ := fun j ↦
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).1 hsum j (Finset.mem_univ j)
  refine ⟨κ, hsel, fun l p ↦ ⟨fun hp ↦ ?_, fun h ↦ h ▸ hκ l⟩⟩
  by_contra hne
  have hnot : τ (l, p.2) ∉ selectedNodes τ κ p.1 := by
    intro h
    obtain ⟨l', hl', h⟩ := Finset.mem_image.1 h
    have h1 := hτ h
    obtain rfl : l' = l := congrArg Prod.fst h1
    have h2 : ((κ l').2 : ℕ) = p.2 := congrArg Prod.snd h1
    refine hne ?_
    have h3 : (κ l').1 = p.1 := (Finset.mem_filter.1 hl').2
    obtain ⟨j, i⟩ := p
    generalize κ l' = q at h2 h3
    obtain ⟨j', i'⟩ := q
    obtain rfl : j' = j := h3
    exact congrArg _ (Fin.ext h2.symm)
  refine hz p.1 (eq_zero_of_momentForm (T := insert (τ (l, p.2)) (selectedNodes τ κ p.1)) ?_ ?_)
  · rw [Finset.card_insert_of_notMem hnot, card_selectedNodes hτ, hsel]
    omega
  · intro σ hσ
    rcases Finset.mem_insert.1 hσ with rfl | hσ
    exacts [factorMap_eq_zero.1 hp, hnodes _ σ hσ]

/-- The sign of a zero of the model is the product of the signs of the weights of the vanishing
factors. -/
theorem zeroSign_modelMap (hn : 1 ≤ n) (hcard : Fintype.card ι = Fintype.card J * (n - 1))
    (hτ : Function.Injective τ) {z : J → 𝔼 n} (hz : ∀ j, z j ≠ 0) {κ : ∀ l, Factor w l}
    (hsel : IsSelection n κ) (hκ : ∀ l p, factorMap w τ l p z = 0 ↔ p = κ l) :
    zeroSign (modelMap w τ) z = ∏ l, (w l (κ l).1).sign := by
  classical
  obtain ⟨A, hA, hAv⟩ := hasFDerivAt_modelMap fun l ↦ (hκ l (κ l)).2 rfl
  have hC (l : ι) : ∏ p ∈ Finset.univ.erase (κ l), factorMap w τ l p z ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp ↦ mt (hκ l p).1 (Finset.ne_of_mem_erase hp)
  -- the complex linear map given by the selected factors and the functionals `⟨z_j, ·⟩`
  let L : (J → 𝔼 n) →ₗ[ℂ] (ι → ℂ) × (J → ℂ) :=
    (LinearMap.pi fun l ↦ factorForm w τ l (κ l)).prod (radialMap z)
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv ↦ funext fun j ↦ ?_
    have h1 : ∀ l, factorMap w τ l (κ l) v = 0 := fun l ↦
      factorMap_eq_zero.2 (congrFun (congrArg Prod.fst hv) l)
    have h2 := momentForm_selectedNodes.1 h1 j
    have h3 := momentForm_selectedNodes.1 (fun l ↦ (hκ l (κ l)).2 rfl) j
    obtain ⟨c, hc⟩ := exists_smul_eq_of_momentForm (by
      rw [card_selectedNodes hτ, hsel]; omega) (hz j) h3 h2
    have h4 : ⟪z j, v j⟫_ℂ = 0 := congrFun (congrArg Prod.snd hv) j
    rw [hc, inner_smul_right] at h4
    rw [hc, (mul_eq_zero.1 h4).resolve_right (inner_self_ne_zero.2 (hz j)), zero_smul]
    rfl
  have hLbij : Function.Bijective L :=
    ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_source hn hcard)).1 hLinj⟩
  let P : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := LinearEquiv.piCongrRight fun l ↦
    LinearEquiv.smulOfNeZero ℂ ℂ _ (hC l)
  let C : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) := LinearMap.pi fun l ↦
    (signConj (w l (κ l).1)).toLinearMap ∘ₗ LinearMap.proj l
  have h : zeroMap (modelMap w τ) z =
      (((P.prodCongr (LinearEquiv.refl ℂ (J → ℂ)) : ((ι → ℂ) × (J → ℂ)) ≃ₗ[ℂ] _) :
          _ →ₗ[ℂ] _).restrictScalars ℝ) ∘ₗ
        (C.prodMap (LinearMap.id : (J → ℂ) →ₗ[ℝ] (J → ℂ))) ∘ₗ L.restrictScalars ℝ := by
    rw [zeroMap_eq hA]
    exact LinearMap.ext fun v ↦ Prod.ext (funext fun l ↦ hAv v l) rfl
  rw [zeroSign, h, orientSign_comp_left, orientSign_comp (finrank_source hn hcard),
    orientSign_prodMap rfl rfl, orientSign_id, orientSign_pi rfl,
    orientSign_of_complex (T := L.restrictScalars ℝ) hLbij fun c v ↦ L.map_smul c v, mul_one,
    mul_one]
  refine Finset.prod_congr rfl fun l _ ↦ orientSign_signConj fun h ↦ ?_
  have := (κ l).2.pos
  rw [h] at this
  simp at this

/-! ### The coefficient -/

/-- The coefficient of `∏_j x_j^{n-1}` in `∏_l ∑_j w_{l j} x_j` as a sum over the selections. -/
theorem coeff_prod_linear (w : ι → J → ℤ) {m : J →₀ ℕ} (hm : ∀ j, m j = n - 1)
    [DecidableEq ι] [DecidablePred (IsSelection n (w := w))] :
    (∏ l, ∑ j, MvPolynomial.C (w l j) * MvPolynomial.X j : MvPolynomial J ℤ).coeff m =
      ∑ κ : ∀ l, Factor w l with IsSelection n κ, ∏ l, (w l (κ l).1).sign := by
  classical
  have h1 (l : ι) : (∑ j, MvPolynomial.C (w l j) * MvPolynomial.X j : MvPolynomial J ℤ) =
      ∑ p : Factor w l, MvPolynomial.C (w l p.1).sign * MvPolynomial.X p.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = ∑ _ : Fin (w l j).natAbs, MvPolynomial.C (w l j).sign * MvPolynomial.X j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_mul]
    congr 2
    rw [mul_comm]
    exact (Int.sign_mul_natAbs _).symm
  have h2 (κ : ∀ l, Factor w l) :
      ∏ l, MvPolynomial.C (w l (κ l).1).sign * (MvPolynomial.X (κ l).1 : MvPolynomial J ℤ) =
        MvPolynomial.monomial (∑ l, Finsupp.single (κ l).1 1) (∏ l, (w l (κ l).1).sign) := by
    rw [MvPolynomial.monomial_sum_prod]
    exact Finset.prod_congr rfl fun l _ ↦ MvPolynomial.C_mul_X_eq_monomial
  have h3 (κ : ∀ l, Factor w l) :
      (∑ l, Finsupp.single (κ l).1 1 : J →₀ ℕ) = m ↔ IsSelection n κ := by
    rw [DFunLike.ext_iff]
    refine forall_congr' fun j ↦ ?_
    rw [hm, Finsupp.finsetSum_apply, Finset.card_filter]
    simp only [Finsupp.single_apply]
  rw [Finset.prod_congr rfl fun l _ ↦ h1 l, Fintype.prod_sum, MvPolynomial.coeff_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [h2, MvPolynomial.coeff_monomial]
  simp only [h3]

/-! ### The orbits of zeros of the model -/

omit [DecidableEq J] in
/-- **The model.** For `|J| (n - 1)` weights `w_l ∈ ℤᴶ` there is a smooth equivariant map with
nondegenerate zeros such that the sum of the signs of its zero orbits is the coefficient of
`∏_j x_j^{n-1}` in `∏_l ∑_j w_{l j} x_j`. -/
theorem exists_model_transversal (hn : 1 ≤ n)
    (hcard : Fintype.card ι = Fintype.card J * (n - 1)) (w : ι → J → ℤ) {m : J →₀ ℕ}
    (hm : ∀ j, m j = n - 1) :
    ∃ G : (J → 𝔼 n) → ι → ℂ, IsTorusEquivariant w G ∧ Differentiable ℝ G ∧
      (∀ z ∈ unitSpheres J n, G z = 0 → IsNondegenerateZero G z) ∧
      ∃ R, IsZeroTransversal G R ∧ ∑ z ∈ R, zeroSign G z =
        (∏ l, ∑ j, MvPolynomial.C (w l j) * MvPolynomial.X j : MvPolynomial J ℤ).coeff m := by
  classical
  -- pairwise different numbers `τ`
  obtain ⟨τ, hτ⟩ : ∃ τ : ι × ℕ → ℂ, Function.Injective τ := by
    obtain ⟨e, he⟩ := Countable.exists_injective_nat (ι × ℕ)
    exact ⟨fun p ↦ (e p : ℂ), Nat.cast_injective.comp he⟩
  -- a zero for every selection
  have hex (κ : ∀ l, Factor w l) : ∃ z : J → 𝔼 n, IsSelection n κ →
      z ∈ unitSpheres J n ∧ ∀ l, factorMap w τ l (κ l) z = 0 := by
    by_cases hκ : IsSelection n κ
    · choose z hz hz0 using fun j ↦ exists_momentForm_eq_zero (n := n)
        (T := selectedNodes τ κ j) (by rw [card_selectedNodes hτ, hκ]; omega)
      exact ⟨z, fun _ ↦ ⟨hz, momentForm_selectedNodes.2 hz0⟩⟩
    · exact ⟨0, fun h ↦ absurd h hκ⟩
  choose ζ hζ using hex
  have hζG {κ : ∀ l, Factor w l} (hκ : IsSelection n κ) : modelMap w τ (ζ κ) = 0 :=
    funext fun l ↦ modelMap_eq_zero.2 ⟨κ l, (hζ κ hκ).2 l⟩
  have huniq {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n) {κ κ' : ∀ l, Factor w l}
      (h : ∀ l, factorMap w τ l (κ l) z = 0) (h' : ∀ l, factorMap w τ l (κ' l) z = 0) : κ = κ' := by
    obtain ⟨κ₁, -, h₁⟩ := exists_selection hn hcard hτ (ne_zero_of_mem_unitSpheres hz)
      (funext fun l ↦ modelMap_eq_zero.2 ⟨κ l, h l⟩)
    exact funext fun l ↦ ((h₁ l _).1 (h l)).trans ((h₁ l _).1 (h' l)).symm
  have hsign {z : J → 𝔼 n} (hz : z ∈ unitSpheres J n) (h0 : modelMap w τ z = 0) :
      ∃ κ : ∀ l, Factor w l, IsSelection n κ ∧ (∀ l, factorMap w τ l (κ l) z = 0) ∧
        zeroSign (modelMap w τ) z = ∏ l, (w l (κ l).1).sign := by
    obtain ⟨κ, h1, h2⟩ := exists_selection hn hcard hτ (ne_zero_of_mem_unitSpheres hz) h0
    exact ⟨κ, h1, fun l ↦ (h2 l _).2 rfl,
      zeroSign_modelMap hn hcard hτ (ne_zero_of_mem_unitSpheres hz) h1 h2⟩
  refine ⟨modelMap w τ, isTorusEquivariant_modelMap, differentiable_modelMap,
    fun z hz h0 ↦ ⟨h0, ?_⟩, (Finset.univ.filter (IsSelection n)).image ζ,
    ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz h0 ↦ ?_, fun z hz t ht ↦ ?_⟩, ?_⟩
  · obtain ⟨κ, -, -, h⟩ := hsign hz h0
    refine (orientSign_ne_zero_iff (finrank_source hn hcard)).1 (h.trans_ne ?_)
    refine Finset.prod_ne_zero_iff.2 fun l _ h1 ↦ ?_
    have := (κ l).2.pos
    rw [Int.sign_eq_zero_iff_zero.1 h1] at this
    simp at this
  · obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hz
    exact (hζ κ (Finset.mem_filter.1 hκ).2).1
  · obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hz
    exact hζG (Finset.mem_filter.1 hκ).2
  · obtain ⟨κ, hκ, h1, -⟩ := hsign hz h0
    have h2 := momentForm_selectedNodes.1 h1
    have h3 := momentForm_selectedNodes.1 (hζ κ hκ).2
    have h4 (j : J) : ∃ c : Circle, c • z j = ζ κ j := by
      obtain ⟨c, hc⟩ := exists_smul_eq_of_momentForm (by
        rw [card_selectedNodes hτ, hκ]; omega) (ne_zero_of_mem_unitSpheres hz j) (h2 j) (h3 j)
      have h5 : ‖c‖ = 1 := by
        have := congrArg norm hc
        rwa [norm_smul, (hζ κ hκ).1 j, hz j, mul_one, eq_comm] at this
      exact ⟨⟨c, mem_sphere_zero_iff_norm.2 h5⟩, hc.symm⟩
    choose t ht using h4
    refine ⟨t, Finset.mem_image.2 ⟨κ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hκ⟩, ?_⟩⟩
    exact (funext ht).symm
  · obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨κ', hκ', h1⟩ := Finset.mem_image.1 ht
    have hκ := (Finset.mem_filter.1 hκ).2
    have hκ' := (Finset.mem_filter.1 hκ').2
    have h2 (l : ι) : factorMap w τ l (κ l) (ζ κ') = 0 := by
      rw [h1, factorMap_smul, (hζ κ hκ).2 l, mul_zero]
    rw [← h1, huniq (hζ κ' hκ').1 h2 (hζ κ' hκ').2]
  · rw [coeff_prod_linear w hm, Finset.sum_image fun κ hκ κ' hκ' h ↦ ?_]
    · refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      have hκ := (Finset.mem_filter.1 hκ).2
      obtain ⟨κ₁, -, h1, h2⟩ := hsign (hζ κ hκ).1 (hζG hκ)
      rw [h2, huniq (hζ κ hκ).1 h1 (hζ κ hκ).2]
    · have hκ := (Finset.mem_filter.1 hκ).2
      have hκ' := (Finset.mem_filter.1 hκ').2
      exact huniq (hζ κ hκ).1 (hζ κ hκ).2 (h ▸ (hζ κ' hκ').2)

end SymRestr
