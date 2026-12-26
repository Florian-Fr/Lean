module

public import TopComb.FramedManifolds.Signature

@[expose] public section

/-!
# The index of a form on a graded space and of a product of two forms

* **Graded spaces** (`TopComb.IndexClasses.quadIndex_eq_of_weights`): let `Q` be a quadratic form on
  a finite product `∏ Vⱼ` of real vector spaces, each with a weight `wⱼ ∈ ℤ`, such that
  `Vⱼ` and `Vₖ` are orthogonal unless `wⱼ + wₖ = 0`. Then the index of `Q` is the index of its
  restriction to the product of the `Vⱼ` of weight `0`.
* **Products of symmetric forms** (`TopComb.IndexClasses.quadIndex_basis_of_orthogonal`): the index
  of the product of two symmetric bilinear forms is the product of the indices.
* **Products of alternating forms** (`TopComb.IndexClasses.quadIndex_basis_of_isAlt`): the product
  of two alternating bilinear forms is a symmetric form of index `0`.

The product of two forms `β` on `V` and `β'` on `W` is considered on `V ⊗ W`, written as the space
of functions from the index set of a basis of `W` to `V`.
-/

noncomputable section

open Module QuadraticMap
open TopComb.FramedManifolds

namespace TopComb.IndexClasses

/-- **A form with a linear automorphism `T` with `Q(T x) = -Q(x)`** has index `0`. -/
theorem quadIndex_eq_zero_of_equiv {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
    (T : V ≃ₗ[ℝ] V) (h : ∀ x, Q (T x) = -Q x) : quadIndex Q = 0 := by
  have h₁ := quadIndex_eq_of_linearEquiv (Q := -Q) (Q' := Q) T h
  rw [quadIndex_neg] at h₁
  omega

section Graded

variable {J : Type*} [Fintype J] {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
  [∀ j, FiniteDimensional ℝ (V j)]

/-- **Graded spaces**: if the summands `Vⱼ` and `Vₖ` are orthogonal unless their weights have the
sum `0`, then the index of the form is that of its restriction to the summands of weight `0`. -/
theorem quadIndex_eq_of_weights (w : J → ℤ) (c : ∀ j k, V j →ₗ[ℝ] V k →ₗ[ℝ] ℝ)
    (hc : ∀ j k, w j + w k ≠ 0 → c j k = 0) {Q : QuadraticForm ℝ (∀ j, V j)}
    (hQ : ∀ x, Q x = ∑ j, ∑ k, c j k (x j) (x k))
    {Q₀ : QuadraticForm ℝ (∀ j : {j // w j = 0}, V j)}
    (hQ₀ : ∀ x, Q₀ x = ∑ j : {j // w j = 0}, ∑ k : {j // w j = 0}, c j k (x j) (x k)) :
    quadIndex Q = quadIndex Q₀ := by
  classical
  let i : (∀ j : {j // ¬ w j = 0}, V j) →ₗ[ℝ] ∀ j, V j :=
    LinearMap.pi fun j ↦ if h : ¬ w j = 0 then
      (LinearMap.proj (⟨j, h⟩ : {j // ¬ w j = 0}) : (∀ j : {j // ¬ w j = 0}, V j) →ₗ[ℝ] V j) else 0
  have hi (x : ∀ j : {j // ¬ w j = 0}, V j) (j : J) :
      i x j = if h : ¬ w j = 0 then x ⟨j, h⟩ else 0 := by
    simp only [i, LinearMap.pi_apply]
    split_ifs <;> rfl
  let Q₁ : QuadraticForm ℝ (∀ j : {j // ¬ w j = 0}, V j) := Q.comp i
  have h₁ : quadIndex Q₁ = 0 := by
    let u (j : {j // ¬ w j = 0}) : ℝˣ := if w j < 0 then -1 else 1
    refine quadIndex_eq_zero_of_equiv (LinearEquiv.piCongrRight fun j ↦
      LinearEquiv.smulOfUnit (u j)) fun x ↦ ?_
    change Q _ = -Q _
    rw [hQ, hQ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : w j + w k = 0
    swap
    · rw [hc j k hjk]
      simp
    rw [hi, hi, hi, hi]
    by_cases hj : w j = 0
    · simp [hj]
    have hk : ¬ w k = 0 := by omega
    simp only [hj, hk, not_false_eq_true, dite_true, LinearEquiv.piCongrRight_apply, u]
    change c j k ((if w j < 0 then (-1 : ℝˣ) else 1) • x ⟨j, hj⟩)
      ((if w k < 0 then (-1 : ℝˣ) else 1) • x ⟨k, hk⟩) = _
    rcases lt_or_ge (w j) 0 with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]
      simp
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp
  let e : (∀ j, V j) ≃ₗ[ℝ] _ := { Equiv.piEquivPiSubtypeProd (fun j ↦ w j = 0) V with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have h₂ : quadIndex Q = quadIndex (Q₀.prod Q₁) := by
    refine quadIndex_eq_of_linearEquiv e fun x ↦ ?_
    change Q₀ (fun j ↦ x j) + Q (i fun j ↦ x j) = Q x
    rw [hQ₀, hQ, hQ, ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ w j = 0) fun j ↦
      ∑ k, c j k (x j) (x k), ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ w j = 0) fun j ↦
      ∑ k, c j k (i (fun j ↦ x j) j) (i (fun j ↦ x j) k)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · rw [← Fintype.sum_subtype_add_sum_subtype (fun k ↦ w k = 0) fun k ↦ c j k (x j) (x k)]
      refine left_eq_add.2 (Finset.sum_eq_zero fun k _ ↦ ?_)
      rw [hc j k (by have := j.2; have := k.2; omega), LinearMap.zero_apply, LinearMap.zero_apply]
    · rw [Finset.sum_eq_zero fun (j : {j // w j = 0}) _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [hi, dite_eq_right (not_not.2 j.2), map_zero, LinearMap.zero_apply], zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hi, dite_eq_left j.2, hi]
      split_ifs with hk
      · rw [hc j k (by have := j.2; omega), LinearMap.zero_apply, LinearMap.zero_apply,
          LinearMap.zero_apply]
      · rfl
  rw [h₂, quadIndex_prod, h₁, add_zero]

end Graded

section Products

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W]
  [Module ℝ W] [FiniteDimensional ℝ W]

/-- **Alternating forms**: there is an involution `T` with `β(T x, T y) = -β(x, y)`. -/
theorem exists_involution_of_isAlt {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (β : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hβ : ∀ x, β x x = 0) :
    ∃ T : W →ₗ[ℝ] W, (∀ x, T (T x) = x) ∧ ∀ x y, β (T x) (T y) = -β x y := by
  have hs (x y : W) : β y x = -β x y := by
    have h := hβ (x + y)
    simp only [map_add, LinearMap.add_apply, hβ] at h
    linarith
  suffices H : ∀ (n : ℕ) (U : Submodule ℝ W), finrank ℝ U = n → ∃ T : U →ₗ[ℝ] U,
      (∀ x, T (T x) = x) ∧ ∀ x y : U, β (T x) (T y) = -β x y by
    obtain ⟨T, h₁, h₂⟩ := H _ ⊤ rfl
    refine ⟨(⊤ : Submodule ℝ W).subtype ∘ₗ T ∘ₗ (LinearMap.id.codRestrict ⊤ fun _ ↦ trivial),
      fun x ↦ ?_, fun x y ↦ h₂ ⟨x, trivial⟩ ⟨y, trivial⟩⟩
    exact congrArg Subtype.val (h₁ ⟨x, trivial⟩)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hU
    by_cases h₀ : ∀ x y : U, β x y = 0
    · exact ⟨LinearMap.id, fun _ ↦ rfl, fun x y ↦ by simp [h₀]⟩
    push Not at h₀
    obtain ⟨e, f', hef'⟩ := h₀
    obtain ⟨f, hef⟩ : ∃ f : U, β (e : W) (f : W) = 1 := ⟨(β e f')⁻¹ • f', by
      change β e ((β e f')⁻¹ • (f' : W)) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hef']⟩
    have hfe : β (f : W) (e : W) = -1 := by rw [hs, hef]
    let U' : Submodule ℝ W := U ⊓ LinearMap.ker (β e) ⊓ LinearMap.ker (β f)
    have hU' : U' < U := by
      refine lt_of_le_of_ne (inf_le_left.trans inf_le_left) fun h ↦ ?_
      have h₁ : (e : W) ∈ U' := h.ge e.2
      have h₂ : β f e = 0 := h₁.2
      norm_num [hfe] at h₂
    have hlt : finrank ℝ U' < n := (Submodule.finrank_lt_finrank_of_lt hU').trans_eq hU
    obtain ⟨T, h₁, h₂⟩ := ih _ hlt U' rfl
    -- the projection to `U'`
    let π₀ : U →ₗ[ℝ] W := U.subtype - (β.flip f ∘ₗ U.subtype).smulRight (e : W) +
      (β.flip e ∘ₗ U.subtype).smulRight (f : W)
    have hπ₀ (x : U) : π₀ x = x - β x f • (e : W) + β x e • (f : W) := rfl
    let π : U →ₗ[ℝ] U' := π₀.codRestrict U' fun x ↦ by
      rw [hπ₀]
      refine ⟨⟨U.add_mem (U.sub_mem x.2 (U.smul_mem _ e.2)) (U.smul_mem _ f.2), ?_⟩, ?_⟩
      · change β e _ = 0
        rw [map_add, map_sub, map_smul, map_smul, hβ, hef, hs x e]
        simp
      · change β f _ = 0
        rw [map_add, map_sub, map_smul, map_smul, hβ, hfe, hs x f]
        simp
    have hπ (x : U) : (π x : W) = x - β x f • (e : W) + β x e • (f : W) := rfl
    have hT (z : U') : β e z = 0 ∧ β f z = 0 ∧ β z e = 0 ∧ β z f = 0 :=
      ⟨z.2.1.2, z.2.2, by rw [hs, show β e z = 0 from z.2.1.2, neg_zero],
        by rw [hs, show β f z = 0 from z.2.2, neg_zero]⟩
    let S : U →ₗ[ℝ] U := (β.flip f ∘ₗ U.subtype).smulRight f - (β.flip e ∘ₗ U.subtype).smulRight e +
      (Submodule.inclusion hU'.le) ∘ₗ T ∘ₗ π
    have hS (x : U) : (S x : W) = β x f • (f : W) - β x e • (e : W) + T (π x) := rfl
    have hSe (x : U) : β (S x) e = -β x f := by
      rw [hS, map_add, map_sub, map_smul, map_smul]
      simp [hβ, hfe, (hT _).2.2.1]
    have hSf (x : U) : β (S x) f = -β x e := by
      rw [hS, map_add, map_sub, map_smul, map_smul]
      simp [hβ, hef, (hT _).2.2.2]
    have hπS (x : U) : π (S x) = T (π x) := by
      refine Subtype.ext ?_
      rw [hπ, hSe, hSf, hS]
      module
    have hdec (x : U) : (x : W) = β x f • (e : W) - β x e • (f : W) + π x := by
      rw [hπ]
      module
    refine ⟨S, fun x ↦ Subtype.ext ?_, fun x y ↦ ?_⟩
    · rw [hS, hSe, hSf, hπS, h₁]
      conv_rhs => rw [hdec x]
      module
    · have h₃ := h₂ (π x) (π y)
      rw [hS x, hS y]
      conv_rhs => rw [hdec x, hdec y]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hβ, hef, hfe, (hT _).1, (hT _).2.1, (hT _).2.2.1,
        (hT _).2.2.2, h₃]
      ring

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ W] in
/-- **Products of symmetric forms**: the index is multiplicative. The second form is given in an
orthogonal basis. -/
theorem quadIndex_basis_of_orthogonal {Q : QuadraticForm ℝ V} {Q' : QuadraticForm ℝ W}
    (β' : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hQ' : ∀ x, Q' x = β' x x) (b : Basis ι ℝ W)
    (hb : ∀ i j, i ≠ j → β' (b i) (b j) = 0) {R : QuadraticForm ℝ (ι → V)}
    (hR : ∀ x, R x = ∑ i, β' (b i) (b i) * Q (x i)) :
    quadIndex R = quadIndex Q * quadIndex Q' := by
  classical
  have h₁ : quadIndex Q' = ∑ i, (SignType.sign (β' (b i) (b i)) : ℤ) := by
    rw [← quadIndex_weightedSumSquares]
    refine quadIndex_eq_of_linearEquiv b.equivFun fun x ↦ ?_
    rw [weightedSumSquares_apply, hQ']
    conv_rhs => rw [← b.sum_equivFun x]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hb j i hj]; simp) (by simp)]
    ring
  have h₂ : R = QuadraticMap.pi fun i ↦ β' (b i) (b i) • Q := QuadraticMap.ext fun x ↦ by
    rw [hR, pi_apply]
    rfl
  rw [h₂, quadIndex_pi, h₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (β' (b i) (b i)) 0 with h | h | h
  · rw [show β' (b i) (b i) • Q = -((-β' (b i) (b i)) • Q) from
      QuadraticMap.ext fun x ↦ by simp, quadIndex_neg, quadIndex_smul_of_pos Q (neg_pos.2 h)]
    simp [h]
  · simp [h, quadIndex_zero]
  · rw [quadIndex_smul_of_pos Q h]
    simp [h]

omit [FiniteDimensional ℝ V] in
/-- **Products of alternating forms** have index `0`. -/
theorem quadIndex_basis_of_isAlt (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β' : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hβ' : ∀ x, β' x x = 0) (b : Basis ι ℝ W)
    {R : QuadraticForm ℝ (ι → V)} (hR : ∀ x, R x = ∑ i, ∑ j, β (x i) (x j) * β' (b i) (b j)) :
    quadIndex R = 0 := by
  classical
  obtain ⟨T, hT, hT'⟩ := exists_involution_of_isAlt β' hβ'
  let τ (i j : ι) : ℝ := b.repr (T (b i)) j
  let S : (ι → V) →ₗ[ℝ] ι → V := LinearMap.pi fun j ↦ ∑ i, τ i j • LinearMap.proj i
  have hS (x) (j) : S x j = ∑ i, τ i j • x i := by simp [S]
  have hτ (i) : ∑ j, τ i j • b j = T (b i) := b.sum_repr _
  have hSS (x) : S (S x) = x := funext fun k ↦ by
    have h₁ (i) : ∑ j, τ i j * τ j k = if i = k then 1 else 0 := by
      have h₂ := congrArg (fun y ↦ b.repr y k) (hT (b i))
      rw [← hτ i, map_sum, map_sum, Finsupp.finsetSum_apply, b.repr_self,
        Finsupp.single_apply] at h₂
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h₂
      rw [map_smul, map_smul]
      rfl
    rw [hS]
    simp only [hS, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rw [Finset.sum_eq_single k (fun i _ hi ↦ ?_) (by simp)]
    · rw [show ∑ j, τ j k * τ k j = 1 by simpa [mul_comm] using h₁ k, one_smul]
    · rw [show ∑ j, τ j k * τ i j = 0 by simpa [mul_comm, hi] using h₁ i, zero_smul]
  refine quadIndex_eq_zero_of_equiv (LinearEquiv.ofInvolutive S hSS) fun x ↦ ?_
  change R (S x) = _
  have h₁ (i j) : ∑ k, ∑ l, τ i k * τ j l * β' (b k) (b l) = -β' (b i) (b j) := by
    rw [← hT', ← hτ, ← hτ]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h₂ (f : ι → ι → ι → ι → ℝ) :
      ∑ k, ∑ l, ∑ i, ∑ j, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm, Finset.sum_comm]
  have h₃ : R (S x) = ∑ k, ∑ l, ∑ i, ∑ j, τ i k * τ j l * β (x i) (x j) * β' (b k) (b l) := by
    rw [hR]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hS, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h₃, h₂, hR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_neg, ← h₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end Products

end TopComb.IndexClasses
