module

public import SymRestr.Fields
public import SymRestr.Weights

/-!
# Symmetric restrictions for the torus: the upper bound of Theorem A

* `SymRestr.exists_coeffForm_eq_zero`: a criterion for the vanishing of prescribed coefficients of
  the restrictions of continuous fields of forms, by a product of linear forms;
* `SymRestr.weightDegree d s`: the number `D_d(s)`, half the number of pairs `(α, β)` with
  `|α| + |β| = d` and `α₁ ≠ β₁`;
* `SymRestr.degreeOf_prod_weight`: the degree of the product of the weights in every variable is
  `D_d(s)`;
* `SymRestr.theorem_A_fields`: for `n ≥ 2s + ∑ D_{dᵢ}(s)` any continuous fields of forms of degrees
  `d₁, …, dₘ` over the oriented `2s`-dimensional subspaces of `ℝⁿ` have a common `Tˢ`-symmetric
  restriction.
-/

@[expose] public section

noncomputable section

open Set Module MvPolynomial

namespace SymRestr

variable {s : ℕ}

/-! ### The criterion -/

/-- The rotations of the torus preserve the orientations. -/
theorem map_torusRotation (t : Fin s → Circle) (o : Orientation ℝ (CSpace s) (Fin (2 * s))) :
    Orientation.map (Fin (2 * s)) (torusRotation s t).toLinearEquiv o = o := by
  have hsq (c : Circle) : ∃ u : Circle, u * u = c :=
    ⟨Circle.exp (Complex.arg c / 2), by rw [← Circle.exp_add, add_halves, Circle.exp_arg]⟩
  choose u hu using fun j => hsq (t j)
  have ht : torusRotation s t = torusRotation s u * torusRotation s u := by
    rw [← map_mul]
    exact congrArg _ (funext fun j => (hu j).symm)
  refine (Orientation.map_eq_iff_det_pos o (torusRotation s t).toLinearEquiv
    (by simp [finrank_cspace])).2 ?_
  have h1 : ((torusRotation s t).toLinearEquiv : CSpace s →ₗ[ℝ] CSpace s) =
      (torusRotation s u).toLinearEquiv.toLinearMap ∘ₗ (torusRotation s u).toLinearEquiv := by
    rw [ht]
    rfl
  rw [h1, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

/-- **A criterion for the vanishing of coefficients.** Let `m_l`, `l ∈ ι`, be pairs of exponents and
`i_l` indices of forms. If the product of the linear forms of the weights of the `m_l` and of the
polynomial `∏ xᵢ ∏_{i<j} (xᵢ² - xⱼ²)` does not lie in the ideal `(x₁ⁿ, …, xₛⁿ)`, then for any
continuous fields of forms over the oriented `2s`-dimensional subspaces of `ℝⁿ` there is a linear
isometry `X : ℂˢ → ℝⁿ` such that the coefficients at `m_l` of the restrictions of the fields with
the indices `i_l` along `X` vanish. -/
theorem exists_coeffForm_eq_zero {n m : ℕ} {d : Fin m → ℕ} {ι : Type*} [Fintype ι]
    (i : ι → Fin m) (e : ι → ExpPair s)
    (h : (∏ l, ∑ j, (weight (e l) j : ℚ) • X j) * stiefelProd s ℚ ∉
      Ideal.span (range fun j : Fin s => (X j : MvPolynomial (Fin s) ℚ) ^ n))
    (o : Orientation ℝ (CSpace s) (Fin (2 * s)))
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) (2 * s) (d i)) :
    ∃ X : CSpace s →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ l, coeffForm (e l) ((P (i l)).restrict (finrank_cspace s) o X) = 0 := by
  obtain ⟨X, hX⟩ := exists_zero_torus_isometries (fun l => weight (e l)) h
    (fun X l => coeffForm (e l) ((P (i l)).restrict (finrank_cspace s) o X))
    (continuous_pi fun l => (LinearMap.continuous_of_finiteDimensional _).comp
      ((P (i l)).continuous_restrict (finrank_cspace s) o)) fun t X l => by
      rw [← coeffForm_comp_rotation]
      congr 1
      exact Form.ext fun y => (P (i l)).restrict_comp (finrank_cspace s) o (finrank_cspace s) o
        (torusRotation s t) (map_torusRotation t o) X y
  exact ⟨X, fun l => congrFun hX l⟩

/-- The criterion for common `Tˢ`-symmetric restrictions: the product of the linear forms of all
weights is the Euler class (2.4). -/
theorem exists_torus_restriction {n m : ℕ} {d : Fin m → ℕ}
    (h : (∏ l : Σ i, WeightIndex s (d i), ∑ j, (weight l.2.1 j : ℚ) • X j) * stiefelProd s ℚ ∉
      Ideal.span (range fun j : Fin s => (X j : MvPolynomial (Fin s) ℚ) ^ n))
    (o : Orientation ℝ (CSpace s) (Fin (2 * s)))
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) (2 * s) (d i)) :
    FormField.HasCommonRestriction (torusGroup s) (finrank_cspace s) o P := by
  obtain ⟨X, hX⟩ := exists_coeffForm_eq_zero (fun l : Σ i, WeightIndex s (d i) => l.1)
    (fun l => l.2.1) h o P
  exact ⟨X, fun i => weightMap_eq_zero_iff.1 (funext fun l => hX ⟨i, l⟩)⟩

/-! ### The number `D_d(s)` -/

/-- The number `D_d(s) = ½ #{(α, β) ∈ ℕˢ × ℕˢ : |α| + |β| = d, α₁ ≠ β₁}`. -/
def weightDegree (d s : ℕ) [NeZero s] : ℕ :=
  {p : (Fin s → ℕ) × (Fin s → ℕ) | ∑ j, p.1 j + ∑ j, p.2 j = d ∧ p.1 0 ≠ p.2 0}.ncard / 2

/-- The pairs of exponents of degree `d` whose weight has a nonzero entry at `j`. -/
def activePairs (s d : ℕ) (j : Fin s) : Set (ExpPair s) := {m | m.degree = d ∧ weight m j ≠ 0}

/-- Exactly half of the pairs with `αⱼ ≠ βⱼ` have positive weight. -/
theorem ncard_activePairs {s d : ℕ} (j : Fin s) :
    (activePairs s d j).ncard = 2 * {l : WeightIndex s d | weight l.1 j ≠ 0}.ncard := by
  set B : Set (ExpPair s) := {m | (m.degree = d ∧ IsPos (weight m)) ∧ weight m j ≠ 0}
  have hB : B.Finite := (finite_degree_eq s d).subset fun m h => h.1.1
  have h1 : activePairs s d j = B ∪ swapPair '' B := by
    ext m
    constructor
    · rintro ⟨hd, hj⟩
      rcases isPos_or_neg (w := weight m) (fun h => hj (congrFun h j)) with h | h
      · exact .inl ⟨⟨hd, h⟩, hj⟩
      · refine .inr ⟨swapPair m, ⟨⟨by rwa [degree_swapPair], by rwa [weight_swapPair]⟩, ?_⟩,
          swapPair_swapPair m⟩
        rw [weight_swapPair]
        exact neg_ne_zero.2 hj
    · rintro (⟨⟨hd, -⟩, hj⟩ | ⟨m, ⟨⟨hd, -⟩, hj⟩, rfl⟩)
      · exact ⟨hd, hj⟩
      · refine ⟨by rwa [degree_swapPair], ?_⟩
        rw [weight_swapPair]
        exact neg_ne_zero.2 hj
  have h2 : Disjoint B (swapPair '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨-, h⟩, -⟩ ⟨m, ⟨⟨-, h'⟩, -⟩, rfl⟩
    rw [weight_swapPair] at h
    exact h'.not_neg h
  have h3 : B = Subtype.val '' {l : WeightIndex s d | weight l.1 j ≠ 0} := by
    ext m
    exact ⟨fun h => ⟨⟨m, h.1⟩, h.2, rfl⟩, by rintro ⟨l, hl, rfl⟩; exact ⟨l.2, hl⟩⟩
  rw [h1, ncard_union_eq h2 hB (hB.image _), ncard_image_of_injective _ swapPair_injective, h3,
    ncard_image_of_injective _ Subtype.val_injective, two_mul]

/-- The number of positive weights with a nonzero entry at `j` is `D_d(s)`, for every `j`. -/
theorem ncard_weight_ne_zero {s : ℕ} [NeZero s] (d : ℕ) (j : Fin s) :
    {l : WeightIndex s d | weight l.1 j ≠ 0}.ncard = weightDegree d s := by
  let σ : Equiv.Perm (Fin s) := Equiv.swap 0 j
  let F : ExpPair s → (Fin s → ℕ) × (Fin s → ℕ) :=
    fun m => (fun i => m (.inl (σ i)), fun i => m (.inr (σ i)))
  have hF : Function.Injective F := fun m m' h => by
    ext i
    rcases i with i | i
    · simpa [F] using congrFun (congrArg Prod.fst h) (σ.symm i)
    · simpa [F] using congrFun (congrArg Prod.snd h) (σ.symm i)
  have h : {p : (Fin s → ℕ) × (Fin s → ℕ) | ∑ j, p.1 j + ∑ j, p.2 j = d ∧ p.1 0 ≠ p.2 0} =
      F '' activePairs s d j := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => p.1 (σ.symm i))
        fun i => p.2 (σ.symm i)), ⟨?_, ?_⟩, ?_⟩
      · rw [degree_eq_sum, ← h1]
        exact congrArg₂ _ (Equiv.sum_comp σ.symm p.1) (Equiv.sum_comp σ.symm p.2)
      · simpa [weight, σ, sub_eq_zero] using h2
      · ext i <;> simp [F]
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← h1, degree_eq_sum]
        exact congrArg₂ _ (Equiv.sum_comp σ fun i => m (.inl i))
          (Equiv.sum_comp σ fun i => m (.inr i))
      · simpa [weight, σ, sub_eq_zero, F] using h2
  rw [weightDegree, h, ncard_image_of_injective _ hF, ncard_activePairs]
  omega

/-! ### Theorem A for continuous fields -/

/-- The linear form of a nonzero vector is not zero. -/
theorem sum_smul_X_ne_zero {w : Fin s → ℤ} (hw : w ≠ 0) :
    ∑ j, (w j : ℚ) • (X j : MvPolynomial (Fin s) ℚ) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  intro h
  have h1 := congrArg (eval (Pi.single j (1 : ℚ))) h
  rw [map_sum, Finset.sum_eq_single j (fun i _ hi => by simp [smul_eval, hi]) (by simp)] at h1
  simp [smul_eval] at h1
  exact hj h1

theorem degreeOf_sum_smul_X_le (w : Fin s → ℤ) (j : Fin s) :
    degreeOf j (∑ i, (w i : ℚ) • (X i : MvPolynomial (Fin s) ℚ)) ≤ if w j ≠ 0 then 1 else 0 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [smul_eq_C_mul]
  by_cases hi : w i = 0
  · simp [hi]
  · refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [degreeOf_X]
    split_ifs <;> simp_all

theorem degreeOf_sum_smul_X (w : Fin s → ℤ) (j : Fin s) :
    degreeOf j (∑ i, (w i : ℚ) • (X i : MvPolynomial (Fin s) ℚ)) = if w j ≠ 0 then 1 else 0 := by
  classical
  refine le_antisymm (degreeOf_sum_smul_X_le w j) ?_
  split_ifs with hj
  · have hc : (∑ i, (w i : ℚ) • (X i : MvPolynomial (Fin s) ℚ)).coeff
        (Finsupp.single j 1) = w j := by
      rw [coeff_sum, Finset.sum_eq_single j (fun i _ hi => by
        simp [coeff_X, (Finsupp.single_left_injective one_ne_zero).ne hi]) (by simp)]
      simp
    have h := monomial_le_degreeOf j (mem_support_iff.2 (hc.trans_ne (Int.cast_ne_zero.2 hj)))
    simpa using h
  · exact Nat.zero_le _

/-- **The Euler class (2.4).** The product of the linear forms of the weights of the forms of degree
`d` is a nonzero polynomial, and its degree in every variable `x_j` is `D_d(s)`. -/
theorem degreeOf_prod_weight [NeZero s] (d : ℕ) (j : Fin s) :
    ∏ l : WeightIndex s d, ∑ i, (weight l.1 i : ℚ) • (X i : MvPolynomial (Fin s) ℚ) ≠ 0 ∧
      degreeOf j (∏ l : WeightIndex s d, ∑ i, (weight l.1 i : ℚ) • (X i : MvPolynomial (Fin s) ℚ)) =
        weightDegree d s := by
  classical
  refine ⟨Finset.prod_ne_zero_iff.2 fun l _ => sum_smul_X_ne_zero l.2.2.ne_zero, ?_⟩
  rw [degreeOf_prod_eq _ _ fun l _ => sum_smul_X_ne_zero l.2.2.ne_zero]
  simp only [degreeOf_sum_smul_X]
  rw [← ncard_weight_ne_zero d j, Finset.sum_boole, ncard_eq_toFinset_card']
  simp

/-- **Theorem A, upper bound.** Let `s ≥ 1` and `n ≥ 2s + ∑ᵢ D_{dᵢ}(s)`. Then any continuous fields
of forms of degrees `d₁, …, dₘ` over the oriented `2s`-dimensional subspaces of `ℝⁿ` have a common
`Tˢ`-symmetric restriction. -/
theorem theorem_A_fields [NeZero s] {n m : ℕ} {d : Fin m → ℕ}
    (hn : 2 * s + ∑ i, weightDegree (d i) s ≤ n) (o : Orientation ℝ (CSpace s) (Fin (2 * s)))
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) (2 * s) (d i)) :
    FormField.HasCommonRestriction (torusGroup s) (finrank_cspace s) o P := by
  classical
  refine exists_torus_restriction (mul_stiefelProd_not_mem_of_degreeOf_le
    (Finset.prod_ne_zero_iff.2 fun l _ => sum_smul_X_ne_zero l.2.2.2.ne_zero) fun j => ?_) o P
  have h1 : degreeOf j (∏ l : Σ i, WeightIndex s (d i), ∑ i, (weight l.2.1 i : ℚ) •
      (X i : MvPolynomial (Fin s) ℚ)) ≤ ∑ i, weightDegree (d i) s := by
    refine (degreeOf_prod_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => degreeOf_sum_smul_X_le (weight l.2.1) j).trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    rw [← ncard_weight_ne_zero (d i) j, Finset.sum_boole, ncard_eq_toFinset_card']
    simp
  omega

/-- **Theorem A, upper bound for forms.** -/
theorem theorem_A_upper [NeZero s] {n m : ℕ} {d : Fin m → ℕ}
    (hn : 2 * s + ∑ i, weightDegree (d i) s ≤ n) : AlwaysRestricts (torusGroup s) d n := by
  intro P
  have : Nonempty (Orientation ℝ (CSpace s) (Fin (2 * s))) :=
    ⟨((finBasisOfFinrankEq ℝ (CSpace s) (finrank_cspace s))).orientation⟩
  obtain ⟨X, hX⟩ := theorem_A_fields hn (Classical.arbitrary _)
    fun i => FormField.ofForm (P i) (2 * s)
  exact ⟨X, hX⟩

/-- The bound `n_{Tˢ}(d₁, …, dₘ) ≤ 2s + ∑ᵢ D_{dᵢ}(s)`. -/
theorem threshold_torus_le [NeZero s] {m : ℕ} (d : Fin m → ℕ) :
    threshold (torusGroup s) d ≤ 2 * s + ∑ i, weightDegree (d i) s :=
  threshold_le (theorem_A_upper le_rfl)

end SymRestr
