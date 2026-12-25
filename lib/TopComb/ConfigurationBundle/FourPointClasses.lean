module

public import TopComb.ConfigurationBundle.DualClasses

/-!
# The dual Stiefel–Whitney classes for four points

Let `d = k + 1 ≥ 2`, let `ξ = configurationBundle d 4` be the bundle over the space
`F(ℝ^d, 4)/𝔖_4`, and let `g : WreathTower k 2 → F(ℝ^d, 4)/𝔖_4` be a map along which `ξ` pulls back
to `WreathTower.bundle k 2`, as in `Configuration.exists_fiberMap_bundle`. The cohomology of
`WreathTower k 2` is `𝔽₂[V₁, V₂]/(V₁^d, V₂^d) ⊕ I`, with `deg V₁ = 1` and `deg V₂ = 2`, and
`WreathTower.reduction` is the projection to the first summand.

* `Configuration.reduction_totalSW_four`: the total class of the bundle has the image
  `1 + V₁² + V₂ + V₁ V₂`, and `Configuration.reduction_sw_four` is about its components;
* `Configuration.reduction_dualTotal_four`: **if `d ≤ 2^a`, then the total dual class has the image
  `∏_{i < a} (1 + V₁^{2^{i+1}} + V₂^{2^i} + (V₁ V₂)^{2^i})`**;
* `Configuration.reduction_dualTotal_four_three`, `Configuration.reduction_dualTotal_four_six`: this
  product for `d = 3` and for `d = 6`;
* `Configuration.reduction_dualSW_four_three`, `Configuration.reduction_dualSW_four_six`: the images
  of the single dual classes in these two cases.

These are the computations in Remarks 5.8 and 5.9 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb,
W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open MvPolynomial Module
open TopComb.Height TopComb.ProjectionBundle TopComb.WreathTower
open TopComb.Geometry (UnorderedEuclidean)
open TopComb.Postnikov (pull)

namespace TopComb.Configuration

/-- The variable `V₁`, of degree 1. -/
local notation "V₁" => (MvPolynomial.X 0 : MvPolynomial (Fin 2) F)

/-- The variable `V₂`, of degree 2. -/
local notation "V₂" => (MvPolynomial.X 1 : MvPolynomial (Fin 2) F)

/-! ### Polynomials in two variables of the degrees 1 and 2 -/

/-- The monomial `V₁^a V₂^b`. -/
def twoMonomial (a b : ℕ) : MvPolynomial (Fin 2) F := V₁ ^ a * V₂ ^ b

/-- The exponent vector `(a, b)`. -/
def twoExponent (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b]

theorem twoMonomial_eq (a b : ℕ) : twoMonomial a b = monomial (twoExponent a b) 1 := by
  have h : twoExponent a b = Finsupp.single 0 a + Finsupp.single 1 b := by
    ext i
    fin_cases i <;> simp [twoExponent]
  rw [h, twoMonomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    monomial_mul_monomial, one_mul]

theorem twoExponent_injective {a b a' b' : ℕ} (h : twoExponent a b = twoExponent a' b') :
    a = a' ∧ b = b' :=
  ⟨congrArg (fun e : Fin 2 →₀ ℕ ↦ e 0) h, congrArg (fun e : Fin 2 →₀ ℕ ↦ e 1) h⟩

theorem coeff_twoMonomial (a b a' b' : ℕ) : (twoMonomial a b).coeff (twoExponent a' b') =
    if a = a' ∧ b = b' then 1 else 0 := by
  classical
  rw [twoMonomial_eq, coeff_monomial]
  refine if_congr ⟨twoExponent_injective, ?_⟩ rfl rfl
  rintro ⟨rfl, rfl⟩
  rfl

/-- The monomial `V₁^a V₂^b` has the degree `a + 2 b`. -/
theorem component_twoMonomial (n a b : ℕ) :
    component 2 n (twoMonomial a b) = if a + 2 * b = n then twoMonomial a b else 0 := by
  have h : IsWeightedHomogeneous (fun r : Fin 2 ↦ 2 ^ (r : ℕ)) (twoMonomial a b) (a + 2 * b) := by
    rw [twoMonomial_eq]
    refine isWeightedHomogeneous_monomial _ _ _ ?_
    rw [weight_eq, WreathTower.weight, Fin.sum_univ_two]
    change a * 2 ^ 0 + b * 2 ^ 1 = _
    ring
  split_ifs with hn
  · subst hn
    exact h.weightedHomogeneousComponent_same
  · exact h.weightedHomogeneousComponent_ne n (Ne.symm hn)

variable {k : ℕ}

/-- A polynomial with a monomial `V₁^a V₂^b`, `a, b < d`, is not zero modulo `(V₁^d, V₂^d)`. -/
theorem mk_ne_zero_of_coeff {p : MvPolynomial (Fin 2) F} {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    (h : p.coeff (twoExponent a b) ≠ 0) :
    (Ideal.Quotient.mk _ p : TruncatedPolynomialRing F (Fin 2) (k + 1)) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, TruncatedPolynomialRing.mem_span_iff]
  intro h0
  obtain ⟨i, hi⟩ := h0 _ (mem_support_iff.2 h)
  fin_cases i
  · exact absurd ha (not_le.2 hi)
  · exact absurd hb (not_le.2 hi)

/-! ### The total class -/

/-- The polynomial `powPoly 1 2` is `1 + V₁² + V₂ + V₁ V₂`. -/
theorem powPoly_one_two : powPoly 1 2 =
    1 + V₁ ^ 2 + V₂ + V₁ * V₂ := by
  have h1 : powPoly 1 1 = 1 + MvPolynomial.X 0 := by
    have h : component 0 0 (1 : MvPolynomial (Fin 0) F) = 1 :=
      (isWeightedHomogeneous_one F _).weightedHomogeneousComponent_same
    have h' : component 0 1 (1 : MvPolynomial (Fin 0) F) = 0 :=
      (isWeightedHomogeneous_one F _).weightedHomogeneousComponent_ne 1 one_ne_zero
    rw [powPoly, powPoly, wreathPoly, show 1 * 2 ^ 0 + 1 = 2 from rfl,
      Finset.sum_range_succ, Finset.sum_range_one, h, h']
    simp
  have h0 : IsWeightedHomogeneous (fun r : Fin 1 ↦ 2 ^ (r : ℕ)) (1 : MvPolynomial (Fin 1) F) 0 :=
    isWeightedHomogeneous_one F _
  have h2 : IsWeightedHomogeneous (fun r : Fin 1 ↦ 2 ^ (r : ℕ))
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) 1 :=
    isWeightedHomogeneous_X F _ 0
  have c0 : component 1 0 (1 + MvPolynomial.X 0) = 1 := by
    rw [map_add]
    exact (congrArg₂ (· + ·) h0.weightedHomogeneousComponent_same
      (h2.weightedHomogeneousComponent_ne 0 zero_ne_one)).trans (add_zero _)
  have c1 : component 1 1 (1 + MvPolynomial.X 0) = MvPolynomial.X 0 := by
    rw [map_add]
    exact (congrArg₂ (· + ·) (h0.weightedHomogeneousComponent_ne 1 one_ne_zero)
      h2.weightedHomogeneousComponent_same).trans (zero_add _)
  have c2 : component 1 2 (1 + MvPolynomial.X 0) = 0 := by
    rw [map_add]
    exact (congrArg₂ (· + ·) (h0.weightedHomogeneousComponent_ne 2 two_ne_zero)
      (h2.weightedHomogeneousComponent_ne 2 (by decide))).trans (add_zero _)
  rw [powPoly, h1, wreathPoly, show 1 * 2 ^ 1 + 1 = 3 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2, map_one, map_zero, rename_X, zero_mul,
    add_zero, one_mul]
  change (1 + V₁) ^ 2 + V₂ * (1 + V₁) ^ 1 = _
  linear_combination V₁ * (CharTwo.two_eq_zero : (2 : MvPolynomial (Fin 2) F) = 0)

section Reduction

variable (hk : 1 ≤ k)

/-- **The total class of the bundle for four points** has the image `1 + V₁² + V₂ + V₁ V₂` in
`𝔽₂[V₁, V₂]/(V₁^d, V₂^d)`. So the classes `D_{2,1}` and `D_{2,0}` have the images `V₁² + V₂` and
`V₁ V₂`. -/
theorem reduction_totalSW_four : reduction hk 2 (hasRank_bundle k 2).totalSW =
    Ideal.Quotient.mk _ (1 + V₁ ^ 2 + V₂ + V₁ * V₂) := by
  have h := reduction_totalSW_pow hk 2 1
  rwa [pow_one, powPoly_one_two] at h

/-- **The images of `D_{2,1}` and `D_{2,0}`**, the Stiefel–Whitney classes of degrees 2 and 3 of the
bundle for four points, are `V₁² + V₂` and `V₁ V₂`. -/
theorem reduction_sw_four :
    reduction hk 2 (cls 2 ((hasRank_bundle k 2).sw 2)) = Ideal.Quotient.mk _ (V₁ ^ 2 + V₂) ∧
      reduction hk 2 (cls 3 ((hasRank_bundle k 2).sw 3)) = Ideal.Quotient.mk _ (V₁ * V₂) := by
  have h (n : ℕ) := reduction_component hk 2 (reduction_totalSW_four hk) n
  have hp : 1 + V₁ ^ 2 + V₂ + V₁ * V₂ =
      twoMonomial 0 0 + twoMonomial 2 0 + twoMonomial 0 1 + twoMonomial 1 1 := by
    simp [twoMonomial]
  simp only [HasRank.totalSW_apply, hp, map_add, component_twoMonomial] at h
  refine ⟨(h 2).trans ?_, (h 3).trans ?_⟩ <;> simp [twoMonomial]

/-- The polynomial `∏_{i < a} (1 + V₁^{2^{i+1}} + V₂^{2^i} + (V₁ V₂)^{2^i})`. -/
def dualPoly (a : ℕ) : MvPolynomial (Fin 2) F :=
  ∏ i ∈ Finset.range a, (1 + V₁ ^ 2 ^ (i + 1) + V₂ ^ 2 ^ i + (V₁ * V₂) ^ 2 ^ i)

theorem pow_two_pow_sum (i : ℕ) : (1 + V₁ ^ 2 + V₂ + V₁ * V₂) ^ 2 ^ i =
    1 + V₁ ^ 2 ^ (i + 1) + V₂ ^ 2 ^ i + (V₁ * V₂) ^ 2 ^ i := by
  rw [add_pow_char_pow, add_pow_char_pow, add_pow_char_pow, one_pow, ← pow_mul, pow_succ']

/-- `∏_{i < a} p^{2^i} = p^{2^a - 1}`. -/
theorem dualPoly_eq (a : ℕ) :
    dualPoly a = (1 + V₁ ^ 2 + V₂ + V₁ * V₂) ^ (2 ^ a - 1) := by
  rw [dualPoly, Finset.prod_congr rfl fun i _ ↦ (pow_two_pow_sum i).symm,
    Finset.prod_pow_eq_pow_sum, Nat.geomSum_eq le_rfl, Nat.div_one]

/-- `(1 + V₁² + V₂ + V₁ V₂)^{2^a} = 1` modulo `(V₁^d, V₂^d)`, if `d ≤ 2^a`. -/
theorem mk_pow_two_pow {a : ℕ} (ha : k + 1 ≤ 2 ^ a) :
    (Ideal.Quotient.mk _ (1 + V₁ ^ 2 + V₂ + V₁ * V₂) :
      TruncatedPolynomialRing F (Fin 2) (k + 1)) ^ 2 ^ a = 1 := by
  have h (i : Fin 2) : (Ideal.Quotient.mk _ (MvPolynomial.X i) :
      TruncatedPolynomialRing F (Fin 2) (k + 1)) ^ 2 ^ a = 0 :=
    TruncatedPolynomialRing.gen_pow_of_le i ha
  rw [← map_pow, pow_two_pow_sum, map_add, map_add, map_add, map_one, map_pow, map_pow, map_pow,
    map_mul, mul_pow, h, h, pow_succ, pow_mul, h, zero_pow two_ne_zero, mul_zero, add_zero,
    add_zero, add_zero]

/-- **The total dual class of the bundle for four points.** If `d = k + 1 ≤ 2^a`, then its image in
`𝔽₂[V₁, V₂]/(V₁^d, V₂^d)` is `∏_{i < a} (1 + V₁^{2^{i+1}} + V₂^{2^i} + (V₁ V₂)^{2^i})`. -/
theorem reduction_bundlePow_four {a : ℕ} (ha : k + 1 ≤ 2 ^ a) :
    reduction hk 2 (bundlePow k 2 (-1)) = Ideal.Quotient.mk _ (dualPoly a) := by
  obtain ⟨s, hs, hs'⟩ : ∃ s, topDegree k 2 < 2 ^ s ∧ a ≤ s := by
    obtain ⟨s, hs⟩ : ∃ s, topDegree k 2 < 2 ^ s := ⟨_, Nat.lt_two_pow_self⟩
    exact ⟨max s a, hs.trans_le (Nat.pow_le_pow_right two_pos (le_max_left s a)), le_max_right s a⟩
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ s - 1 = 2 ^ a * c + (2 ^ a - 1) := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hs'
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ b = c + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos b).ne'
    have h := Nat.one_le_two_pow (n := a)
    exact ⟨c, by rw [pow_add, hc, Nat.mul_succ, Nat.add_sub_assoc h]⟩
  have hw := totalSW_pow_mem_stableSubalgebra hk 2 1
  rw [pow_one] at hw
  have hpow (N : ℕ) : reduction hk 2 ((hasRank_bundle k 2).totalSW ^ N) =
      reduction hk 2 (hasRank_bundle k 2).totalSW ^ N := by
    rw [← stableReduction_apply hk 2 ⟨_, hw⟩, ← map_pow, stableReduction_apply, Subalgebra.coe_pow]
  have h := bundlePow_neg_eq_pow (m := 2) (n := 1) hs Nat.one_le_two_pow
  rw [Nat.cast_one] at h
  rw [h, hpow, reduction_totalSW_four, hc, pow_add, pow_mul, mk_pow_two_pow ha, one_pow, one_mul,
    dualPoly_eq, map_pow]

end Reduction

/-! ### The dual classes over the space of configurations -/

section Dual

variable (hk : 1 ≤ k) {g : C(WreathTower k 2, UnorderedEuclidean (k + 1) 4)}

/-- The pullback `g^* w̄(ξ)` of the total dual Stiefel–Whitney class of `ξ = ξ_{ℝ^d,4}`, for
`d = k + 1`, along a map `g : WreathTower k 2 → F(ℝ^d, 4)/𝔖_4`: the sum of the classes `g^* w̄_j(ξ)`
for `j ≤ 3 k`. The cohomology of `WreathTower k 2` ends in the degree `3 k`. -/
def dualTotal (g : C(WreathTower k 2, UnorderedEuclidean (k + 1) 4)) : HRing (WreathTower k 2) :=
  ∑ j ∈ Finset.range (topDegree k 2 + 1),
    cls j (pull g R j ((hasRank_configurationBundle (k + 1) 4).dualSW j))

theorem dualTotal_eq (φ : FiberMap g (bundle k 2) (configurationBundle (k + 1) 4)) :
    dualTotal g = bundlePow k 2 (-1) := by
  have h (j : ℕ) : pull g R j ((hasRank_configurationBundle (k + 1) 4).dualSW j) =
      bundlePow k 2 (-1) j := by
    have hr : (bundle k 2).HasRank 4 := hasRank_bundle k 2
    have h1 := congrArg (PowerSeries.coeff j)
      (hr.dualSeries_fiberMap (hasRank_configurationBundle (k + 1) 4) φ)
    rw [PowerSeries.coeff_map, HasRank.coeff_dualSeries, HasRank.coeff_dualSeries,
      pullRing_cls] at h1
    exact (cls_injective j h1).trans (dualSW_bundle k 2 j)
  refine DFinsupp.ext fun n ↦ ?_
  rw [dualTotal, DFinsupp.finsetSum_apply]
  by_cases hn : n ≤ topDegree k 2
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
      fun j _ hj ↦ cls_apply_ne hj.symm _, cls_apply_same, h]
  · have := subsingleton_cohomology k 2 n (not_le.1 hn)
    exact Subsingleton.elim _ _

include hk in
/-- **The total dual class.** Let `d = k + 1 ≤ 2^a`. The pullback of `w̄(ξ_{ℝ^d,4})` to
`WreathTower k 2` has the image `∏_{i < a} (1 + V₁^{2^{i+1}} + V₂^{2^i} + (V₁ V₂)^{2^i})` in
`𝔽₂[V₁, V₂]/(V₁^d, V₂^d)`. -/
theorem reduction_dualTotal_four (φ : FiberMap g (bundle k 2) (configurationBundle (k + 1) 4))
    {a : ℕ} (ha : k + 1 ≤ 2 ^ a) :
    reduction hk 2 (dualTotal g) = Ideal.Quotient.mk _ (dualPoly a) := by
  rw [dualTotal_eq φ, reduction_bundlePow_four hk ha]

/-- The image of the dual class of degree `n` is the component of degree `n`. -/
theorem reduction_dualSW_four {p : MvPolynomial (Fin 2) F}
    (hp : reduction hk 2 (dualTotal g) = Ideal.Quotient.mk _ p) (n : ℕ) :
    reduction hk 2 (cls n (pull g R n ((hasRank_configurationBundle (k + 1) 4).dualSW n))) =
      Ideal.Quotient.mk _ (component 2 n p) := by
  have h : dualTotal g n = pull g R n ((hasRank_configurationBundle (k + 1) 4).dualSW n) := by
    rw [dualTotal, DFinsupp.finsetSum_apply]
    by_cases hn : n ≤ topDegree k 2
    · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
        fun j _ hj ↦ cls_apply_ne hj.symm _, cls_apply_same]
    · have := subsingleton_cohomology k 2 n (not_le.1 hn)
      exact Subsingleton.elim _ _
  rw [← h]
  exact reduction_component hk 2 hp n

/-! ### The cases `d = 3` and `d = 6` -/

/-- The image of the total dual class for `d = 3`. -/
def dualPolyThree : MvPolynomial (Fin 2) F :=
  1 + (V₁ ^ 2 + V₂) + V₁ * V₂ + V₂ ^ 2

/-- The image of the total dual class for `d = 6`. -/
def dualPolySix : MvPolynomial (Fin 2) F :=
  1 + (V₁ ^ 2 + V₂) + V₁ * V₂ + (V₁ ^ 4 + V₂ ^ 2) + (V₁ ^ 4 * V₂ + V₂ ^ 3) +
    (V₁ * V₂ ^ 3 + V₁ ^ 5 * V₂) + (V₁ ^ 2 * V₂ ^ 3 + V₁ ^ 4 * V₂ ^ 2 + V₂ ^ 4) + V₁ ^ 3 * V₂ ^ 3 +
    (V₁ ^ 2 * V₂ ^ 4 + V₂ ^ 5) + V₁ * V₂ ^ 5

theorem mk_dualPoly_two : (Ideal.Quotient.mk _ (dualPoly 2) :
    TruncatedPolynomialRing F (Fin 2) 3) = Ideal.Quotient.mk _ dualPolyThree := by
  have h (i : Fin 2) : (Ideal.Quotient.mk _ (MvPolynomial.X i) :
      TruncatedPolynomialRing F (Fin 2) 3) ^ 3 = 0 := TruncatedPolynomialRing.gen_pow i
  have h2 : (2 : TruncatedPolynomialRing F (Fin 2) 3) = 0 :=
    (map_ofNat (Ideal.Quotient.mk _) 2).symm.trans
      ((congrArg _ (CharTwo.two_eq_zero : (2 : MvPolynomial (Fin 2) F) = 0)).trans (map_zero _))
  have hx := h 0
  have hy := h 1
  rw [dualPoly, Finset.prod_range_succ, Finset.prod_range_one, dualPolyThree]
  simp only [map_add, map_mul, map_pow, map_one]
  generalize (Ideal.Quotient.mk _ V₁ : TruncatedPolynomialRing F (Fin 2) 3) = x at *
  generalize (Ideal.Quotient.mk _ V₂ : TruncatedPolynomialRing F (Fin 2) 3) = y at *
  linear_combination (y ^ 3 + x + x * y + x * y ^ 2 + x ^ 2 * y + x ^ 3) * hx +
    (1 + x + x ^ 2) * hy + x ^ 2 * y ^ 2 * h2

theorem mk_dualPoly_three : (Ideal.Quotient.mk _ (dualPoly 3) :
    TruncatedPolynomialRing F (Fin 2) 6) = Ideal.Quotient.mk _ dualPolySix := by
  have h (i : Fin 2) : (Ideal.Quotient.mk _ (MvPolynomial.X i) :
      TruncatedPolynomialRing F (Fin 2) 6) ^ 6 = 0 := TruncatedPolynomialRing.gen_pow i
  have h2 : (2 : TruncatedPolynomialRing F (Fin 2) 6) = 0 :=
    (map_ofNat (Ideal.Quotient.mk _) 2).symm.trans
      ((congrArg _ (CharTwo.two_eq_zero : (2 : MvPolynomial (Fin 2) F) = 0)).trans (map_zero _))
  have hx := h 0
  have hy := h 1
  rw [dualPoly, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, dualPolySix]
  simp only [map_add, map_mul, map_pow, map_one]
  generalize (Ideal.Quotient.mk _ V₁ : TruncatedPolynomialRing F (Fin 2) 6) = x at *
  generalize (Ideal.Quotient.mk _ V₂ : TruncatedPolynomialRing F (Fin 2) 6) = y at *
  linear_combination (1 + 2 * y ^ 4 + 2 * y ^ 6 + y ^ 7 + x * y ^ 7 + x ^ 2 + x ^ 2 * y +
    x ^ 2 * y ^ 2 + x ^ 2 * y ^ 3 + x ^ 2 * y ^ 4 + x ^ 2 * y ^ 5 + x ^ 2 * y ^ 6 + x ^ 3 * y +
    x ^ 3 * y ^ 3 + x ^ 3 * y ^ 5 + x ^ 4 + 2 * x ^ 4 * y ^ 2 + x ^ 4 * y ^ 3 + x ^ 4 * y ^ 4 +
    x ^ 5 * y ^ 3 + x ^ 6 + x ^ 6 * y + x ^ 6 * y ^ 2 + x ^ 7 * y + x ^ 8) * hx +
    (1 + y + x * y + 2 * x ^ 2 + x ^ 2 * y + x ^ 3 * y + 2 * x ^ 4 + x ^ 4 * y + x ^ 5 * y) * hy +
    (x ^ 2 * y ^ 2 + x ^ 4 * y ^ 4 + x ^ 4 * y ^ 5 + x ^ 5 * y ^ 5) * h2

/-- **The total dual class for `d = 3`**: the image of the pullback of `w̄(ξ_{ℝ³,4})` is
`1 + (V₁² + V₂) + V₁ V₂ + V₂²` in `𝔽₂[V₁, V₂]/(V₁³, V₂³)`. -/
theorem reduction_dualTotal_four_three {g : C(WreathTower 2 2, UnorderedEuclidean 3 4)}
    (φ : FiberMap g (bundle 2 2) (configurationBundle 3 4)) :
    reduction one_le_two 2 (dualTotal g) = Ideal.Quotient.mk _ dualPolyThree :=
  (reduction_dualTotal_four one_le_two φ (a := 2) (by decide)).trans mk_dualPoly_two

/-- **The total dual class for `d = 6`**: the image of the pullback of `w̄(ξ_{ℝ⁶,4})` in
`𝔽₂[V₁, V₂]/(V₁⁶, V₂⁶)` is the class of `dualPolySix`. -/
theorem reduction_dualTotal_four_six {g : C(WreathTower 5 2, UnorderedEuclidean 6 4)}
    (φ : FiberMap g (bundle 5 2) (configurationBundle 6 4)) :
    reduction (by decide) 2 (dualTotal g) = Ideal.Quotient.mk _ dualPolySix :=
  (reduction_dualTotal_four (by decide) φ (a := 3) (by decide)).trans mk_dualPoly_three

theorem dualPolyThree_eq : dualPolyThree = twoMonomial 0 0 + twoMonomial 2 0 + twoMonomial 0 1 +
    twoMonomial 1 1 + twoMonomial 0 2 := by
  simp only [dualPolyThree, twoMonomial]
  ring

theorem dualPolySix_eq : dualPolySix = twoMonomial 0 0 + twoMonomial 2 0 + twoMonomial 0 1 +
    twoMonomial 1 1 + twoMonomial 4 0 + twoMonomial 0 2 + twoMonomial 4 1 + twoMonomial 0 3 +
    twoMonomial 1 3 + twoMonomial 5 1 + twoMonomial 2 3 + twoMonomial 4 2 + twoMonomial 0 4 +
    twoMonomial 3 3 + twoMonomial 2 4 + twoMonomial 0 5 + twoMonomial 1 5 := by
  simp only [dualPolySix, twoMonomial]
  ring

/-- **The dual classes for `d = 3`.** The image of `w̄₄(ξ_{ℝ³,4})` is `V₂² ≠ 0`, and the image of
`w̄_n(ξ_{ℝ³,4})` is zero for `n > 4`. -/
theorem reduction_dualSW_four_three {g : C(WreathTower 2 2, UnorderedEuclidean 3 4)}
    (φ : FiberMap g (bundle 2 2) (configurationBundle 3 4)) :
    reduction one_le_two 2 (cls 4 (pull g R 4 ((hasRank_configurationBundle 3 4).dualSW 4))) =
        Ideal.Quotient.mk _ (V₂ ^ 2) ∧
      (Ideal.Quotient.mk _ (V₂ ^ 2) : TruncatedPolynomialRing F (Fin 2) 3) ≠ 0 ∧
      ∀ n, 4 < n → reduction one_le_two 2
        (cls n (pull g R n ((hasRank_configurationBundle 3 4).dualSW n))) = 0 := by
  have h := reduction_dualSW_four one_le_two (reduction_dualTotal_four_three φ)
  refine ⟨(h 4).trans (congrArg _ ?_), ?_, fun n hn ↦ (h n).trans ?_⟩
  · simp only [dualPolyThree_eq, map_add, component_twoMonomial]
    simp [twoMonomial]
  · refine mk_ne_zero_of_coeff (a := 0) (b := 2) (by decide) (by decide) ?_
    rw [show V₂ ^ 2 = twoMonomial 0 2 by simp [twoMonomial], coeff_twoMonomial]
    decide
  · have h0 : component 2 n dualPolyThree = 0 := by
      simp only [dualPolyThree_eq, map_add, component_twoMonomial]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    rw [h0, map_zero]

/-- **The dual classes for `d = 6`.** The images of `w̄₁₀(ξ_{ℝ⁶,4})` and `w̄₁₁(ξ_{ℝ⁶,4})` are
`V₁² V₂⁴ + V₂⁵ ≠ 0` and `V₁ V₂⁵ ≠ 0`, and the image of `w̄_n(ξ_{ℝ⁶,4})` is zero for `n > 11`. -/
theorem reduction_dualSW_four_six {g : C(WreathTower 5 2, UnorderedEuclidean 6 4)}
    (φ : FiberMap g (bundle 5 2) (configurationBundle 6 4)) :
    (reduction (by decide) 2 (cls 10 (pull g R 10 ((hasRank_configurationBundle 6 4).dualSW 10))) =
        Ideal.Quotient.mk _ (V₁ ^ 2 * V₂ ^ 4 + V₂ ^ 5) ∧
      (Ideal.Quotient.mk _ (V₁ ^ 2 * V₂ ^ 4 + V₂ ^ 5) :
        TruncatedPolynomialRing F (Fin 2) 6) ≠ 0) ∧
    (reduction (by decide) 2 (cls 11 (pull g R 11 ((hasRank_configurationBundle 6 4).dualSW 11))) =
        Ideal.Quotient.mk _ (V₁ * V₂ ^ 5) ∧
      (Ideal.Quotient.mk _ (V₁ * V₂ ^ 5) : TruncatedPolynomialRing F (Fin 2) 6) ≠ 0) ∧
    ∀ n, 11 < n → reduction (by decide) 2
      (cls n (pull g R n ((hasRank_configurationBundle 6 4).dualSW n))) = 0 := by
  have h := reduction_dualSW_four (by decide) (reduction_dualTotal_four_six φ)
  refine ⟨⟨(h 10).trans (congrArg _ ?_), ?_⟩, ⟨(h 11).trans (congrArg _ ?_), ?_⟩,
    fun n hn ↦ (h n).trans ?_⟩
  · simp only [dualPolySix_eq, map_add, component_twoMonomial]
    simp [twoMonomial]
  · refine mk_ne_zero_of_coeff (a := 0) (b := 5) (by decide) (by decide) ?_
    rw [show V₁ ^ 2 * V₂ ^ 4 + V₂ ^ 5 = twoMonomial 2 4 + twoMonomial 0 5 by simp [twoMonomial],
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_twoMonomial, coeff_twoMonomial]
    decide
  · simp only [dualPolySix_eq, map_add, component_twoMonomial]
    simp [twoMonomial]
  · refine mk_ne_zero_of_coeff (a := 1) (b := 5) (by decide) (by decide) ?_
    rw [show V₁ * V₂ ^ 5 = twoMonomial 1 5 by simp [twoMonomial], coeff_twoMonomial]
    decide
  · have h0 : component 2 n dualPolySix = 0 := by
      simp only [dualPolySix_eq, map_add, component_twoMonomial]
      repeat rw [ite_eq_right (by omega)]
      simp
    rw [h0, map_zero]

end Dual

end TopComb.Configuration
