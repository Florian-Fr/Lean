module

public import SymRestr.OneCircle
public import SymRestr.TheoremAUpper

/-!
# Weights of one circle on forms

The circle `{e^{tJ₀}}` of `ℂʳ` acts on the monomial `z^α z̄^β` with the weight `|α| - |β|`. So a
form is invariant under the circle if and only if its coefficients `c_{αβ}` with `|α| > |β|` vanish.

* `SymRestr.isInvariant_circle_iff_coeff`: the description of the invariant forms;
* `SymRestr.circleRank d r`: twice the number of the pairs `(α, β)` with `|α| + |β| = d` and
  `|α| > |β|`; it is the dimension of the forms of degree `d` modulo the invariant ones
  (`SymRestr.finrank_quotient_circle`);
* `SymRestr.exists_circle_restriction`: a criterion for common symmetric restrictions of continuous
  fields of forms for the circle, by a product of linear forms;
* `SymRestr.unitaryLie r`: a space of dimension `r²` of skew operators that commute with `J₀`, the
  Lie algebra of the unitary group `U(r)`;
* `SymRestr.isOpen_dense_no_circle`: if `∑ᵢ circleRank dᵢ r > r(2n - 3r - 1)`, then the tuples of
  forms on `ℝⁿ` without a common symmetric restriction for the circle form an open dense set.
-/

@[expose] public section

noncomputable section

open Set Topology Module MvPolynomial ComplexConjugate

namespace SymRestr

local notation "𝔬(" V ")" => skewAdjoint.submodule ℝ (V →L[ℝ] V)

variable {r d : ℕ}

/-! ### Weights -/

/-- The weight `|α| - |β|` of the pair `(α, β)` for the circle. -/
def totalWeight (m : ExpPair r) : ℤ := ∑ j, weight m j

theorem totalWeight_eq (m : ExpPair r) :
    totalWeight m = ∑ j, (m (.inl j) : ℤ) - ∑ j, (m (.inr j) : ℤ) := by
  simp [totalWeight, weight]

theorem totalWeight_swapPair (m : ExpPair r) : totalWeight (swapPair m) = -totalWeight m := by
  simp [totalWeight, weight_swapPair]

theorem coeffForm_comp_circleRotation (c : Circle) (m : ExpPair r) (Q : Form (CSpace r) d) :
    coeffForm m (Q.comp (circleRotation r c).toLinearIsometry.toContinuousLinearMap) =
      (c : ℂ) ^ totalWeight m * coeffForm m Q := by
  refine (coeffForm_comp_rotation (fun _ => c) m Q).trans ?_
  congr 1
  have h (t : Finset (Fin r)) : ∏ j ∈ t, (c : ℂ) ^ weight m j = (c : ℂ) ^ ∑ j ∈ t, weight m j := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons j t hj ih =>
      rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (Circle.coe_ne_zero c), ih]
  exact h Finset.univ

/-- A form is invariant under the circle if and only if its coefficients at the monomials `z^α z̄^β`
with `|α| > |β|` vanish. -/
theorem isInvariant_circle_iff_coeff {Q : Form (CSpace r) d} :
    IsInvariant (circleGroup r) Q ↔ ∀ m, m.degree = d → 0 < totalWeight m → coeffForm m Q = 0 := by
  have key (c : Circle) : (∀ z, Q (circleRotation r c z) = Q z) ↔
      Q.comp (circleRotation r c).toLinearIsometry.toContinuousLinearMap = Q :=
    ⟨fun h => Form.ext h, fun h z => congrArg (fun R : Form (CSpace r) d => R z) h⟩
  constructor
  · intro h m _ hm
    have h1 := coeffForm_comp_circleRotation (Circle.exp (Real.pi / totalWeight m)) m Q
    rw [(key _).1 (h _ ⟨_, rfl⟩), ← Circle.coe_zpow, ← Circle.exp_zsmul, zsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hm.ne'), Circle.coe_exp, Complex.exp_pi_mul_I] at h1
    linear_combination h1 / 2
  · rintro h _ ⟨c, rfl⟩
    refine (key c).2 (ext_coeffForm fun m => ?_)
    rw [coeffForm_comp_circleRotation]
    by_cases hd : m.degree = d
    · rcases lt_trichotomy (totalWeight m) 0 with hm | hm | hm
      · have h1 := h (swapPair m) (by rwa [degree_swapPair]) (by rw [totalWeight_swapPair]; omega)
        rw [coeffForm_swapPair, map_eq_zero] at h1
        rw [h1, mul_zero]
      · rw [hm, zpow_zero, one_mul]
      · rw [h m hd hm, mul_zero]
    · rw [coeffForm_eq_zero hd, mul_zero]

/-- The pairs `(α, β)` with `|α| + |β| = d` and `|α| > |β|`. -/
abbrev CircleIndex (r d : ℕ) : Type := {m : ExpPair r // m.degree = d ∧ 0 < totalWeight m}

instance : Finite (CircleIndex r d) :=
  have h : {m : ExpPair r | m.degree = d ∧ 0 < totalWeight m}.Finite :=
    (finite_degree_eq r d).subset fun _ h => h.1
  h.to_subtype

instance : Fintype (CircleIndex r d) := .ofFinite _

/-- The coefficients of a form at the pairs with `|α| > |β|`. -/
def circleWeightMap (r d : ℕ) : Form (CSpace r) d →ₗ[ℝ] (CircleIndex r d → ℂ) :=
  LinearMap.pi fun l => coeffForm l.1

theorem circleWeightMap_apply (Q : Form (CSpace r) d) (l : CircleIndex r d) :
    circleWeightMap r d Q l = coeffForm l.1 Q := rfl

theorem circleWeightMap_eq_zero_iff {Q : Form (CSpace r) d} :
    circleWeightMap r d Q = 0 ↔ IsInvariant (circleGroup r) Q := by
  rw [isInvariant_circle_iff_coeff]
  exact ⟨fun h m hd hm => congrFun h ⟨m, hd, hm⟩, fun h => funext fun l => h _ l.2.1 l.2.2⟩

theorem circleWeightMap_surjective : Function.Surjective (circleWeightMap r d) := by
  classical
  intro c
  let c' (m : ExpPair r) : ℂ := if h : m.degree = d ∧ 0 < totalWeight m then c ⟨m, h⟩ else
    if h : (swapPair m).degree = d ∧ 0 < totalWeight (swapPair m) then conj (c ⟨_, h⟩) else 0
  obtain ⟨Q, hQ⟩ := weightMap_surjective (s := r) (d := d) fun l => c' l.1
  refine ⟨Q, funext fun l => ?_⟩
  have h0 : weight l.1 ≠ 0 := fun h => by
    have := l.2.2
    rw [totalWeight, h] at this
    simp at this
  rw [circleWeightMap_apply]
  rcases isPos_or_neg h0 with h | h
  · have h1 := congrFun hQ ⟨l.1, l.2.1, h⟩
    rw [weightMap_apply] at h1
    rw [h1]
    simp only [c']
    rw [dite_eq_left l.2]
  · have h1 := congrFun hQ ⟨swapPair l.1, by rw [degree_swapPair]; exact l.2.1,
      by rwa [weight_swapPair]⟩
    rw [weightMap_apply] at h1
    have h2 : ¬((swapPair l.1).degree = d ∧ 0 < totalWeight (swapPair l.1)) := by
      rintro ⟨-, h⟩
      have := l.2.2
      rw [totalWeight_swapPair] at h
      omega
    simp only [c', swapPair_swapPair] at h1
    rw [dite_eq_right h2, dite_eq_left l.2, coeffForm_swapPair] at h1
    exact (starRingEnd ℂ).injective h1

/-- The dimension of the forms of degree `d` on `ℂʳ` modulo those which are invariant under the
circle: twice the number of the pairs `(α, β)` with `|α| + |β| = d` and `|α| > |β|`. -/
def circleRank (d r : ℕ) : ℕ := 2 * Fintype.card (CircleIndex r d)

theorem finrank_quotient_circle (r d : ℕ) :
    finrank ℝ (Form (CSpace r) d ⧸ invariantForms (circleGroup r) d) = circleRank d r := by
  have h1 : invariantForms (circleGroup r) d = LinearMap.ker (circleWeightMap r d) := by
    ext Q
    exact circleWeightMap_eq_zero_iff.symm
  rw [h1, ((circleWeightMap r d).quotKerEquivOfSurjective circleWeightMap_surjective).finrank_eq,
    finrank_pi_fintype, circleRank]
  simp [Complex.finrank_real_complex, mul_comm]

/-! ### The criterion for fields -/

/-- **The criterion for one circle.** Let `e_l`, `l ∈ ι`, be pairs of exponents and `i_l` indices of
forms such that all pairs `(α, β)` with `|α| + |β| = dᵢ` and `|α| > |β|` occur for every `i`. If the
product of the linear forms of the weights `α - β` of the `e_l` and of the polynomial
`∏ xᵢ ∏_{i<j} (xᵢ² - xⱼ²)` does not lie in the ideal `(x₁ⁿ, …, xᵣⁿ)`, then any continuous fields of
forms of degrees `d₁, …, dₘ` over the oriented `2r`-dimensional subspaces of `ℝⁿ` have a common
symmetric restriction for the circle. -/
theorem exists_circle_restriction {n m : ℕ} {d : Fin m → ℕ} {ι : Type*} [Fintype ι]
    (i : ι → Fin m) (e : ι → ExpPair r)
    (hcover : ∀ k (a : ExpPair r), a.degree = d k → 0 < totalWeight a → ∃ l, i l = k ∧ e l = a)
    (h : (∏ l, ∑ j, (weight (e l) j : ℚ) • X j) * stiefelProd r ℚ ∉
      Ideal.span (range fun j : Fin r => (X j : MvPolynomial (Fin r) ℚ) ^ n))
    (o : Orientation ℝ (CSpace r) (Fin (2 * r)))
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) (2 * r) (d i)) :
    FormField.HasCommonRestriction (circleGroup r) (finrank_cspace r) o P := by
  obtain ⟨X, hX⟩ := exists_coeffForm_eq_zero i e h o P
  refine ⟨X, fun k => isInvariant_circle_iff_coeff.2 fun a hd ha => ?_⟩
  obtain ⟨l, rfl, rfl⟩ := hcover k a hd ha
  exact hX l

/-- A polynomial outside `(x_jⁿ)` lies outside `(x_jᵖ)` for `p ≥ n`. -/
theorem not_mem_powIdeal_mono {σ R : Type*} [CommRing R] {n p : ℕ} (hnp : n ≤ p)
    {P : MvPolynomial σ R} (h : P ∉ powIdeal σ R n) : P ∉ powIdeal σ R p := by
  obtain ⟨a, ha, hP⟩ := (not_mem_powIdeal_iff n P).1 h
  exact (not_mem_powIdeal_iff p P).2 ⟨a, fun j => (ha j).trans_le hnp, hP⟩

/-! ### The Lie algebra of the unitary group -/

/-- The skew-Hermitian matrix with the entries `(b_{jk} - b_{kj}) + i (b_{jk} + b_{kj})`. -/
def skewEntry (B : Matrix (Fin r) (Fin r) ℝ) (j k : Fin r) : ℂ :=
  ⟨B j k - B k j, B j k + B k j⟩

theorem skewEntry_add (B C : Matrix (Fin r) (Fin r) ℝ) (j k : Fin r) :
    skewEntry (B + C) j k = skewEntry B j k + skewEntry C j k := by
  apply Complex.ext
  · simp [skewEntry]
    ring
  · simp [skewEntry]
    ring

theorem skewEntry_smul (c : ℝ) (B : Matrix (Fin r) (Fin r) ℝ) (j k : Fin r) :
    skewEntry (c • B) j k = c * skewEntry B j k := by
  apply Complex.ext
  · simp [skewEntry]
    ring
  · simp [skewEntry]
    ring

/-- The operators of the skew-Hermitian matrices, the Lie algebra of `U(r)`, parametrized by the
real matrices. -/
def unitaryLie (r : ℕ) : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] CSpace r →L[ℝ] CSpace r where
  toFun B := LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun j => ∑ k, skewEntry B j k * z k
      map_add' := fun z w => by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z => by ext j; simp [mul_left_comm, Finset.mul_sum] }
  map_add' B C := by
    ext z j
    change ∑ k, skewEntry (B + C) j k * z k =
      ∑ k, skewEntry B j k * z k + ∑ k, skewEntry C j k * z k
    simp only [skewEntry_add, add_mul, Finset.sum_add_distrib]
  map_smul' c B := by
    ext z j
    change ∑ k, skewEntry (c • B) j k * z k = c • ∑ k, skewEntry B j k * z k
    simp only [skewEntry_smul, mul_assoc, Finset.smul_sum, Complex.real_smul]

theorem unitaryLie_apply (B : Matrix (Fin r) (Fin r) ℝ) (z : CSpace r) (j : Fin r) :
    unitaryLie r B z j = ∑ k, skewEntry B j k * z k := rfl

theorem unitaryLie_injective : Function.Injective (unitaryLie r) := by
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun B h => ?_)
  ext j k
  have h1 := congrArg (fun A : CSpace r →L[ℝ] CSpace r => A (coordVec k 1) j) h
  have h2 : skewEntry B j k = 0 := by
    simpa [unitaryLie_apply, Pi.single_apply] using h1
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp only [skewEntry, Complex.zero_re, Complex.zero_im] at h3 h4
  rw [Matrix.zero_apply]
  linarith

theorem unitaryLie_mem_skew (B : Matrix (Fin r) (Fin r) ℝ) : unitaryLie r B ∈ 𝔬(CSpace r) := by
  change star _ = -_
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun z w => ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have h1 : ∀ j, inner ℝ ((-(unitaryLie r B)) z j) (w j) =
      ∑ k, -(w j * conj (skewEntry B j k * z k)).re := fun j => by
    change inner ℝ (-(unitaryLie r B z j)) (w j) = _
    rw [inner_neg_left, Complex.inner, unitaryLie_apply, map_sum, Finset.mul_sum, Complex.re_sum,
      Finset.sum_neg_distrib]
  have h2 : ∀ j, inner ℝ (z j) (unitaryLie r B w j) =
      ∑ k, (skewEntry B j k * w k * conj (z j)).re := fun j => by
    rw [Complex.inner, unitaryLie_apply, Finset.sum_mul, Complex.re_sum]
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [skewEntry]
  ring

theorem unitaryLie_circleRotation (B : Matrix (Fin r) (Fin r) ℝ) (c : Circle) (z : CSpace r) :
    unitaryLie r B (circleRotation r c z) = circleRotation r c (unitaryLie r B z) := by
  ext j
  rw [unitaryLie_apply, circleRotation_apply, unitaryLie_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [circleRotation_apply]
  ring

/-! ### The dimension count -/

/-- **The dimension count for one circle.** The number `r(2n - 3r - 1)` is the dimension of the
space of the pairs `(V, J)` in `ℝⁿ` with `dim V = 2r`. If `∑ᵢ circleRank dᵢ r` is larger, then the
tuples of forms of degrees `d₁, …, dₘ` on `ℝⁿ` without a common symmetric restriction for the circle
form an open dense set. -/
theorem isOpen_dense_no_circle {n m : ℕ} {d : Fin m → ℕ}
    (h : 2 * r * n < ∑ i, circleRank (d i) r + r * (3 * r + 1)) :
    IsOpen {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) |
        ¬HasCommonRestriction (circleGroup r) P} ∧
      Dense {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) |
        ¬HasCommonRestriction (circleGroup r) P} := by
  refine isOpen_dense_of_commute (circleGroup r) (𝔥 := LinearMap.range (unitaryLie r)) ?_ ?_ ?_
  · rintro _ ⟨B, rfl⟩
    exact unitaryLie_mem_skew B
  · rintro _ ⟨B, rfl⟩ _ ⟨c, rfl⟩ z
    exact unitaryLie_circleRotation B c z
  · simp only [finrank_quotient_circle]
    rw [LinearMap.finrank_range_of_inj unitaryLie_injective, finrank_cspace,
      finrank_euclideanSpace_fin, finrank_matrix, Fintype.card_fin, finrank_self, mul_one,
      show 2 * r * (2 * r + 1) / 2 = r * (2 * r + 1) by
        rw [mul_assoc]; exact Nat.mul_div_cancel_left _ two_pos]
    nlinarith

end SymRestr
