module

public import SymRestr.CircleWeights

/-!
# A quartic form and one circle: Proposition 4.2

* `SymRestr.proposition_4_2_fields`: for `n ≥ 10` and every continuous field of quartic forms over
  the oriented `4`-dimensional subspaces of `ℝⁿ` there are a subspace `V` and an orthogonal complex
  structure `J` on `V` with `P_V(e^{tJ} y) = P_V(y)`;
* `SymRestr.proposition_4_2_lower`: for `n ≤ 9` the quartic forms on `ℝⁿ` without such `V` and `J`
  form an open dense set;
* `SymRestr.introduction_b`: statement (b) of the introduction, every quartic form on `ℝⁿ` has such
  `V` and `J` if and only if `n ≥ 10`;
* `SymRestr.introduction_b_convex`: for `n ≤ 9` there are quartic forms `P` without such `V` and `J`
  arbitrarily close to `|y|⁴` for which `{P ≤ 1}` is a smooth strictly convex body.
-/

@[expose] public section

noncomputable section

open Set Topology Module MvPolynomial

namespace SymRestr

/-! ### The monomials of positive weight -/

/-- The exponents `(a, b, c, d)` with `a + b + c + d = 4` and `a + b > c + d`. -/
def quarticExp : Fin 13 → Fin 4 → ℕ :=
  ![![4, 0, 0, 0], ![3, 1, 0, 0], ![2, 2, 0, 0], ![1, 3, 0, 0], ![0, 4, 0, 0], ![3, 0, 1, 0],
    ![3, 0, 0, 1], ![2, 1, 1, 0], ![2, 1, 0, 1], ![1, 2, 1, 0], ![1, 2, 0, 1], ![0, 3, 1, 0],
    ![0, 3, 0, 1]]

/-- The exponents of the monomials `z₁^a z₂^b z̄₁^c z̄₂^d` of degree `4` with `a + b > c + d`. -/
def quarticPair (l : Fin 13) : ExpPair 2 := Finsupp.equivFunOnFinite.symm
  (Sum.elim ![quarticExp l 0, quarticExp l 1] ![quarticExp l 2, quarticExp l 3])

theorem quarticPair_injective : Function.Injective quarticPair := by
  have key : ∀ l l' : Fin 13, quarticExp l 0 = quarticExp l' 0 → quarticExp l 1 = quarticExp l' 1 →
      quarticExp l 2 = quarticExp l' 2 → quarticExp l 3 = quarticExp l' 3 → l = l' := by
    decide +kernel
  intro l l' h
  exact key l l' (DFunLike.congr_fun h (.inl 0)) (DFunLike.congr_fun h (.inl 1))
    (DFunLike.congr_fun h (.inr 0)) (DFunLike.congr_fun h (.inr 1))

theorem quarticPair_mem (l : Fin 13) :
    (quarticPair l).degree = 4 ∧ 0 < totalWeight (quarticPair l) := by
  have key : ∀ l : Fin 13, quarticExp l 0 + quarticExp l 1 + (quarticExp l 2 + quarticExp l 3) = 4 ∧
      quarticExp l 2 + quarticExp l 3 < quarticExp l 0 + quarticExp l 1 := by
    decide +kernel
  obtain ⟨h1, h2⟩ := key l
  rw [degree_eq_sum, totalWeight_eq]
  simp only [Fin.sum_univ_two]
  exact ⟨h1, by
    change (0 : ℤ) < ((quarticExp l 0 : ℕ) + (quarticExp l 1 : ℕ)) -
      ((quarticExp l 2 : ℕ) + (quarticExp l 3 : ℕ))
    omega⟩

/-- These are all exponents of degree `4` with positive weight for the circle. -/
theorem exists_quarticPair {a : ExpPair 2} (h : a.degree = 4) (hpos : 0 < totalWeight a) :
    ∃ l, quarticPair l = a := by
  have key' : ∀ x y z w : Fin 5, (x : ℕ) + y + (z + w) = 4 ∧ (z : ℕ) + w < x + y →
      ∃ l : Fin 13, quarticExp l = ![(x : ℕ), y, z, w] := by
    decide +kernel
  have key (x y z w : Fin 5) (h1 : (x : ℕ) + y + (z + w) = 4) (h2 : (z : ℕ) + w < x + y) :
      ∃ l, quarticExp l 0 = x ∧ quarticExp l 1 = y ∧ quarticExp l 2 = z ∧ quarticExp l 3 = w := by
    obtain ⟨l, hl⟩ := key' x y z w ⟨h1, h2⟩
    exact ⟨l, by rw [hl]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [degree_eq_sum] at h
  rw [totalWeight_eq] at hpos
  simp only [Fin.sum_univ_two] at h hpos
  obtain ⟨l, h1, h2, h3, h4⟩ := key ⟨a (.inl 0), by omega⟩ ⟨a (.inl 1), by omega⟩
    ⟨a (.inr 0), by omega⟩ ⟨a (.inr 1), by omega⟩ h (by dsimp only; omega)
  refine ⟨l, Finsupp.ext fun i => ?_⟩
  rcases i with i | i <;> fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- The rank for one quartic form and the circle of `ℂ²` is `26`. -/
theorem circleRank_four_two : circleRank 4 2 = 26 := by
  have h : Function.Bijective fun l : Fin 13 =>
      (⟨quarticPair l, quarticPair_mem l⟩ : CircleIndex 2 4) :=
    ⟨fun _ _ h => quarticPair_injective (congrArg Subtype.val h), fun a =>
      let ⟨l, hl⟩ := exists_quarticPair a.2.1 a.2.2
      ⟨l, Subtype.ext hl⟩⟩
  rw [circleRank, ← Fintype.card_of_bijective h, Fintype.card_fin]

/-! ### The product of the weights -/

/-- The product of the linear forms of the `13` weights is `512 F₀(x, y)` up to sign. -/
theorem prod_quarticPair :
    ∏ l, ∑ j, (weight (quarticPair l) j : ℚ) • (X j : MvPolynomial (Fin 2) ℚ) =
      512 * (X 0 ^ 3 * X 1 ^ 3 * (X 0 + X 1) ^ 3 * (9 * X 0 ^ 2 - X 1 ^ 2) *
        (9 * X 1 ^ 2 - X 0 ^ 2)) := by
  have h (l : Fin 13) : ∑ j, (weight (quarticPair l) j : ℚ) • (X j : MvPolynomial (Fin 2) ℚ) =
      C ((quarticExp l 0 : ℚ) - quarticExp l 2) * X 0 +
        C ((quarticExp l 1 : ℚ) - quarticExp l 3) * X 1 := by
    rw [Fin.sum_univ_two, smul_eq_C_mul, smul_eq_C_mul]
    simp [weight, quarticPair]
  have h2 : (C 2 : MvPolynomial (Fin 2) ℚ) = 2 := map_ofNat C 2
  have h3 : (C 3 : MvPolynomial (Fin 2) ℚ) = 3 := map_ofNat C 3
  have h4 : (C 4 : MvPolynomial (Fin 2) ℚ) = 4 := map_ofNat C 4
  simp only [h, Fin.prod_univ_succ, Fin.prod_univ_zero, quarticExp]
  simp [h2, h3, h4]
  ring

/-- The product of the linear forms of the `13` weights, with the factor of the Stiefel manifold, is
not in the ideal `(x¹⁰, y¹⁰)`. -/
theorem quartic_not_mem :
    (∏ l, ∑ j, (weight (quarticPair l) j : ℚ) • X j) * stiefelProd 2 ℚ ∉
      powIdeal (Fin 2) ℚ 10 := by
  refine left_not_mem_of_mul_not_mem (Q := X 0) ?_
  have h1 : stiefelProd 2 ℚ = X 0 * X 1 * (X 0 ^ 2 - X 1 ^ 2) := by
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [stiefelProd, Fin.prod_univ_two, Fin.prod_univ_two, h0, h1, Finset.prod_singleton,
      Finset.prod_empty, mul_one]
  let T (c : ℚ) (i j : ℕ) : MvPolynomial (Fin 2) ℚ := C c * (X 0 ^ i * X 1 ^ j)
  have h2 : (∏ l, ∑ j, (weight (quarticPair l) j : ℚ) • X j) * stiefelProd 2 ℚ * X 0 =
      T (-4608) 14 4 + T (-13824) 13 5 + T 32768 12 6 + T 135168 11 7 + T 93184 10 8 +
        T (-93184) 9 9 + T (-135168) 8 10 + T (-32768) 7 11 + T 13824 6 12 + T 4608 5 13 := by
    rw [prod_quarticPair, h1]
    simp only [T, map_neg, map_ofNat]
    ring
  let e (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i, j]
  have hT (c : ℚ) (i j : ℕ) : T c i j = monomial (e i j) c := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
    rfl
  have he (i j : ℕ) : e i j = e 9 9 ↔ i = 9 ∧ j = 9 :=
    ⟨fun h => ⟨DFunLike.congr_fun h 0, DFunLike.congr_fun h 1⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [h2, not_mem_powIdeal_iff]
  refine ⟨e 9 9, fun j => by fin_cases j <;> decide, ?_⟩
  simp only [hT, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, he]
  norm_num

/-! ### Proposition 4.2 -/

/-- **Proposition 4.2, isometries.** Let `n ≥ 10`. Every continuous field of quartic forms over the
oriented `4`-dimensional subspaces of `ℝⁿ` has a symmetric restriction for the circle of `ℂ²`, for
each orientation of `ℂ²`. -/
theorem quartic_circle_fields {n : ℕ} (hn : 10 ≤ n) (o : Orientation ℝ (CSpace 2) (Fin (2 * 2)))
    (P : Fin 1 → FormField (EuclideanSpace ℝ (Fin n)) (2 * 2) 4) :
    FormField.HasCommonRestriction (circleGroup 2) (finrank_cspace 2) o P := by
  refine exists_circle_restriction (fun _ => 0) quarticPair (fun k a ha hpos => ?_)
    (not_mem_powIdeal_mono hn quartic_not_mem) o P
  obtain ⟨l, hl⟩ := exists_quarticPair ha hpos
  exact ⟨l, Subsingleton.elim _ _, hl⟩

/-- **Proposition 4.2, upper bound.** Let `n ≥ 10`. For every continuous field of quartic forms over
the oriented `4`-dimensional subspaces of `ℝⁿ` there are a subspace `V` and an orthogonal complex
structure `J` on `V` with `P_V(e^{tJ} y) = P_V(y)` for all `y ∈ V` and `t ∈ ℝ`. -/
theorem proposition_4_2_fields {n : ℕ} (hn : 10 ≤ n)
    (P : FormField (EuclideanSpace ℝ (Fin n)) 4 4) :
    ∃ (V : OrientedSubspace (EuclideanSpace ℝ (Fin n)) 4) (J : V.space →L[ℝ] V.space),
      IsOrthogonalComplexStructure J ∧
        ∀ (y : V.space) (t : ℝ), P.form V (expCircle J t y) = P.form V y := by
  obtain ⟨V, J, hJ, h⟩ := (quartic_circle_fields hn
    (finBasisOfFinrankEq ℝ (CSpace 2) (finrank_cspace 2)).orientation
      fun _ => P).exists_complexStructure
  exact ⟨V, J, hJ, fun y t => h 0 t y⟩

theorem hasCommonRestriction_quartic_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : Form E 4} :
    HasCommonRestriction (circleGroup 2) (fun _ : Fin 1 => P) ↔
      ∃ (V : Submodule ℝ E) (J : V →L[ℝ] V), finrank ℝ V = 4 ∧ IsOrthogonalComplexStructure J ∧
        ∀ (y : V) (t : ℝ), P (expCircle J t y : V) = P y := by
  rw [hasCommonRestriction_circle_iff]
  refine exists_congr fun V => exists_congr fun J => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  exact ⟨fun h y t => h 0 t y, fun h _ t y => h y t⟩

/-- **Proposition 4.2, lower bound.** For `n ≤ 9`, the quartic forms `P` on `ℝⁿ` without a
`4`-dimensional subspace `V` and an orthogonal complex structure `J` on `V` such that
`P(e^{tJ} y) = P(y)` for all `y ∈ V` and `t ∈ ℝ` form an open dense set. -/
theorem proposition_4_2_lower {n : ℕ} (hn : n ≤ 9) :
    IsOpen {P : Form (EuclideanSpace ℝ (Fin n)) 4 |
        ¬∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : V →L[ℝ] V), finrank ℝ V = 4 ∧
          IsOrthogonalComplexStructure J ∧ ∀ (y : V) (t : ℝ), P (expCircle J t y : V) = P y} ∧
      Dense {P : Form (EuclideanSpace ℝ (Fin n)) 4 |
        ¬∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : V →L[ℝ] V), finrank ℝ V = 4 ∧
          IsOrthogonalComplexStructure J ∧ ∀ (y : V) (t : ℝ), P (expCircle J t y : V) = P y} := by
  have h := isOpen_dense_no_circle (r := 2) (n := n) (d := fun _ : Fin 1 => 4) (by
    rw [Fin.sum_univ_one, circleRank_four_two]
    omega)
  simp only [← hasCommonRestriction_quartic_iff]
  let φ := Homeomorph.funUnique (Fin 1) (Form (EuclideanSpace ℝ (Fin n)) 4)
  exact ⟨h.1.preimage φ.symm.continuous, h.2.preimage φ.symm.isOpenMap⟩

/-- **Statement (b) of the introduction.** Every quartic form `P` on `ℝⁿ` has a `4`-dimensional
subspace `V` with an orthogonal complex structure `J` such that `P(e^{tJ} y) = P(y)` for all `y ∈ V`
and `t ∈ ℝ`, if and only if `n ≥ 10`. -/
theorem introduction_b {n : ℕ} :
    (∀ P : Form (EuclideanSpace ℝ (Fin n)) 4,
      ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : V →L[ℝ] V), finrank ℝ V = 4 ∧
        IsOrthogonalComplexStructure J ∧ ∀ (y : V) (t : ℝ), P (expCircle J t y : V) = P y) ↔
      10 ≤ n := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨P, hP⟩ := (proposition_4_2_lower (n := n) (by omega)).2.nonempty
    exact hP (h P)
  · intro hn P
    rw [← hasCommonRestriction_quartic_iff]
    obtain ⟨X, hX⟩ := quartic_circle_fields hn
      (finBasisOfFinrankEq ℝ (CSpace 2) (finrank_cspace 2)).orientation
      fun _ => FormField.ofForm P (2 * 2)
    exact ⟨X, hX⟩

/-- The least dimension for one quartic form and the circle of `ℂ²` is `10`. -/
theorem threshold_circle_quartic : threshold (circleGroup 2) (fun _ : Fin 1 => 4) = 10 := by
  have h (n : ℕ) : AlwaysRestricts (circleGroup 2) (fun _ : Fin 1 => 4) n ↔ 10 ≤ n := by
    rw [← introduction_b]
    constructor
    · exact fun h P => hasCommonRestriction_quartic_iff.1 (h fun _ => P)
    · intro h P
      have hP : P = fun _ => P 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hP]
      exact hasCommonRestriction_quartic_iff.2 (h (P 0))
  exact le_antisymm (threshold_le ((h 10).2 le_rfl))
    ((h _).1 ((alwaysRestricts_iff ((h 10).2 le_rfl)).2 le_rfl))

/-- **Statement (b) of the introduction, convex bodies.** For `n ≤ 9`, every neighborhood of the
form `|y|⁴` on `ℝⁿ` contains a quartic form `P` for which `{P ≤ 1}` is a smooth strictly convex body
and which has no `4`-dimensional subspace `V` with an orthogonal complex structure `J` such that
`P(e^{tJ} y) = P(y)` for all `y ∈ V` and `t ∈ ℝ`. -/
theorem introduction_b_convex {n : ℕ} (hn : n ≤ 9) {N : Set (Form (EuclideanSpace ℝ (Fin n)) 4)}
    (hN : N ∈ 𝓝 (roundForm (EuclideanSpace ℝ (Fin n)) 2)) :
    ∃ P ∈ N, IsSmoothConvexBody P ∧
      ¬∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : V →L[ℝ] V), finrank ℝ V = 4 ∧
        IsOrthogonalComplexStructure J ∧ ∀ (y : V) (t : ℝ), P (expCircle J t y : V) = P y := by
  have h : ∀ᶠ P in 𝓝 (roundForm (EuclideanSpace ℝ (Fin n)) 2), P ∈ N ∧ IsSmoothConvexBody P :=
    .and hN (eventually_isSmoothConvexBody two_ne_zero)
  obtain ⟨P, hP, hPD⟩ := mem_closure_iff_nhds.1 ((proposition_4_2_lower hn).2 _) _ h
  exact ⟨P, hP.1, hP.2, hPD⟩

end SymRestr
