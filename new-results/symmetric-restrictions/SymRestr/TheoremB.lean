module

public import SymRestr.AlternatingProducts
public import SymRestr.TheoremAUpper
public import SymRestr.TorusLower

/-!
# Two circles: Theorem B(i)

Let `2r₁, …, 2rₘ` be even degrees, `S = ∑ C(rᵢ + 2, 3)` and `A = ∑ C(rᵢ + 1, 2)`. The number
`n_{T²}(2r₁, …, 2rₘ)` is `2S + 3` if `A` is odd, and it is `2S + 3` or `2S + 4` if `A` is even.

* `SymRestr.card_weight_one_eq_zero`, `SymRestr.card_weight_zero_eq_zero`: the numbers of the
  weights on the two axes;
* `SymRestr.torusRank_two_even`, `SymRestr.torusRank_two_odd`, `SymRestr.choose_three_odd`: the
  ranks `8 C(r + 2, 3)` for degree `2r`, and `C(d + 3, 3) = 4 (C(r + 2, 2) + 2 C(r + 2, 3))` for
  odd `d = 2r + 1`;
* `SymRestr.exists_two_circles`: the criterion of `SymRestr/AlternatingProducts.lean` for fields of
  forms;
* `SymRestr.theorem_B_i_fields`: the upper bounds for continuous fields;
* `SymRestr.theorem_B_i_lower`: for `n ≤ 2S + 2` the tuples without a common `T²`-symmetric
  restriction form an open dense set;
* `SymRestr.theorem_B_i_odd`, `SymRestr.theorem_B_i_even`: the values and bounds of
  `n_{T²}(2r₁, …, 2rₘ)`; for `m` quartic forms, `m` odd, it is `8m + 3`
  (`SymRestr.theorem_B_i_quartics`).

Part (ii) is in `SymRestr/TheoremBOdd.lean`, part (iii) in `SymRestr/TheoremBQuadratic.lean`.
-/

@[expose] public section

noncomputable section

open Set Topology Module MvPolynomial

namespace SymRestr

/-! ### The weights for two planes -/

section Weights

variable {d : ℕ}

/-- The pair of exponents with `α₂` and `β₂` exchanged. Its weight is `(u, -v)`. -/
def swapSecond (m : ExpPair 2) : ExpPair 2 := m.equivMapDomain (Equiv.swap (.inl 1) (.inr 1))

@[simp] theorem swapSecond_inl_zero (m : ExpPair 2) : swapSecond m (.inl 0) = m (.inl 0) := rfl

@[simp] theorem swapSecond_inr_zero (m : ExpPair 2) : swapSecond m (.inr 0) = m (.inr 0) := rfl

@[simp] theorem swapSecond_inl_one (m : ExpPair 2) : swapSecond m (.inl 1) = m (.inr 1) := rfl

@[simp] theorem swapSecond_inr_one (m : ExpPair 2) : swapSecond m (.inr 1) = m (.inl 1) := rfl

theorem expPair_ext {m m' : ExpPair 2} (h1 : m (.inl 0) = m' (.inl 0))
    (h2 : m (.inl 1) = m' (.inl 1)) (h3 : m (.inr 0) = m' (.inr 0))
    (h4 : m (.inr 1) = m' (.inr 1)) : m = m' := by
  ext i
  rcases i with j | j <;> fin_cases j <;> assumption

theorem degree_expPair (m : ExpPair 2) :
    m.degree = m (.inl 0) + m (.inl 1) + (m (.inr 0) + m (.inr 1)) := by
  rw [degree_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]

theorem isPos_two_iff {w : Fin 2 → ℤ} : IsPos w ↔ 0 < w 0 ∨ w 0 = 0 ∧ 0 < w 1 := by
  constructor
  · rintro ⟨j, hj, h⟩
    fin_cases j
    · exact .inl hj
    · exact .inr ⟨h 0 (by decide), hj⟩
  · rintro (h | ⟨h0, h⟩)
    · exact ⟨0, h, fun i hi => absurd hi (by simp)⟩
    · refine ⟨1, h, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact h0

/-- The index with the weight `(u, -v)` if `u ≠ 0`, and the same index if `u = 0`. -/
def reflectIndex (l : WeightIndex 2 d) : WeightIndex 2 d :=
  ⟨if weight l.1 0 = 0 then l.1 else swapSecond l.1, by
    split_ifs with h
    · exact l.2
    · have h1 := l.2.1
      have h2 := isPos_two_iff.1 l.2.2
      refine ⟨?_, isPos_two_iff.2 ?_⟩
      · rw [degree_expPair] at h1 ⊢
        simp
        omega
      · simp only [weight, swapSecond_inl_zero, swapSecond_inr_zero] at h h2 ⊢
        omega⟩

theorem coe_reflectIndex {l : WeightIndex 2 d} (h : weight l.1 0 ≠ 0) :
    (reflectIndex l).1 = swapSecond l.1 :=
  ite_eq_right h

theorem reflectIndex_reflectIndex (l : WeightIndex 2 d) : reflectIndex (reflectIndex l) = l := by
  refine Subtype.ext ?_
  by_cases h : weight l.1 0 = 0
  · have h1 : (reflectIndex l).1 = l.1 := ite_eq_left h
    exact (ite_eq_left (by rwa [h1])).trans h1
  · have h1 := coe_reflectIndex h
    rw [coe_reflectIndex (by rwa [h1]), h1]
    exact expPair_ext rfl rfl rfl rfl

/-- The weights `(u, v)` and `(u, -v)` of the forms of degrees `d₁, …, dₘ` have the same
multiplicity. -/
def weightReflection {m : ℕ} (d : Fin m → ℕ) :
    WeightReflection fun l : Σ i, WeightIndex 2 (d i) => weight l.2.1 where
  map l := ⟨l.1, reflectIndex l.2⟩
  map_map l := by rw [reflectIndex_reflectIndex]
  weight_zero l h := by
    dsimp only
    rw [coe_reflectIndex h]
    rfl
  weight_one l h := by
    dsimp only
    rw [coe_reflectIndex h]
    simp [weight]

/-- The number of the weights `(u, 0)`, `u > 0`, for the forms of degree `2e + δ`, `δ ∈ {1, 2}`,
with multiplicity. -/
theorem card_weight_one_eq_zero {e δ : ℕ} (hδ : δ = 1 ∨ δ = 2) (hd : d = 2 * e + δ) :
    Fintype.card {l : WeightIndex 2 d // weight l.1 1 = 0} = (e + 2).choose 2 := by
  have h := ncard_degree_eq (ι := Fin 3) e
  rw [Fintype.card_fin, show 3 + e - 1 = e + 2 by omega, Nat.choose_symm_add] at h
  rw [← h, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  let F (a : {a : Fin 3 →₀ ℕ | a.degree = e}) : {l : WeightIndex 2 d // weight l.1 1 = 0} :=
    ⟨⟨Finsupp.equivFunOnFinite.symm (Sum.elim ![a.1 0 + 2 * a.1 2 + δ, a.1 1] ![a.1 0, a.1 1]), by
      have h1 : a.1.degree = e := a.2
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h1
      refine ⟨?_, isPos_two_iff.2 (.inl ?_)⟩
      · rw [degree_expPair]
        simp
        omega
      · simp [weight]
        omega⟩, by simp [weight]⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨fun a b hab => ?_, fun l => ?_⟩)).symm
  · have h1 := congrArg (fun l => l.1.1) hab
    have h2 := DFunLike.congr_fun h1 (.inl 0)
    have h3 := DFunLike.congr_fun h1 (.inl 1)
    have h4 := DFunLike.congr_fun h1 (.inr 0)
    simp [F] at h2 h3 h4
    refine Subtype.ext (Finsupp.ext fun i => ?_)
    fin_cases i
    · exact h4
    · exact h3
    · change a.1 2 = b.1 2
      omega
  · obtain ⟨⟨m, h1, h2⟩, h3⟩ := l
    rw [degree_expPair] at h1
    have h2 := isPos_two_iff.1 h2
    simp only [weight] at h2 h3
    refine ⟨⟨Finsupp.equivFunOnFinite.symm
      ![m (.inr 0), m (.inr 1), (m (.inl 0) - m (.inr 0) - δ) / 2], ?_⟩, ?_⟩
    · change Finsupp.degree _ = e
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
      simp
      omega
    · refine Subtype.ext (Subtype.ext (expPair_ext ?_ ?_ ?_ ?_)) <;> simp [F] <;> omega

/-- The number of the weights `(0, v)`, `v > 0`, for the forms of degree `2e + δ`, `δ ∈ {1, 2}`,
with multiplicity. -/
theorem card_weight_zero_eq_zero {e δ : ℕ} (hδ : δ = 1 ∨ δ = 2) (hd : d = 2 * e + δ) :
    Fintype.card {l : WeightIndex 2 d // weight l.1 0 = 0} = (e + 2).choose 2 := by
  have h := ncard_degree_eq (ι := Fin 3) e
  rw [Fintype.card_fin, show 3 + e - 1 = e + 2 by omega, Nat.choose_symm_add] at h
  rw [← h, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  let F (a : {a : Fin 3 →₀ ℕ | a.degree = e}) : {l : WeightIndex 2 d // weight l.1 0 = 0} :=
    ⟨⟨Finsupp.equivFunOnFinite.symm (Sum.elim ![a.1 1, a.1 0 + 2 * a.1 2 + δ] ![a.1 1, a.1 0]), by
      have h1 : a.1.degree = e := a.2
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h1
      refine ⟨?_, isPos_two_iff.2 (.inr ⟨?_, ?_⟩)⟩
      · rw [degree_expPair]
        simp
        omega
      · simp [weight]
      · simp [weight]
        omega⟩, by simp [weight]⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨fun a b hab => ?_, fun l => ?_⟩)).symm
  · have h1 := congrArg (fun l => l.1.1) hab
    have h2 := DFunLike.congr_fun h1 (.inl 1)
    have h3 := DFunLike.congr_fun h1 (.inl 0)
    have h4 := DFunLike.congr_fun h1 (.inr 1)
    simp [F] at h2 h3 h4
    refine Subtype.ext (Finsupp.ext fun i => ?_)
    fin_cases i
    · exact h4
    · exact h3
    · change a.1 2 = b.1 2
      omega
  · obtain ⟨⟨m, h1, h2⟩, h3⟩ := l
    rw [degree_expPair] at h1
    have h2 := isPos_two_iff.1 h2
    simp only [weight] at h2 h3
    refine ⟨⟨Finsupp.equivFunOnFinite.symm
      ![m (.inr 1), m (.inr 0), (m (.inl 1) - m (.inr 1) - δ) / 2], ?_⟩, ?_⟩
    · change Finsupp.degree _ = e
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
      simp
      omega
    · refine Subtype.ext (Subtype.ext (expPair_ext ?_ ?_ ?_ ?_)) <;> simp [F] <;> omega

end Weights

/-! ### Ranks -/

theorem six_mul_choose_three (n : ℕ) : 6 * (n + 2).choose 3 = (n + 2) * (n + 1) * n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  simp [Nat.descFactorial, Nat.factorial] at h
  rw [← h]
  ring

theorem two_mul_choose_two (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 2
  simp [Nat.descFactorial, Nat.factorial] at h
  rw [← h]
  ring

/-- `rk E_{2r} = 8 C(r + 2, 3)` for the torus `T²`. -/
theorem torusRank_two_even (r : ℕ) : torusRank (2 * r) 2 = 8 * (r + 2).choose 3 := by
  have h1 := six_mul_choose_three (2 * r + 1)
  have h2 := six_mul_choose_three r
  have h3 : (2 * 2 + 2 * r - 1).choose (2 * r) = (2 * r + 1 + 2).choose 3 := by
    rw [show 2 * 2 + 2 * r - 1 = 2 * r + 3 by omega, Nat.choose_symm_add]
  have h4 : (2 + 2 * r / 2 - 1).choose (2 * r / 2) = r + 1 := by
    rw [show 2 + 2 * r / 2 - 1 = r + 1 by omega, show 2 * r / 2 = r by omega,
      Nat.choose_symm_add, Nat.choose_one_right]
  rw [torusRank, ite_eq_left (even_two_mul r), h3, h4]
  have h5 : (2 * r + 1 + 2) * (2 * r + 1 + 1) * (2 * r + 1) =
      8 * ((r + 2) * (r + 1) * r) + 6 * (r + 1) := by ring
  omega

/-- `rk E_d = C(d + 3, 3)` for odd `d` and the torus `T²`. -/
theorem torusRank_two_odd {d : ℕ} (hd : Odd d) : torusRank d 2 = (d + 3).choose 3 := by
  rw [torusRank, ite_eq_right (Nat.not_even_iff_odd.2 hd), Nat.sub_zero,
    show 2 * 2 + d - 1 = d + 3 by omega, Nat.choose_symm_add]

/-- `C(d + 3, 3) = 4 (C(r + 2, 2) + 2 C(r + 2, 3))` for `d = 2r + 1`. -/
theorem choose_three_odd (r : ℕ) :
    (2 * r + 1 + 3).choose 3 = 4 * ((r + 2).choose 2 + 2 * (r + 2).choose 3) := by
  have h1 := six_mul_choose_three (2 * r + 2)
  have h2 := six_mul_choose_three r
  have h3 : 2 * (r + 2).choose 2 = (r + 1 + 1) * (r + 1) := two_mul_choose_two (r + 1)
  have h4 : (2 * r + 2 + 2) * (2 * r + 2 + 1) * (2 * r + 2) =
      12 * ((r + 1 + 1) * (r + 1)) + 8 * ((r + 2) * (r + 1) * r) := by ring
  rw [show 2 * r + 1 + 3 = 2 * r + 2 + 2 by ring]
  omega

/-! ### The upper bounds -/

section Upper

variable {n m : ℕ} {d : Fin m → ℕ}

theorem card_filter_sigma {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (p : (Σ i, β i) → Prop) [DecidablePred p] :
    ({l | p l} : Finset (Σ i, β i)).card = ∑ i, Fintype.card {l : β i // p ⟨i, l⟩} := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => by rw [Fintype.card_subtype, Finset.card_filter]

/-- The criterion for the torus `T²`: for forms of degree `dᵢ` let `Aᵢ` be the number of the weights
`(u, 0)`, which is also the number of the weights `(0, v)`, and let `4(Aᵢ + bᵢ)` be the rank. -/
theorem exists_two_circles {A b : Fin m → ℕ}
    (hA : ∀ i, Fintype.card {l : WeightIndex 2 (d i) // weight l.1 1 = 0} = A i)
    (hA' : ∀ i, Fintype.card {l : WeightIndex 2 (d i) // weight l.1 0 = 0} = A i)
    (hb : ∀ i, torusRank (d i) 2 = 4 * (A i + b i))
    (hn : Odd (∑ i, b i) ∧ ∑ i, A i + ∑ i, b i + 3 ≤ n ∨ ∑ i, A i + ∑ i, b i + 4 ≤ n)
    (o : Orientation ℝ (CSpace 2) (Fin (2 * 2)))
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) (2 * 2) (d i)) :
    FormField.HasCommonRestriction (torusGroup 2) (finrank_cspace 2) o P := by
  classical
  have hw (l : Σ i, WeightIndex 2 (d i)) : weight l.2.1 ≠ 0 := l.2.2.2.ne_zero
  have h1 : ({l : Σ i, WeightIndex 2 (d i) | weight l.2.1 1 = 0} : Finset _).card = ∑ i, A i :=
    (card_filter_sigma _).trans (Finset.sum_congr rfl fun i _ => hA i)
  have h2 : ({l : Σ i, WeightIndex 2 (d i) | weight l.2.1 0 = 0} : Finset _).card = ∑ i, A i :=
    (card_filter_sigma _).trans (Finset.sum_congr rfl fun i _ => hA' i)
  have h3 := card_weight_eq (weightReflection d) hw
  have h4 : 2 * Fintype.card (Σ i, WeightIndex 2 (d i)) = 4 * (∑ i, A i + ∑ i, b i) := by
    rw [Fintype.card_sigma, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [two_mul_card_weightIndex, hb]
  exact exists_torus_restriction
    (two_planes_not_mem (weightReflection d) hw h1 h2 (by omega) hn) o P

/-- An upper bound for fields gives one for forms. -/
theorem alwaysRestricts_of_fields {s : ℕ}
    (h : ∀ (o : Orientation ℝ (CSpace s) (Fin (2 * s)))
      (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) (2 * s) (d i)),
      FormField.HasCommonRestriction (torusGroup s) (finrank_cspace s) o P) :
    AlwaysRestricts (torusGroup s) d n := by
  intro P
  have : Nonempty (Orientation ℝ (CSpace s) (Fin (2 * s))) :=
    ⟨((finBasisOfFinrankEq ℝ (CSpace s) (finrank_cspace s))).orientation⟩
  obtain ⟨X, hX⟩ := h (Classical.arbitrary _) fun i => FormField.ofForm (P i) (2 * s)
  exact ⟨X, hX⟩

theorem card_axis_even (r : ℕ) :
    Fintype.card {l : WeightIndex 2 (2 * r) // weight l.1 1 = 0} = (r + 1).choose 2 ∧
      Fintype.card {l : WeightIndex 2 (2 * r) // weight l.1 0 = 0} = (r + 1).choose 2 := by
  cases r with
  | zero =>
    have h := two_mul_card_weightIndex 2 (2 * 0)
    rw [torusRank_two_even] at h
    have h0 : Fintype.card (WeightIndex 2 (2 * 0)) = 0 := by simpa using h
    have : IsEmpty (WeightIndex 2 (2 * 0)) := Fintype.card_eq_zero_iff.1 h0
    exact ⟨Fintype.card_eq_zero, Fintype.card_eq_zero⟩
  | succ r => exact ⟨card_weight_one_eq_zero (.inr rfl) (by ring),
      card_weight_zero_eq_zero (.inr rfl) (by ring)⟩

theorem choose_two_le_two_mul_choose_three (r : ℕ) :
    (r + 1).choose 2 ≤ 2 * (r + 2).choose 3 := by
  have h1 := two_mul_choose_two r
  have h2 := six_mul_choose_three r
  have h3 : (r + 2) * (r + 1) * r = r * ((r + 1) * r) + 2 * ((r + 1) * r) := by ring
  rcases r with _ | r
  · simp
  · have h4 : (r + 1) * ((r + 1 + 1) * (r + 1)) =
      r * ((r + 1 + 1) * (r + 1)) + (r + 1 + 1) * (r + 1) := by ring
    omega

/-- **Theorem B(i), upper bound.** Let `S = ∑ C(rᵢ + 2, 3)` and `A = ∑ C(rᵢ + 1, 2)`. If `A` is odd
and `n ≥ 2S + 3`, or if `n ≥ 2S + 4`, then any continuous fields of forms of the even degrees
`2r₁, …, 2rₘ` over the oriented 4-dimensional subspaces of `ℝⁿ` have a common `T²`-symmetric
restriction. -/
theorem theorem_B_i_fields {r : Fin m → ℕ}
    (hn : Odd (∑ i, (r i + 1).choose 2) ∧ 2 * ∑ i, (r i + 2).choose 3 + 3 ≤ n ∨
      2 * ∑ i, (r i + 2).choose 3 + 4 ≤ n)
    (o : Orientation ℝ (CSpace 2) (Fin (2 * 2)))
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) (2 * 2) (2 * r i)) :
    FormField.HasCommonRestriction (torusGroup 2) (finrank_cspace 2) o P := by
  have h (i : Fin m) := choose_two_le_two_mul_choose_three (r i)
  have hS : ∑ i, (r i + 1).choose 2 + ∑ i, (2 * (r i + 2).choose 3 - (r i + 1).choose 2) =
      2 * ∑ i, (r i + 2).choose 3 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by have := h i; omega
  refine exists_two_circles (b := fun i => 2 * (r i + 2).choose 3 - (r i + 1).choose 2)
    (fun i => (card_axis_even (r i)).1) (fun i => (card_axis_even (r i)).2)
    (fun i => ?_) ?_ o P
  · have := h i
    rw [torusRank_two_even]
    omega
  · rw [hS]
    refine hn.imp_left (.imp_left fun hA => ?_)
    rw [Nat.odd_iff] at hA ⊢
    omega

/-- **Theorem B(i), upper bound for forms.** -/
theorem theorem_B_i_upper {r : Fin m → ℕ}
    (hn : Odd (∑ i, (r i + 1).choose 2) ∧ 2 * ∑ i, (r i + 2).choose 3 + 3 ≤ n ∨
      2 * ∑ i, (r i + 2).choose 3 + 4 ≤ n) :
    AlwaysRestricts (torusGroup 2) (fun i => 2 * r i) n :=
  alwaysRestricts_of_fields fun o P => theorem_B_i_fields hn o P

/-- **Theorem B(i), lower bound.** Let `S = ∑ C(rᵢ + 2, 3)`. For `n ≤ 2S + 2` the tuples of forms of
the even degrees `2r₁, …, 2rₘ` on `ℝⁿ` without a common `T²`-symmetric restriction form an open
dense set. -/
theorem theorem_B_i_lower {r : Fin m → ℕ} (hn : n ≤ 2 * ∑ i, (r i + 2).choose 3 + 2) :
    IsOpen {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (2 * r i) |
        ¬HasCommonRestriction (torusGroup 2) P} ∧
      Dense {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (2 * r i) |
        ¬HasCommonRestriction (torusGroup 2) P} := by
  refine theorem_A_lower ?_
  simp only [torusRank_two_even]
  rw [← Finset.mul_sum]
  omega

theorem not_alwaysRestricts_of_dense {s : ℕ}
    (h : Dense {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) |
      ¬HasCommonRestriction (torusGroup s) P}) : ¬AlwaysRestricts (torusGroup s) d n := fun h' =>
  let ⟨P, hP⟩ := h.nonempty
  hP (h' P)

/-- **Theorem B(i).** Let `S = ∑ C(rᵢ + 2, 3)`, and let `A = ∑ C(rᵢ + 1, 2)` be odd. Then
`n_{T²}(2r₁, …, 2rₘ) = 2S + 3`. -/
theorem theorem_B_i_odd {r : Fin m → ℕ} (hA : Odd (∑ i, (r i + 1).choose 2)) :
    threshold (torusGroup 2) (fun i => 2 * r i) = 2 * ∑ i, (r i + 2).choose 3 + 3 := by
  have h := theorem_B_i_upper (r := r) (.inl ⟨hA, le_rfl⟩)
  exact le_antisymm (threshold_le h)
    (lt_threshold h (not_alwaysRestricts_of_dense (theorem_B_i_lower le_rfl).2))

/-- **Theorem B(i).** Let `S = ∑ C(rᵢ + 2, 3)`. Then
`2S + 3 ≤ n_{T²}(2r₁, …, 2rₘ) ≤ 2S + 4`. For odd `A` the value is given by `theorem_B_i_odd`; the
bounds are the statement for even `A`. -/
theorem theorem_B_i_even (r : Fin m → ℕ) :
    2 * ∑ i, (r i + 2).choose 3 + 3 ≤ threshold (torusGroup 2) (fun i => 2 * r i) ∧
      threshold (torusGroup 2) (fun i => 2 * r i) ≤ 2 * ∑ i, (r i + 2).choose 3 + 4 := by
  have h := theorem_B_i_upper (r := r) (.inr le_rfl)
  exact ⟨lt_threshold h (not_alwaysRestricts_of_dense (theorem_B_i_lower le_rfl).2),
    threshold_le h⟩

/-- For `m` quartic forms with `m` odd, `n_{T²}(4, …, 4) = 8m + 3`. -/
theorem theorem_B_i_quartics (hm : Odd m) :
    threshold (torusGroup 2) (fun _ : Fin m => 4) = 8 * m + 3 := by
  have h2 : (2 + 1).choose 2 = 3 := by decide
  have h3 : (2 + 2).choose 3 = 4 := by decide
  have h := theorem_B_i_odd (r := fun _ : Fin m => 2) (by
    simpa [h2] using hm.mul (by decide : Odd 3))
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h.trans (by ring)

/-- For one sextic form, `n_{T²}(6)` is `23` or `24`. -/
theorem theorem_B_i_sextic : 23 ≤ threshold (torusGroup 2) (fun _ : Fin 1 => 6) ∧
    threshold (torusGroup 2) (fun _ : Fin 1 => 6) ≤ 24 :=
  theorem_B_i_even fun _ : Fin 1 => 3

end Upper

end SymRestr
