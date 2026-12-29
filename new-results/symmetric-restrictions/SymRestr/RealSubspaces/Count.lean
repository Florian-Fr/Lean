module

public import SymRestr.RealSubspaces.PlanePairs
public import SymRestr.RealSubspaces.Generic
public import SymRestr.TheoremDExamples

/-!
# The number `N_ℝ(d₁, …, dₘ)` as a signed number of subspaces

Let `d₁, …, dₘ` be odd and `n = τ + 4`, where `τ` is `SymRestr.tau d`. The number `N_ℝ(d₁, …, dₘ)`
of Theorem D of the manuscript is defined in `SymRestr.realCountCoeff` by coefficients of a
polynomial. Here we show that it is the absolute value of the signed number of the subspaces
`V ⊆ ℝⁿ` of dimension 4 on which real forms `f₁, …, fₘ` of the degrees `d₁, …, dₘ` vanish, if all
these subspaces are nondegenerate. This holds for an open dense set of tuples of forms.

* `SymRestr.subspaceSign_eq_frameSign`: the local sign of a subspace does not depend on the frame;
* `SymRestr.signed_count_subspaces`: there are finitely many such subspaces, and the sum of the
  local signs is `ε N_ℝ(d)`, where the sign `ε` does not depend on the forms;
* `SymRestr.abs_signed_count_subspaces`: the absolute value of the sum is `N_ℝ(d)`;
* `SymRestr.realCountCoeff_le_ncard`: there are at least `N_ℝ(d)` such subspaces;
* `SymRestr.isOpen_dense_nondegenerate_subspaces`: the assumption holds for an open dense set of
  tuples of forms;
* `SymRestr.isOpen_dense_subspaces`: finitely many, and at least `N_ℝ(d)`, subspaces for an open
  dense set of tuples of forms;
* `SymRestr.isOpen_dense_cubic_one`, `SymRestr.isOpen_dense_cubic_two`,
  `SymRestr.isOpen_dense_cubic_three`: at least 189, 37017 and 7439445 projective subspaces of
  dimension 3 on the intersection of 1, 2 and 3 generic real cubic hypersurfaces.

For the proof we choose `p, q ∈ ℝⁿ` such that every zero subspace `V` meets the orthogonal
complement of `p` and `q` in a plane, and we count the zeros of the equations
`SymRestr.planeEquation p q`. Every `V` gives four zeros up to rotations, all with the same sign.
-/

@[expose] public section

noncomputable section

open Set Topology Module MvPolynomial

namespace SymRestr

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

variable {n m : ℕ} {d : Fin m → ℕ}

/-! ### The numbers of the weights -/

theorem card_weights_two (hd : ∀ i, Odd (d i)) :
    Fintype.card (Σ i, WeightIndex 2 (d i)) = 2 * tau d := by
  have h : Fintype.card (Σ i, WeightIndex 2 (d i)) = ∑ i, 2 * (axisCount (d i) + degG (d i)) := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ => card_weightIndex_two_odd (hd i)
  rw [h, ← Finset.mul_sum, tau_eq_sum hd, Finset.sum_add_distrib]

theorem hasFrameSign_two (hd : ∀ i, Odd (d i)) : HasFrameSign d 2 (tau d) := by
  classical
  refine ⟨hd, 1, by decide, ?_⟩
  have h1 : (lastPairs d (1 : Fin 2)).card =
      ∑ i, Fintype.card {l : WeightIndex 2 (d i) // weight l.1 0 = 0} := by
    rw [← card_filter_sigma fun l : Σ i, WeightIndex 2 (d i) => weight l.2.1 0 = 0]
    congr 1
    ext l
    simp only [lastPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => h 0 (by decide), fun h j hj => ?_⟩
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    · exact h
    · exact absurd rfl hj
  choose r hr using hd
  have h2 : 4 * tau d = 4 * ∑ i, ((r i + 2).choose 2 + 2 * (r i + 2).choose 3) := by
    rw [four_mul_tau fun i => ⟨r i, hr i⟩, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hr i, choose_three_odd]
  have h3 : (lastPairs d (1 : Fin 2)).card = ∑ i, (r i + 2).choose 2 := by
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => card_weight_zero_eq_zero (.inl rfl) (hr i)
  rw [h3, Nat.eq_of_mul_eq_mul_left (by norm_num) h2, ← Finset.sum_add_distrib]
  exact Finset.even_sum _ fun i _ => ⟨(r i + 2).choose 2 + (r i + 2).choose 3, by ring⟩

/-- **Independence of the frame.** For odd degrees and `n = τ + 4` the local sign of a subspace `V`
of dimension 4 can be computed with every orthonormal frame of `ℝⁿ` whose first four vectors span
`V`. If `V` is a nondegenerate zero subspace, the sign is `1` or `-1`. -/
theorem subspaceSign_eq_frameSign (hd : ∀ i, Odd (d i))
    (Φ : (∀ i, Form (EuclideanSpace ℝ (Fin 4)) (d i)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin (tau d))))
    (f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i))
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {Y : EuclideanSpace ℝ (Fin (tau d)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : IsAdaptedFrame V X Y) :
    subspaceSign Φ f V = frameSign Φ f X.toContinuousLinearMap Y.toContinuousLinearMap ∧
      ((∀ i, ∀ y ∈ V, f i y = 0) → IsNondegenerateOn (𝕜 := ℝ) (formMap f) V →
        subspaceSign Φ f V = 1 ∨ subspaceSign Φ f V = -1) := by
  have h1 := subspaceSign_eq (by simpa using hasFrameSign_two hd) (by simp) Φ f h
  refine ⟨h1, fun h0 hV => ?_⟩
  rw [h1]
  exact frameSign_eq_one_or_neg_one Φ ((isNondegenerateOn_iff_bijective Φ h0 h).1 hV)

/-! ### The coefficient -/

/-- The difference of coefficients whose absolute value is `N_ℝ(d)`. -/
def signedCountCoeff (d : Fin m → ℕ) : ℚ :=
  (X 0 ^ 2 * eulerProductTwo d).coeff (Finsupp.single 0 (tau d + 2) + Finsupp.single 1 (tau d)) -
    (X 0 ^ 2 * eulerProductTwo d).coeff (Finsupp.single 0 (tau d) + Finsupp.single 1 (tau d + 2))

theorem abs_signedCountCoeff (d : Fin m → ℕ) : |signedCountCoeff d| = realCountCoeff d := rfl

theorem prod_planeWeight : (∏ q, ∑ j, (planeWeight q j : ℚ) • X j : MvPolynomial (Fin 2) ℚ) =
    4 * (X 0 ^ 2 * (X 0 * X 1 ^ 3) - X 0 ^ 2 * (X 0 ^ 3 * X 1)) := by
  simp only [Fintype.prod_sum_type, Fin.prod_univ_three, Fin.sum_univ_two, planeWeight,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, smul_eq_C_mul]
  norm_num [C_neg]
  have h : (C 2 : MvPolynomial (Fin 2) ℚ) = 2 := map_ofNat C 2
  rw [h]
  ring

theorem coeff_eulerProduct (d : Fin m → ℕ) {μ : Fin 2 →₀ ℕ} (hμ : ∀ j, μ j = tau d + 3) :
    (eulerProductTwo d * ∏ q, ∑ j, (planeWeight q j : ℚ) • X j).coeff μ =
      4 * signedCountCoeff d := by
  have h1 : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℚ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 3) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]
  have h2 : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℚ) =
      monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]
  have e1 : μ = Finsupp.single 0 (tau d + 2) + Finsupp.single 1 (tau d) +
      (Finsupp.single 0 1 + Finsupp.single 1 3) :=
    Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [hμ], by simp [hμ]⟩)
  have e2 : μ = Finsupp.single 0 (tau d) + Finsupp.single 1 (tau d + 2) +
      (Finsupp.single 0 3 + Finsupp.single 1 1) :=
    Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [hμ], by simp [hμ]⟩)
  have h3 : eulerProductTwo d * ∏ q, ∑ j, (planeWeight q j : ℚ) • X j =
      C 4 * (X 0 ^ 2 * eulerProductTwo d * (X 0 * X 1 ^ 3) -
        X 0 ^ 2 * eulerProductTwo d * (X 0 ^ 3 * X 1)) := by
    have h : (C 4 : MvPolynomial (Fin 2) ℚ) = 4 := map_ofNat C 4
    rw [prod_planeWeight, h]
    ring
  rw [h3, coeff_C_mul, coeff_sub, h1, h2, signedCountCoeff]
  congr 2
  · rw [e1, coeff_mul_monomial, mul_one]
  · rw [e2, coeff_mul_monomial, mul_one]

/-! ### The signed count -/

/-- **`N_ℝ(d₁, …, dₘ)` as a signed count.** Let `d₁, …, dₘ` be odd and `n = τ + 4`. There is a sign
`ε`, which depends only on the degrees and on the isomorphism `Φ` of the coordinate spaces, such
that the following holds for all forms `f₁, …, fₘ` of the degrees `d₁, …, dₘ` on `ℝⁿ`. If all
subspaces `V` of dimension 4 on which the forms vanish are nondegenerate, there are finitely many
such subspaces, and the sum of their local signs is `ε N_ℝ(d₁, …, dₘ)`, where `N_ℝ` is the number of
Theorem D of the manuscript. -/
theorem signed_count_subspaces (hd : ∀ i, Odd (d i)) (hn : n = tau d + 4)
    (Φ : (∀ i, Form (EuclideanSpace ℝ (Fin 4)) (d i)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin (tau d)))) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i),
      (∀ V ∈ realZeroSubspaces 4 f, IsNondegenerateOn (𝕜 := ℝ) (formMap f) V) →
        ∃ hfin : (realZeroSubspaces 4 f).Finite,
          ((∑ V ∈ hfin.toFinset, subspaceSign Φ f V : ℤ) : ℚ) = ε * realCountCoeff d := by
  have hs := hasFrameSign_two hd
  have ht := card_weights_two hd
  let c : CSpace 2 ≃ₗᵢ[ℝ] ℝ^4 := (stdOrthonormalBasis ℝ (CSpace 2)).equiv
    (stdOrthonormalBasis ℝ (ℝ^4)) (finCongr (by simp [finrank_cspace]))
  let Φ' := (pullback d c.symm).trans (Φ.trans (homConj c.symm (.refl ℝ _)))
  obtain ⟨σ, hσ, hσ1⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      signedCountCoeff d = σ * realCountCoeff d := by
    rw [← abs_signedCountCoeff]
    rcases abs_choice (signedCountCoeff d) with h | h
    · exact ⟨1, .inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, .inr rfl, by rw [h]; simp⟩
  have hr := referenceSign_eq_one_or_neg_one hd ht Φ'
  refine ⟨referenceSign hd Φ' * σ, ?_, fun f hf => ⟨finite_zeroSubspaces hf, ?_⟩⟩
  · rcases hr with h | h <;> rcases hσ with h' | h' <;> rw [h, h'] <;> simp
  have hfin := finite_zeroSubspaces hf
  obtain ⟨p, q, hpq⟩ := exists_generic_pair hfin fun V hV => by
    rw [hV.1]
    norm_num
  have h1 := (planeEquations_two (f := f) (p := p) (q := q) fun V hV => by
      have h2 := hpq V hV
      rw [hV.1] at h2
      omega).sum_subspaceSign hs hn (by omega) ht (by simp) Φ' hf hfin
    (μ := Finsupp.equivFunOnFinite.symm fun _ => n - 1) fun _ => rfl
  have h2 := coeff_eulerProduct d (μ := Finsupp.equivFunOnFinite.symm fun _ => n - 1) fun _ => by
    simp [hn]
  have h3 := h1.trans h2
  have h5 : ∑ V ∈ hfin.toFinset, subspaceSign Φ f V = ∑ V ∈ hfin.toFinset, subspaceSign Φ' f V :=
    Finset.sum_congr rfl fun V hV => subspaceSign_transport (by simpa using hs) (by simp)
      (by simp [hn, add_comm]) Φ c f ((hfin.mem_toFinset).1 hV).1
  rw [h5]
  rw [hσ1] at h3
  push_cast at h3 ⊢
  rcases hr with h | h <;> rw [h] at h3 ⊢ <;> push_cast at h3 ⊢ <;> linarith

/-- The absolute value of the signed number of the zero subspaces of dimension 4 is
`N_ℝ(d₁, …, dₘ)`. -/
theorem abs_signed_count_subspaces (hd : ∀ i, Odd (d i)) (hn : n = tau d + 4)
    (Φ : (∀ i, Form (EuclideanSpace ℝ (Fin 4)) (d i)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin (tau d))))
    {f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i)}
    (hf : ∀ V ∈ realZeroSubspaces 4 f, IsNondegenerateOn (𝕜 := ℝ) (formMap f) V)
    (hfin : (realZeroSubspaces 4 f).Finite) :
    ((|∑ V ∈ hfin.toFinset, subspaceSign Φ f V| : ℤ) : ℚ) = realCountCoeff d := by
  obtain ⟨ε, hε, h⟩ := signed_count_subspaces hd hn Φ
  obtain ⟨_, h1⟩ := h f hf
  have h2 : (0 : ℚ) ≤ realCountCoeff d := abs_nonneg _
  rw [Int.cast_abs, h1, abs_mul, abs_of_nonneg h2]
  rcases hε with h | h <;> rw [h] <;> simp

/-- The spaces `⨁ S^{dᵢ}(ℝ⁴)*` and `Hom(ℝ⁴, ℝ^τ)` have the same dimension. -/
theorem nonempty_coordinates_subspaces (hd : ∀ i, Odd (d i)) :
    Nonempty ((∀ i, Form (EuclideanSpace ℝ (Fin 4)) (d i)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin (tau d)))) :=
  nonempty_coordinates (s := 2) hd (by simp) (by simpa using card_weights_two hd)

/-- **At least `N_ℝ(d₁, …, dₘ)` subspaces.** If all zero subspaces of dimension 4 of forms of odd
degrees `d₁, …, dₘ` on `ℝⁿ`, `n = τ + 4`, are nondegenerate, their number is finite and at least
`N_ℝ(d₁, …, dₘ)`. -/
theorem realCountCoeff_le_ncard (hd : ∀ i, Odd (d i)) (hn : n = tau d + 4)
    {f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i)}
    (hf : ∀ V ∈ realZeroSubspaces 4 f, IsNondegenerateOn (𝕜 := ℝ) (formMap f) V) :
    (realZeroSubspaces 4 f).Finite ∧ realCountCoeff d ≤ (realZeroSubspaces 4 f).ncard := by
  obtain ⟨Φ⟩ := nonempty_coordinates_subspaces hd
  have hfin := finite_zeroSubspaces hf
  refine ⟨hfin, ?_⟩
  rw [← abs_signed_count_subspaces hd hn Φ hf hfin, ncard_eq_toFinset_card _ hfin]
  exact_mod_cast abs_sum_subspaceSign_le Φ f hfin.toFinset

/-! ### Generic forms -/

/-- The tuples of forms for which all zero subspaces of dimension 4 are nondegenerate form an open
dense set. -/
theorem isOpen_dense_nondegenerate_subspaces (hd : ∀ i, Odd (d i)) (hn : n = tau d + 4) :
    IsOpen {f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) | ∀ V ∈ realZeroSubspaces 4 f,
      IsNondegenerateOn (𝕜 := ℝ) (formMap f) V} ∧
    Dense {f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) | ∀ V ∈ realZeroSubspaces 4 f,
      IsNondegenerateOn (𝕜 := ℝ) (formMap f) V} := by
  obtain ⟨Φ⟩ := nonempty_coordinates_subspaces hd
  simpa using isOpen_dense_nondegenerate (E := EuclideanSpace ℝ (Fin n)) Φ (by simp [hn, add_comm])

/-- **Generic forms.** For an open dense set of tuples of real forms of odd degrees `d₁, …, dₘ` on
`ℝⁿ`, `n = τ + 4`, there are finitely many subspaces of dimension 4 on which the forms vanish, and
at least `N_ℝ(d₁, …, dₘ)`. -/
theorem isOpen_dense_subspaces (hd : ∀ i, Odd (d i)) (hn : n = tau d + 4) :
    ∃ O : Set (∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i)), IsOpen O ∧ Dense O ∧ ∀ f ∈ O,
      (realZeroSubspaces 4 f).Finite ∧ realCountCoeff d ≤ (realZeroSubspaces 4 f).ncard :=
  ⟨_, (isOpen_dense_nondegenerate_subspaces hd hn).1,
    (isOpen_dense_nondegenerate_subspaces hd hn).2, fun _ hf => realCountCoeff_le_ncard hd hn hf⟩

/-- A generic real cubic form in 9 variables vanishes on finitely many, and at least 189, subspaces
of dimension 4. -/
theorem isOpen_dense_cubic_one :
    ∃ O : Set (Fin 1 → Form (EuclideanSpace ℝ (Fin 9)) 3), IsOpen O ∧ Dense O ∧ ∀ f ∈ O,
      (realZeroSubspaces 4 f).Finite ∧ 189 ≤ (realZeroSubspaces 4 f).ncard := by
  obtain ⟨O, h1, h2, h3⟩ := isOpen_dense_subspaces (n := 9) (d := fun _ : Fin 1 => 3)
    (fun _ => by decide) (by simp [tau, Nat.choose])
  refine ⟨O, h1, h2, fun f hf => ⟨(h3 f hf).1, ?_⟩⟩
  have h4 := (h3 f hf).2
  rw [realCountCoeff_cubic_one] at h4
  exact_mod_cast h4

/-- Two generic real cubic forms in 14 variables vanish on finitely many, and at least 37017,
subspaces of dimension 4. -/
theorem isOpen_dense_cubic_two :
    ∃ O : Set (Fin 2 → Form (EuclideanSpace ℝ (Fin 14)) 3), IsOpen O ∧ Dense O ∧ ∀ f ∈ O,
      (realZeroSubspaces 4 f).Finite ∧ 37017 ≤ (realZeroSubspaces 4 f).ncard := by
  obtain ⟨O, h1, h2, h3⟩ := isOpen_dense_subspaces (n := 14) (d := fun _ : Fin 2 => 3)
    (fun _ => by decide) (by simp [tau, Nat.choose])
  refine ⟨O, h1, h2, fun f hf => ⟨(h3 f hf).1, ?_⟩⟩
  have h4 := (h3 f hf).2
  rw [realCountCoeff_cubic_two] at h4
  exact_mod_cast h4

/-- Three generic real cubic forms in 19 variables vanish on finitely many, and at least 7439445,
subspaces of dimension 4. -/
theorem isOpen_dense_cubic_three :
    ∃ O : Set (Fin 3 → Form (EuclideanSpace ℝ (Fin 19)) 3), IsOpen O ∧ Dense O ∧ ∀ f ∈ O,
      (realZeroSubspaces 4 f).Finite ∧ 7439445 ≤ (realZeroSubspaces 4 f).ncard := by
  obtain ⟨O, h1, h2, h3⟩ := isOpen_dense_subspaces (n := 19) (d := fun _ : Fin 3 => 3)
    (fun _ => by decide) (by simp [tau, Nat.choose])
  refine ⟨O, h1, h2, fun f hf => ⟨(h3 f hf).1, ?_⟩⟩
  have h4 := (h3 f hf).2
  rw [realCountCoeff_cubic_three] at h4
  exact_mod_cast h4

end SymRestr
