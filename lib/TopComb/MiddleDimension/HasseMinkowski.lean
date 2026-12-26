module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
public import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank
public import TauCeti.NumberTheory.QuadraticForm.Global.LowRank
public import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
public import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces

@[expose] public section

/-!
# The theorem of Hasse and Minkowski

A regular quadratic form over a number field that has a nontrivial zero in each completion has a
nontrivial zero. The step from rank `n - 1` to rank `n ≥ 5` and the reduction of rank four to rank
three are in TauCeti; rank three is Hasse's norm theorem for quadratic extensions.

* `TopComb.MiddleDimension.not_anisotropic_of_isLocallyIsotropic`: the theorem of Hasse and
  Minkowski;
* `TopComb.MiddleDimension.not_anisotropic_of_indefinite`: an indefinite regular form over `ℚ` in at
  least five variables has a nontrivial zero.
-/

noncomputable section

open QuadraticMap QuadraticForm TauCeti IsDedekindDomain NumberField Module

namespace TopComb.MiddleDimension

section Ternary

/-- A nontrivial zero of `a x² + b y² + c z²` over a field gives a solution of
`-c / a = x² - (-b / a) y²`. -/
theorem exists_sq_sub_of_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0)
    (hb : b ≠ 0) {v : Fin 3 → F} (hv : v ≠ 0)
    (h : a * (v 0 * v 0) + b * (v 1 * v 1) + c * (v 2 * v 2) = 0) :
    ∃ x y : F, -c / a = x ^ 2 - -b / a * y ^ 2 := by
  by_cases hz : v 2 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      rw [hz, h1] at h
      have h0 : v 0 = 0 := by simpa [ha] using h
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    have h0 : v 0 ≠ 0 := by
      intro h0
      rw [hz, h0] at h
      exact h1 (by simpa [hb] using h)
    have hd : -b / a = (v 0 / v 1) ^ 2 := by
      rw [hz] at h
      field_simp
      linear_combination -h
    refine ⟨(-c / a + 1) / 2, (-c / a - 1) / 2 * (v 1 / v 0), ?_⟩
    rw [hd]
    generalize -c / a = e
    field_simp
    ring
  · refine ⟨v 0 / v 2, v 1 / v 2, ?_⟩
    field_simp
    linear_combination -h

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- A zero of a diagonal form after a change of the field. -/
theorem exists_zero_of_not_anisotropic_baseChange {F : Type*} [Field F] [Algebra K F]
    {_ : Invertible (2 : K)} (p : RegularFormPresentation K)
    (h : ¬((presentedForm p).baseChange F).Anisotropic) :
    ∃ v : Fin p.1 → F, v ≠ 0 ∧ ∑ i, algebraMap K F (p.2 i) * (v i * v i) = 0 := by
  have e := baseChangeWeightedSumSquares (A := F) fun i ↦ (p.2 i : K)
  rw [show presentedForm p = weightedSumSquares K fun i ↦ (p.2 i : K) from
    presentedForm_eq_weightedSumSquares_coe p.2] at h
  obtain ⟨v, hv, h0⟩ := (not_anisotropic_iff_exists _).1
    (fun ha ↦ h ((Equivalent.anisotropic_iff ⟨e⟩).2 ha))
  refine ⟨v, hv, ?_⟩
  rw [weightedSumSquares_apply] at h0
  exact h0

omit [NumberField K] in
/-- A zero of the form `⟨w₀, w₁, w₂⟩` after a change of the field solves the norm equation. -/
theorem exists_sq_sub_of_ternary_zero {F : Type*} [Field F] [CharZero F] (i : K →+* F)
    (w : Fin 3 → Kˣ) (hF : ∃ v : Fin 3 → F, v ≠ 0 ∧ ∑ j, i (w j) * (v j * v j) = 0) :
    ∃ x y : F, i (((-(w 2) / w 0 : Kˣ)) : K) = x ^ 2 - i (-(w 1 : K) / w 0) * y ^ 2 := by
  obtain ⟨v, hv, h0⟩ := hF
  rw [Fin.sum_univ_three] at h0
  have hi (j) : i (w j) ≠ 0 := (map_ne_zero i).2 (w j).ne_zero
  obtain ⟨x, y, hxy⟩ := exists_sq_sub_of_zero two_ne_zero (hi 0) (hi 1) hv h0
  refine ⟨x, y, ?_⟩
  rw [Units.val_div_eq_div_val, Units.val_neg, map_div₀, map_neg, hxy, map_div₀, map_neg]

/-- **Hasse's theorem for ternary forms.** -/
theorem not_anisotropic_ternary (p : RegularFormPresentation K) (hp : p.1 = 3)
    (h : (presentedForm p).IsLocallyIsotropic) : ¬(presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p
  obtain rfl : n = 3 := hp
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have zero_of {x y : K} (hxy : -(w 2 : K) / w 0 = x ^ 2 - -(w 1 : K) / w 0 * y ^ 2) :
      ¬(presentedForm ⟨3, w⟩).Anisotropic := by
    refine (not_anisotropic_iff_exists _).2 ⟨![x, y, 1], fun h0 ↦ ?_, ?_⟩
    · exact one_ne_zero (congrFun h0 2)
    · have h0 : (w 0 : K) ≠ 0 := (w 0).ne_zero
      rw [presentedForm_apply, Fin.sum_univ_three]
      field_simp at hxy
      change (w 0 : K) * (x * x) + w 1 * (y * y) + w 2 * (1 * 1) = 0
      linear_combination -hxy
  by_cases hd : IsSquare (-(w 1 : K) / w 0)
  · obtain ⟨s, hs⟩ := hd
    have h0 : (w 0 : K) ≠ 0 := (w 0).ne_zero
    refine (not_anisotropic_iff_exists _).2 ⟨![s, 1, 0], fun h1 ↦ ?_, ?_⟩
    · exact one_ne_zero (congrFun h1 1)
    · rw [presentedForm_apply, Fin.sum_univ_three]
      field_simp at hs
      change (w 0 : K) * (s * s) + w 1 * (1 * 1) + w 2 * (0 * 0) = 0
      linear_combination -hs
  suffices hg : ∃ x y : K, ((-(w 2) / w 0 : Kˣ) : K) = x ^ 2 - -(w 1 : K) / w 0 * y ^ 2 by
    obtain ⟨x, y, hxy⟩ := hg
    rw [Units.val_div_eq_div_val, Units.val_neg] at hxy
    exact zero_of hxy
  refine (ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hd (-(w 2) / w 0)).2 ?_
  obtain ⟨h1, h2⟩ := (isLocallyIsotropic_iff _).1 h
  refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
  · have := h1 v
    rw [atFinitePlace_def] at this
    have : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    exact exists_sq_sub_of_ternary_zero _ w (exists_zero_of_not_anisotropic_baseChange _ ‹_›)
  · have transport {F : Type} [Field F] (e : u.Completion ≃+* F) (i : K →+* F)
        (hi : ∀ a, e (algebraMap K u.Completion a) = i a) (a d : K)
        (hF : ∃ x y : F, i a = x ^ 2 - i d * y ^ 2) :
        ∃ x y : u.Completion, algebraMap K u.Completion a =
          x ^ 2 - algebraMap K u.Completion d * y ^ 2 := by
      obtain ⟨x, y, hxy⟩ := hF
      refine ⟨e.symm x, e.symm y, e.injective ?_⟩
      simp only [map_sub, map_mul, map_pow, e.apply_symm_apply, hi, hxy]
    rcases u.isReal_or_isComplex with hu | hu
    · refine transport (InfinitePlace.Completion.ringEquivRealOfIsReal hu)
        (InfinitePlace.embedding_of_isReal hu) (fun a ↦ ?_) _ _ ?_
      · rw [AbsoluteValue.Completion.algebraMap_def,
          InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
        exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hu _
      · have h3 := h2 ⟨u, hu⟩
        rw [atRealPlace_def] at h3
        let : Algebra K ℝ := (InfinitePlace.embedding_of_isReal hu).toAlgebra
        exact exists_sq_sub_of_ternary_zero _ w
          (exists_zero_of_not_anisotropic_baseChange (F := ℝ) _ h3)
    · refine transport (InfinitePlace.Completion.ringEquivComplexOfIsComplex hu) u.embedding
        (fun a ↦ ?_) _ _ ?_
      · rw [AbsoluteValue.Completion.algebraMap_def,
          InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
        exact InfinitePlace.Completion.extensionEmbedding_coe _ _
      · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq
          (u.embedding ((-(w 2) / w 0 : Kˣ) : K)) two_pos
        exact ⟨x, 0, by rw [hx]; ring⟩

end Ternary

section Theorem

variable {K : Type*} [Field K] [NumberField K]

/-- The theorem of Hasse and Minkowski for diagonal forms. -/
theorem not_anisotropic_presentedForm (n : ℕ) (p : RegularFormPresentation K) (hp : p.1 = n)
    (h : (presentedForm p).IsLocallyIsotropic) : ¬(presentedForm p).Anisotropic := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hf : finrank K (Fin p.1 → K) = n := by rw [finrank_fin_fun, hp]
  induction n generalizing p with
  | zero =>
    exact (not_anisotropic_iff_isLocallyIsotropic_of_finrank_le_two _ (by omega)).2 h
  | succ n ih =>
    rcases lt_trichotomy n 3 with hn | rfl | hn
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hn | rfl
      · exact (not_anisotropic_iff_isLocallyIsotropic_of_finrank_le_two _ (by omega)).2 h
      · exact not_anisotropic_ternary p hp h
    · exact not_anisotropic_of_isLocallyIsotropic_quaternary (nondegenerate_presentedForm p) hf h
        fun L _ _ q hq hl ↦ not_anisotropic_ternary q hq hl
    · refine not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank
        (nondegenerate_presentedForm p) (by omega) h fun q hq hl ↦ ?_
      exact ih q (by omega) hl (by rw [finrank_fin_fun]; omega)

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **The theorem of Hasse and Minkowski**: a regular quadratic form over a number field that is
isotropic at each finite and each real place is isotropic. -/
theorem not_anisotropic_of_isLocallyIsotropic {Q : QuadraticForm K V} (hQ : Q.Nondegenerate)
    (h : Q.IsLocallyIsotropic) : ¬Q.Anisotropic := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨p, hp⟩ := exists_presentedForm_equivalent Q hQ
  rw [hp.anisotropic_iff]
  exact not_anisotropic_presentedForm p.1 p rfl
    ((QuadraticForm.QuadraticMap.Equivalent.isLocallyIsotropic_iff hp).1 h)

/-- A form that takes values of both signs at a real place is isotropic there. -/
theorem not_anisotropic_baseChange_real {K V : Type*} [Field K] {_ : Invertible (2 : K)}
    [Algebra K ℝ] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {x y : V}
    (hx : 0 < algebraMap K ℝ (Q x)) (hy : algebraMap K ℝ (Q y) < 0) :
    ¬(Q.baseChange ℝ).Anisotropic := by
  intro ha
  have h1 (z : V) : Q.baseChange ℝ (1 ⊗ₜ z) = algebraMap K ℝ (Q z) := by
    rw [QuadraticForm.baseChange_tmul, one_mul, Algebra.smul_def, mul_one]
  rcases (anisotropic_iff_posDef_or_negDef _).1 ha with h | h
  · have := h.nonneg (1 ⊗ₜ y)
    rw [h1] at this
    linarith
  · have := h.nonneg (1 ⊗ₜ x)
    rw [neg_apply, h1] at this
    linarith

/-- **Indefinite forms in five variables**: a regular quadratic form over `ℚ` in at least five
variables that has positive and negative values has a nontrivial zero. -/
theorem not_anisotropic_of_indefinite {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {Q : QuadraticForm ℚ V} (hQ : Q.Nondegenerate)
    (h5 : 5 ≤ finrank ℚ V) {x y : V} (hx : 0 < Q x) (hy : Q y < 0) : ¬Q.Anisotropic := by
  refine not_anisotropic_of_isLocallyIsotropic hQ ((isLocallyIsotropic_iff Q).2
    ⟨fun v ↦ ?_, fun w ↦ ?_⟩)
  · exact not_anisotropic_atFinitePlace_of_five_le_finrank Q h5 v
  · rw [atRealPlace_def]
    let : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.2).toAlgebra
    refine not_anisotropic_baseChange_real (x := x) (y := y) ?_ ?_
    · rw [eq_ratCast]
      exact Rat.cast_pos.2 hx
    · rw [eq_ratCast]
      exact Rat.cast_lt_zero.2 hy

end Theorem

end TopComb.MiddleDimension
