module

public import SymRestr.RealSubspaces.BilinearEquations
public import SymRestr.RealSubspaces.Generic
public import SymRestr.TheoremAPlanes
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The signed number of real lines

Let `f` be a real form of odd degree `d` on `ℝⁿ`, `n = (d + 5)/2`. The planes in `ℝⁿ` on which `f`
vanishes are the lines on the hypersurface `f = 0` of degree `d` in the projective space of
dimension `n - 1`. If all of them are nondegenerate, there are finitely many, and their signed
number is `±d!!`, as stated after Theorem A of the manuscript. The same argument gives
`±d₁!! ⋯ dₘ!!` for `m` forms of odd degrees `dᵢ` on `ℝⁿ`, `n = 2 + ∑ (dᵢ + 1)/2`.

* `SymRestr.signed_count_lines`: the signed number of lines on intersections of hypersurfaces;
* `SymRestr.signed_count_lines_hypersurface`: the signed number `±d!!` for one form;
* `SymRestr.doubleFactorial_le_ncard_lines`: there are at least `d!!` lines;
* `SymRestr.isOpen_dense_nondegenerate_lines`: the assumption holds for an open dense set of forms;
* `SymRestr.isOpen_dense_lines`: an open dense set of forms with finitely many, and at least `d!!`,
  lines; `SymRestr.isOpen_dense_lines_hypersurface` is the case of one form.

A plane in `ℝⁿ` with an orientation is a point `z` with `z · z = 0` of the projective space of `ℂⁿ`.
This equation has the weight `2`, and the coefficients of the form have the weights `1, 3, …, d`.
Every line gives two zeros of these equations, with the same sign.
-/

@[expose] public section

noncomputable section

open Set Topology Module ComplexConjugate
open scoped Nat

namespace SymRestr

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)
local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

variable {n m : ℕ} {d : Fin m → ℕ}

/-! ### The weights of the circle -/

theorem card_weightIndex_one (d : ℕ) : Fintype.card (WeightIndex 1 d) = (d + 1) / 2 := by
  have h1 := two_mul_card_weightIndex 1 d
  have h2 := torusRank_one d
  omega

theorem card_weights_one (d : Fin m → ℕ) :
    Fintype.card (Σ i, WeightIndex 1 (d i)) = 1 * ∑ i, (d i + 1) / 2 := by
  rw [one_mul, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ => card_weightIndex_one (d i)

/-- The product of the weights `1, 3, …, d` of the circle on the forms of odd degree `d` in two
variables is `d!!`. -/
theorem prod_weight_one {d : ℕ} (hd : Odd d) :
    ∏ l : WeightIndex 1 d, (weight l.1 0 : ℚ) = (d‼ : ℕ) := by
  obtain ⟨r, rfl⟩ := hd
  have h1 : ((2 * r + 1)‼ : ℕ) = ∏ i ∈ Finset.range (r + 1), (2 * i + 1) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Finset.prod_range_succ, ← ih, show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by ring,
        Nat.doubleFactorial_add_two, mul_comm]
  have hdeg (l : WeightIndex 1 (2 * r + 1)) : l.1 (.inl 0) + l.1 (.inr 0) = 2 * r + 1 := by
    have := l.2.1
    rwa [degree_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one] at this
  have hpos (l : WeightIndex 1 (2 * r + 1)) : l.1 (.inr 0) < l.1 (.inl 0) := by
    obtain ⟨j, hj, _⟩ := l.2.2
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [weight] at hj
    omega
  let F (i : ℕ) : ExpPair 1 := Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun _ => r + 1 + i) fun _ => r - i)
  rw [h1, Nat.cast_prod]
  refine Finset.prod_bij' (fun l _ => r - l.1 (.inr 0))
    (fun i hi => ⟨F i, by
      have := Finset.mem_range.1 hi
      refine ⟨?_, 0, ?_, fun j hj => absurd hj (by simp)⟩
      · rw [degree_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
        simp [F]
        omega
      · simp [weight, F]
        omega⟩) ?_ ?_ ?_ ?_ ?_
  · exact fun l _ => Finset.mem_range.2 (by omega)
  · exact fun i _ => Finset.mem_univ _
  · intro l _
    have h2 := hdeg l
    have h3 := hpos l
    refine Subtype.ext (Finsupp.ext fun i => ?_)
    rcases i with j | j <;> obtain rfl : j = 0 := Subsingleton.elim _ _ <;> simp [F] <;> omega
  · intro i hi
    have := Finset.mem_range.1 hi
    simp [F]
    omega
  · intro l _
    have h2 := hdeg l
    have h3 := hpos l
    have h4 : weight l.1 0 = ((2 * (r - l.1 (.inr 0)) + 1 : ℕ) : ℤ) := by
      simp only [weight]
      omega
    rw [h4]
    push_cast
    rfl

theorem hasFrameSign_one (hd : ∀ i, Odd (d i)) : HasFrameSign d 1 (∑ i, (d i + 1) / 2) := by
  refine ⟨hd, 0, fun j => (Subsingleton.elim j 0).le, ?_⟩
  have h : lastPairs d (0 : Fin 1) = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun l => by
      simp only [lastPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun j hj => absurd (Subsingleton.elim j 0) hj
  rw [h, Finset.card_univ, card_weights_one, one_mul]
  exact ⟨_, rfl⟩

/-! ### The equation `z · z = 0` -/

/-- The equation `z · z = 0`. -/
def lineEquation (n : ℕ) (z : Fin 1 → EuclideanSpace ℂ (Fin n)) (_ : Unit) : ℂ :=
  dotB n (z 0) (z 0)

theorem hasFDerivAt_lineEquation (z : Fin 1 → 𝔼 n) : HasFDerivAt (lineEquation n)
    (ContinuousLinearMap.pi fun _ => LinearMap.toContinuousLinearMap
      (dotAt LinearMap.id 0 0 z + (dotAt LinearMap.id 0 0).flip z)) z :=
  hasFDerivAt_pi.2 fun _ => hasFDerivAt_dotAt LinearMap.id 0 0 z

theorem planeEquations_one (f : ∀ i, Form (ℝ^n) (d i)) :
    PlaneEquations (fun (_ : Unit) (_ : Fin 1) => 2) f (lineEquation n) where
  equivariant t z _ _ := by
    change dotB n ((t 0 : ℂ) • z 0) ((t 0 : ℂ) • z 0) = _
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Fin.prod_univ_one,
      ← mul_assoc]
    congr 1
    norm_cast
    exact (pow_two _).symm
  differentiable z := (hasFDerivAt_lineEquation z).differentiableAt
  exists_isometry z hz h := by
    refine exists_frameVec_eq hz (fun i j => ?_) fun i j hij => absurd (Subsingleton.elim i j) hij
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact congrFun h ()
  exists_lines V hV := by
    obtain ⟨X₀, hX₀⟩ := exists_isometry_range_eq (U := CSpace 1) V
      (hV.1.trans (finrank_cspace 1).symm)
    refine ⟨X₀, hX₀, fun X hX => ⟨fun _ j c => ?_, fun _ => funext fun _ =>
      dotB_frameVec_frameVec X 0 0⟩⟩
    obtain ⟨u, hu⟩ : X (coordVec j c) ∈ LinearMap.range X₀.toLinearMap := by
      rw [hX₀, ← hX]
      exact ⟨_, rfl⟩
    refine ⟨u j, ?_⟩
    have h1 := sum_coordVec u
    rw [Fin.sum_univ_one] at h1
    rw [Subsingleton.elim j 0, h1, ← Subsingleton.elim j 0]
    exact hu.symm
  orientSign_eq X hX _ Z hZ := by
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    set z := frameVec X
    have hT (u : Fin 1 → 𝔼 (2 * 1)) :
        tangentMap (fderiv ℝ (lineEquation n) z).toLinearMap z Z u =
          (fun _ => 2 * dotB n (z 0) (complexify Z.toContinuousLinearMap (u 0)),
            fun j => dotB n (conjV n (z j)) (complexify Z.toContinuousLinearMap (u j))) := by
      rw [(hasFDerivAt_lineEquation z).fderiv]
      refine Prod.ext (funext fun _ => ?_) (funext fun j => inner_eq_dotB _ _)
      change dotB n (z 0) (complexify _ (u 0)) + dotB n (complexify _ (u 0)) (z 0) = _
      rw [dotB_comm (complexify _ (u 0))]
      exact (two_mul _).symm
    have hi : Function.Injective (tangentMap (fderiv ℝ (lineEquation n) z).toLinearMap z Z) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => funext fun j => ?_
      rw [hT] at hu
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have h3 := (mul_eq_zero.1 (congrFun (congrArg Prod.fst hu) ())).resolve_left h2
      have h4 : dotB n (conjV n (z 0)) (complexify Z.toContinuousLinearMap (u 0)) = 0 :=
        congrFun (congrArg Prod.snd hu) 0
      obtain ⟨a, b, h5, h6⟩ := exists_complexify_eq hZ (u 0)
      rw [h5] at h3 h4
      have h7 := eq_zero_of_dotB h3 h4
      refine h6 (PiLp.ext fun j => ?_) (PiLp.ext fun j => ?_)
      · rw [Subsingleton.elim j 0]
        exact h7.1
      · rw [Subsingleton.elim j 0]
        exact h7.2
    refine orientSign_of_complex ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ?_).1 hi⟩ fun c u => ?_
    · rw [← finrank_mul_finrank ℝ ℂ (Fin 1 → 𝔼 (2 * 1)),
        ← finrank_mul_finrank ℝ ℂ ((Unit → ℂ) × (Fin 1 → ℂ))]
      simp [finrank_pi_fintype]
    · rw [hT, hT]
      refine Prod.ext (funext fun _ => ?_) (funext fun j => ?_)
      · change 2 * dotB n (z 0) (complexify _ (c • u 0)) = c * (2 * _)
        rw [map_smul, map_smul, smul_eq_mul]
        ring
      · change dotB n (conjV n (z j)) (complexify _ (c • u j)) = c * _
        rw [map_smul, map_smul, smul_eq_mul]

/-! ### The count -/

/-- **The signed number of lines.** Let `d₁, …, dₘ` be odd and `n = ∑ (dᵢ + 1)/2 + 2`. There is a
sign `ε`, which depends only on the degrees and on the isomorphism `Φ` of the coordinate spaces,
such that the following holds for all forms `f₁, …, fₘ` of the degrees `d₁, …, dₘ` on `ℝⁿ`. If all
planes in `ℝⁿ` on which the forms vanish are nondegenerate, there are finitely many such planes, and
the sum of their local signs is `ε d₁!! ⋯ dₘ!!`. -/
theorem signed_count_lines (hd : ∀ i, Odd (d i)) (hn : n = ∑ i, (d i + 1) / 2 + 2)
    (Φ : (∀ i, Form (EuclideanSpace ℝ (Fin 2)) (d i)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (∑ i, (d i + 1) / 2)))) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i),
      (∀ V ∈ realZeroSubspaces 2 f, IsNondegenerateOn (𝕜 := ℝ) (formMap f) V) →
        ∃ hfin : (realZeroSubspaces 2 f).Finite,
          ∑ V ∈ hfin.toFinset, subspaceSign Φ f V = ε * ∏ i, (d i)‼ := by
  have hs := hasFrameSign_one hd
  let c : CSpace 1 ≃ₗᵢ[ℝ] ℝ^2 := (stdOrthonormalBasis ℝ (CSpace 1)).equiv
    (stdOrthonormalBasis ℝ (ℝ^2)) (finCongr (by simp [finrank_cspace]))
  let Φ' := (pullback d c.symm).trans (Φ.trans (homConj c.symm (.refl ℝ _)))
  refine ⟨referenceSign hd Φ', referenceSign_eq_one_or_neg_one hd (card_weights_one d) Φ',
    fun f hf => ⟨finite_zeroSubspaces hf, ?_⟩⟩
  have hfin := finite_zeroSubspaces hf
  have h1 := (planeEquations_one f).sum_subspaceSign hs hn (by omega) (card_weights_one d) (by simp)
    Φ' hf hfin (μ := Finsupp.single 0 (n - 1)) fun j => by
      rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  have h2 : ((∏ l : Σ i, WeightIndex 1 (d i), ∑ j, (weight l.2.1 j : ℚ) • MvPolynomial.X j) *
      ∏ _ : Unit, ∑ j : Fin 1, ((2 : ℤ) : ℚ) • MvPolynomial.X j : MvPolynomial (Fin 1) ℚ) =
      MvPolynomial.monomial (Finsupp.single 0 (n - 1)) (2 * ∏ i, ((d i)‼ : ℚ)) := by
    simp only [Fin.sum_univ_one, MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one, ← map_prod]
    rw [card_weights_one, Fintype.prod_sigma,
      Finset.prod_congr rfl fun i _ => prod_weight_one (hd i),
      ← MvPolynomial.C_mul_X_pow_eq_monomial, show n - 1 = 1 * ∑ i, (d i + 1) / 2 + 1 by omega,
      pow_succ, map_mul]
    push_cast
    ring
  rw [h2, MvPolynomial.coeff_monomial, ite_eq_left rfl] at h1
  have h3 : referenceSign hd Φ' * ∑ V ∈ hfin.toFinset, subspaceSign Φ' f V =
      ∏ i, (d i)‼ := by
    have h4 : referenceSign hd Φ' * (2 ^ 1 * ∑ V ∈ hfin.toFinset, subspaceSign Φ' f V) =
      2 * ((∏ i, (d i)‼ : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h4 ⊢
    linarith
  have h5 : ∑ V ∈ hfin.toFinset, subspaceSign Φ f V = ∑ V ∈ hfin.toFinset, subspaceSign Φ' f V :=
    Finset.sum_congr rfl fun V hV => subspaceSign_transport (by simpa using hs) (by simp)
      (by simp [hn, add_comm]) Φ c f ((hfin.mem_toFinset).1 hV).1
  rw [h5, ← h3, ← mul_assoc]
  rcases referenceSign_eq_one_or_neg_one hd (card_weights_one d) Φ' with h | h <;> rw [h] <;> simp

/-- **Lines on a hypersurface.** Let `d` be odd and `n = (d + 5)/2`. If all planes in `ℝⁿ` on which
the form `f` of degree `d` vanishes are nondegenerate, there are finitely many, and the sum of their
local signs is `ε d!!` with a sign `ε` that does not depend on `f`. -/
theorem signed_count_lines_hypersurface {d : ℕ} (hd : Odd d) (hn : 2 * n = d + 5)
    (Φ : (∀ _ : Fin 1, Form (EuclideanSpace ℝ (Fin 2)) d) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (∑ _ : Fin 1, (d + 1) / 2)))) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ f : Form (EuclideanSpace ℝ (Fin n)) d,
      (∀ V ∈ realZeroSubspaces 2 fun _ : Fin 1 => f,
        IsNondegenerateOn (𝕜 := ℝ) (formMap fun _ : Fin 1 => f) V) →
        ∃ hfin : (realZeroSubspaces 2 fun _ : Fin 1 => f).Finite,
          ∑ V ∈ hfin.toFinset, subspaceSign Φ (fun _ => f) V = ε * d‼ := by
  obtain ⟨r, hr⟩ := hd
  obtain ⟨ε, hε, h⟩ := signed_count_lines (n := n) (fun _ : Fin 1 => ⟨r, hr⟩)
    (by simp; omega) Φ
  exact ⟨ε, hε, fun f hf => by simpa using h (fun _ => f) hf⟩

theorem nonempty_coordinates_lines (hd : ∀ i, Odd (d i)) :
    Nonempty ((∀ i, Form (EuclideanSpace ℝ (Fin 2)) (d i)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (∑ i, (d i + 1) / 2)))) :=
  nonempty_coordinates (s := 1) hd (by simp) (by simpa using card_weights_one d)

/-- **At least `d₁!! ⋯ dₘ!!` lines.** -/
theorem prod_doubleFactorial_le_ncard (hd : ∀ i, Odd (d i)) (hn : n = ∑ i, (d i + 1) / 2 + 2)
    {f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i)}
    (hf : ∀ V ∈ realZeroSubspaces 2 f, IsNondegenerateOn (𝕜 := ℝ) (formMap f) V) :
    (realZeroSubspaces 2 f).Finite ∧ ∏ i, (d i)‼ ≤ (realZeroSubspaces 2 f).ncard := by
  obtain ⟨Φ⟩ := nonempty_coordinates_lines hd
  obtain ⟨ε, hε, h⟩ := signed_count_lines hd hn Φ
  obtain ⟨hfin, h1⟩ := h f hf
  refine ⟨hfin, ?_⟩
  have h2 := abs_sum_subspaceSign_le Φ f hfin.toFinset
  have h3 : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> rfl
  rw [h1, abs_mul, h3, one_mul, abs_of_nonneg (by positivity),
    ← ncard_eq_toFinset_card _ hfin] at h2
  exact_mod_cast h2

/-- **At least `d!!` lines** on a hypersurface of odd degree `d` in the real projective space of
dimension `(d + 3)/2`, if all lines on it are nondegenerate. -/
theorem doubleFactorial_le_ncard_lines {d : ℕ} (hd : Odd d) (hn : 2 * n = d + 5)
    {f : Form (EuclideanSpace ℝ (Fin n)) d}
    (hf : ∀ V ∈ realZeroSubspaces 2 fun _ : Fin 1 => f,
      IsNondegenerateOn (𝕜 := ℝ) (formMap fun _ : Fin 1 => f) V) :
    (realZeroSubspaces 2 fun _ : Fin 1 => f).Finite ∧
      d‼ ≤ (realZeroSubspaces 2 fun _ : Fin 1 => f).ncard := by
  obtain ⟨r, hr⟩ := hd
  simpa using prod_doubleFactorial_le_ncard (n := n) (fun _ : Fin 1 => ⟨r, hr⟩) (by simp; omega) hf

/-- The forms for which all zero planes are nondegenerate form an open dense set. -/
theorem isOpen_dense_nondegenerate_lines (hd : ∀ i, Odd (d i)) (hn : n = ∑ i, (d i + 1) / 2 + 2) :
    IsOpen {f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) | ∀ V ∈ realZeroSubspaces 2 f,
      IsNondegenerateOn (𝕜 := ℝ) (formMap f) V} ∧
    Dense {f : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) | ∀ V ∈ realZeroSubspaces 2 f,
      IsNondegenerateOn (𝕜 := ℝ) (formMap f) V} := by
  obtain ⟨Φ⟩ := nonempty_coordinates_lines hd
  simpa using isOpen_dense_nondegenerate (E := EuclideanSpace ℝ (Fin n)) Φ (by simp [hn, add_comm])

/-- **Generic forms.** For an open dense set of tuples of forms of odd degrees `d₁, …, dₘ` on `ℝⁿ`,
`n = ∑ (dᵢ + 1)/2 + 2`, there are finitely many planes on which the forms vanish, and at least
`d₁!! ⋯ dₘ!!`. -/
theorem isOpen_dense_lines (hd : ∀ i, Odd (d i)) (hn : n = ∑ i, (d i + 1) / 2 + 2) :
    ∃ O : Set (∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i)), IsOpen O ∧ Dense O ∧ ∀ f ∈ O,
      (realZeroSubspaces 2 f).Finite ∧ ∏ i, (d i)‼ ≤ (realZeroSubspaces 2 f).ncard :=
  ⟨_, (isOpen_dense_nondegenerate_lines hd hn).1, (isOpen_dense_nondegenerate_lines hd hn).2,
    fun _ hf => prod_doubleFactorial_le_ncard hd hn hf⟩

/-- **Lines on generic hypersurfaces.** Let `d` be odd. For an open dense set of forms `f` of degree
`d` on `ℝⁿ`, `n = (d + 5)/2`, the hypersurface `f = 0` in the real projective space of dimension
`(d + 3)/2` contains finitely many lines, and at least `d!!`. -/
theorem isOpen_dense_lines_hypersurface {d : ℕ} (hd : Odd d) (hn : 2 * n = d + 5) :
    ∃ O : Set (Form (EuclideanSpace ℝ (Fin n)) d), IsOpen O ∧ Dense O ∧ ∀ f ∈ O,
      (realZeroSubspaces 2 fun _ : Fin 1 => f).Finite ∧
        d‼ ≤ (realZeroSubspaces 2 fun _ : Fin 1 => f).ncard := by
  obtain ⟨r, hr⟩ := hd
  obtain ⟨O, h1, h2, h3⟩ := isOpen_dense_lines (n := n) (d := fun _ : Fin 1 => d)
    (fun _ => ⟨r, hr⟩) (by simp; omega)
  let e := (Homeomorph.funUnique (Fin 1) (Form (EuclideanSpace ℝ (Fin n)) d)).symm
  exact ⟨e ⁻¹' O, h1.preimage e.continuous, h2.preimage e.isOpenMap,
    fun f hf => by
      have h : e f = fun _ => f := rfl
      simpa [h] using h3 _ hf⟩

end SymRestr
