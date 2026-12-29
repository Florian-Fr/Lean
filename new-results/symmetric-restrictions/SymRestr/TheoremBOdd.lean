module

public import SymRestr.TheoremB

/-!
# Common zero spaces of dimension four of forms of odd degrees

Theorem B(ii). For odd degrees `d₁, …, dₘ` let `τ = ¼ ∑ C(dᵢ + 3, 3)`, an integer. Any forms of
these degrees on `ℝⁿ` vanish on a common 4-dimensional subspace if and only if `n ≥ τ + 4`.

* `SymRestr.tau d`: the number `τ`, with `4 τ = ∑ C(dᵢ + 3, 3)` in `SymRestr.four_mul_tau`;
* `SymRestr.theorem_B_ii_fields`: the upper bound for continuous fields over `G₄⁺(ℝⁿ)`;
* `SymRestr.theorem_B_ii_lower`: for `n ≤ τ + 3` the tuples without a common zero space of
  dimension 4 form an open dense set;
* `SymRestr.theorem_B_ii`: the equivalence.
-/

@[expose] public section

noncomputable section

open Set Topology Module NormedSpace

namespace SymRestr

local notation "𝔬(" V ")" => skewAdjoint.submodule ℝ (V →L[ℝ] V)
local notation "𝔰(" V ")" => selfAdjoint.submodule ℝ (V →L[ℝ] V)

section

variable {n m : ℕ} {d : Fin m → ℕ}

/-- The number `τ = ¼ ∑ᵢ C(dᵢ + 3, 3)`. -/
def tau (d : Fin m → ℕ) : ℕ := (∑ i, (d i + 3).choose 3) / 4

/-- For odd degrees the number `τ` is an integer. -/
theorem four_mul_tau (hd : ∀ i, Odd (d i)) : 4 * tau d = ∑ i, (d i + 3).choose 3 := by
  refine Nat.mul_div_cancel' (Finset.dvd_sum fun i _ => ?_)
  obtain ⟨r, hr⟩ := hd i
  rw [hr, choose_three_odd]
  exact dvd_mul_right _ _

/-- A `Tˢ`-invariant form of odd degree is zero. -/
theorem IsInvariant.eq_zero_of_odd {s d : ℕ} (hd : Odd d) {Q : Form (CSpace s) d}
    (hQ : IsInvariant (torusGroup s) Q) : Q = 0 := by
  refine Form.ext fun y => ?_
  have h1 := hQ _ ⟨fun _ => Circle.exp Real.pi, rfl⟩ y
  have h2 : torusRotation s (fun _ => Circle.exp Real.pi) y = (-1 : ℝ) • y := by
    ext j
    rw [torusRotation_apply, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  rw [h2, Q.apply_smul, hd.neg_one_pow] at h1
  rw [Form.zero_apply]
  linarith

/-- For odd degrees and `n ≥ τ + 4`, the restrictions of any fields along some isometry vanish. -/
theorem exists_restrict_eq_zero (hd : ∀ i, Odd (d i)) (hn : tau d + 4 ≤ n)
    (o : Orientation ℝ (CSpace 2) (Fin (2 * 2)))
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) (2 * 2) (d i)) :
    ∃ X : CSpace 2 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ i, (P i).restrict (finrank_cspace 2) o X = 0 := by
  choose r hr using hd
  have h4 := four_mul_tau fun i => ⟨r i, hr i⟩
  have h5 : ∑ i, (d i + 3).choose 3 =
      4 * (∑ i, (r i + 2).choose 2 + ∑ i, 2 * (r i + 2).choose 3) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hr, choose_three_odd]
  obtain ⟨X, hX⟩ := exists_two_circles (n := n)
    (fun i => card_weight_one_eq_zero (.inl rfl) (hr i))
    (fun i => card_weight_zero_eq_zero (.inl rfl) (hr i))
    (fun i => (torusRank_two_odd ⟨r i, hr i⟩).trans ((congrArg (fun d => (d + 3).choose 3)
      (hr i)).trans (choose_three_odd (r i)))) (.inr (by omega)) o P
  exact ⟨X, fun i => (hX i).eq_zero_of_odd ⟨r i, hr i⟩⟩

/-- **Theorem B(ii), upper bound for fields.** Let `d₁, …, dₘ` be odd and `n ≥ τ + 4`. For any
continuous fields of forms of degrees `d₁, …, dₘ` over the oriented 4-dimensional subspaces of `ℝⁿ`
there is a subspace on which all forms of the fields are zero. -/
theorem theorem_B_ii_fields (hd : ∀ i, Odd (d i)) (hn : tau d + 4 ≤ n)
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) 4 (d i)) :
    ∃ V : OrientedSubspace (EuclideanSpace ℝ (Fin n)) 4, ∀ i, (P i).form V = 0 := by
  let o : Orientation ℝ (CSpace 2) (Fin (2 * 2)) :=
    (finBasisOfFinrankEq ℝ (CSpace 2) (finrank_cspace 2)).orientation
  obtain ⟨X, hX⟩ := exists_restrict_eq_zero hd hn o P
  refine ⟨.image (finrank_cspace 2) o X, fun i => Form.ext fun y => ?_⟩
  obtain ⟨z, rfl⟩ := X.equivRange.surjective y
  exact congrArg (fun Q : Form (CSpace 2) (d i) => Q z) (hX i)

/-- The forms `Pᵢ` vanish on a common 4-dimensional subspace if and only if all `Pᵢ ∘ X` are zero
for a linear isometry `X : ℂ² → ℝⁿ`. -/
theorem exists_zero_space_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ∀ i, Form E (d i)) :
    (∃ V : Submodule ℝ E, finrank ℝ V = 4 ∧ ∀ i, ∀ y ∈ V, P i y = 0) ↔
      ∃ X : CSpace 2 →ₗᵢ[ℝ] E, ∀ i, (P i).comp X.toContinuousLinearMap = 0 := by
  constructor
  · rintro ⟨V, hV, h⟩
    have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
    have e : CSpace 2 ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ (CSpace 2)).equiv
      (stdOrthonormalBasis ℝ V) (finCongr ((finrank_cspace 2).trans hV.symm))
    exact ⟨V.subtypeₗᵢ.comp e.toLinearIsometry, fun i => Form.ext fun y => h i _ (e y).2⟩
  · rintro ⟨X, h⟩
    refine ⟨LinearMap.range X.toLinearMap,
      (LinearMap.finrank_range_of_inj X.injective).trans (finrank_cspace 2), ?_⟩
    rintro i _ ⟨y, rfl⟩
    exact congrArg (fun Q : Form (CSpace 2) (d i) => Q y) (h i)

/-- The skew operators of a Euclidean space of dimension `k` form a space of dimension
`k² - k(k+1)/2 = k(k-1)/2`. -/
theorem finrank_skew (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] :
    finrank ℝ U * (finrank ℝ U + 1) / 2 + finrank ℝ 𝔬(U) = finrank ℝ U * finrank ℝ U := by
  let e : (U →L[ℝ] U) ≃ₗ[ℝ] 𝔰(U) × 𝔬(U) := StarModule.decomposeProdAdjoint ℝ (U →L[ℝ] U)
  have h := e.finrank_eq
  rw [finrank_prod] at h
  have h1 : finrank ℝ (U →L[ℝ] U) = finrank ℝ U * finrank ℝ U := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq, finrank_linearMap]
  rw [← finrank_symmetric, ← h1, h]

/-- **Theorem B(ii), lower bound.** Let `d₁, …, dₘ` be odd and `n ≤ τ + 3`. The tuples of forms of
degrees `d₁, …, dₘ` on `ℝⁿ` that do not vanish on a common 4-dimensional subspace form an open dense
set. -/
theorem theorem_B_ii_lower (hd : ∀ i, Odd (d i)) (hn : n ≤ tau d + 3) :
    IsOpen {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) |
        ¬∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          finrank ℝ V = 4 ∧ ∀ i, ∀ y ∈ V, P i y = 0} ∧
      Dense {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) |
        ¬∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          finrank ℝ V = 4 ∧ ∀ i, ∀ y ∈ V, P i y = 0} := by
  have hrank (i : Fin m) : finrank ℝ (Form (CSpace 2) (d i)) = (d i + 3).choose 3 := by
    rw [← torusRank_two_odd (hd i), ← finrank_quotient_torus]
    have h0 : invariantForms (torusGroup 2) (d i) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun Q hQ => IsInvariant.eq_zero_of_odd (hd i) hQ
    rw [h0]
    exact (Submodule.quotEquivOfEqBot _ rfl).finrank_eq.symm
  have h := isOpen_dense_no_restriction (E := EuclideanSpace ℝ (Fin n))
    (⊥ : Submodule ℝ (∀ i, Form (CSpace 2) (d i))) (𝔥 := 𝔬(CSpace 2)) le_rfl (fun A _ Q hQ => by
      rw [Submodule.mem_bot] at hQ ⊢
      subst hQ
      rfl) (by
      have h1 := finrank_skew (CSpace 2)
      have h2 := four_mul_tau hd
      rw [finrank_bot, finrank_pi_fintype, finrank_euclideanSpace_fin]
      simp only [hrank]
      rw [finrank_cspace] at h1 ⊢
      omega)
  simp only [exists_zero_space_iff]
  simp only [Submodule.mem_bot, funext_iff] at h
  exact h

/-- **Theorem B(ii).** Let `d₁, …, dₘ` be odd and `τ = ¼ ∑ C(dᵢ + 3, 3)`. Any forms of degrees
`d₁, …, dₘ` on `ℝⁿ` vanish on a common 4-dimensional subspace if and only if `n ≥ τ + 4`. -/
theorem theorem_B_ii (hd : ∀ i, Odd (d i)) :
    (∀ P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i),
      ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        finrank ℝ V = 4 ∧ ∀ i, ∀ y ∈ V, P i y = 0) ↔ tau d + 4 ≤ n := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨P, hP⟩ := (theorem_B_ii_lower (n := n) hd (by omega)).2.nonempty
    exact hP (h P)
  · intro hn P
    obtain ⟨V, hV⟩ := theorem_B_ii_fields hd hn fun i => FormField.ofForm (P i) 4
    exact ⟨V.space, V.finrank_eq, fun i y hy =>
      congrArg (fun Q : Form V.space (d i) => Q ⟨y, hy⟩) (hV i)⟩

/-- The values after Theorem B: `m` cubic forms on `ℝⁿ` vanish on a common 4-dimensional subspace
if and only if `n ≥ 5m + 4`. -/
theorem tau_cubic (m : ℕ) : tau (fun _ : Fin m => 3) = 5 * m := by
  have h : (3 + 3).choose 3 = 20 := by decide
  simp [tau, h]
  omega

/-- The value `τ + 4 = 18` for one quintic form. -/
theorem tau_quintic : tau (fun _ : Fin 1 => 5) + 4 = 18 := by decide

end

end SymRestr
