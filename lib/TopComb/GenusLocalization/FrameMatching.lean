module

public import TopComb.CircleSigns.SignLemma
public import TopComb.GenusLocalization.FixedFrames
public import TopComb.StageTangent.LocalClass

/-!
# The comparison of the weights at two fixed points

Let `w = z²` be an element of finite order of the circle, and let `P` be the set of the `i` with
`Im wⁱ < 0`. The weights `m_j = ± k_j` of a weight frame at a fixed point, where the sign is
negative for `k_j ∈ P`, have `Im w^{m_j} ≥ 0`.

* `TopComb.GenusLocalization.exists_perm_of_intertwine`: if two rotations of `ℂ^q` by numbers with
  nonnegative imaginary part are conjugate by a real linear operator, then the numbers agree up to
  a permutation;
* `TopComb.GenusLocalization.IsTangentFrame.exists_perm`: two frames at the ends of a path of
  fixed points of `w` can be numbered such that `w^{m_j} = w^{m'_j}`;
* `TopComb.GenusLocalization.prod_signOf_eq`: the products of the signs `ε_j` with
  `z^{k_j} = ε_j ν(w^{k_j})` at the two points agree if and only if the sum of the numbers
  `n_j = (m'_j - m_j) / r` is even.
-/

@[expose] public section

noncomputable section

open Module Set unitInterval
open scoped Manifold ContDiff ComplexConjugate Finset

namespace TopComb.GenusLocalization

open CircleSigns StageTangent StageLocalization

/-! ### Conjugate rotations -/

section Perm

variable {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator `(D - c) (D - c̄)` for the rotation `D` by the numbers `η_j`. -/
def quadMap (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (η : Fin q → ℂ) (c : ℂ) :
    ((Fin q → ℂ) × F) →ₗ[ℝ] (Fin q → ℂ) × F :=
  (diagMap η 1 ∘L diagMap η 1 - (2 * c.re) • diagMap η 1 +
    Complex.normSq c • .id ℝ _ : _ →L[ℝ] _).toLinearMap

theorem quadMap_apply (η : Fin q → ℂ) (c : ℂ) (v : (Fin q → ℂ) × F) :
    quadMap F η c v = diagMap η 1 (diagMap η 1 v) - (2 * c.re) • diagMap η 1 v +
      Complex.normSq c • v := rfl

theorem quadMap_fst (η : Fin q → ℂ) (c : ℂ) (v : (Fin q → ℂ) × F) (j : Fin q) :
    (quadMap F η c v).1 j = (η j - c) * (η j - conj c) * v.1 j := by
  rw [quadMap_apply]
  change η j * (η j * v.1 j) - ((2 * c.re : ℝ) : ℂ) * (η j * v.1 j) +
    (Complex.normSq c : ℂ) * v.1 j = _
  have h₁ := Complex.mul_conj c
  have h₂ := Complex.add_conj c
  rw [← h₁, ← h₂]
  ring

/-- The kernel of `(D - c) (D - c̄)` consists of the vectors whose coordinates with `η_j ≠ c` are
zero, if `η_j` and `c` have nonnegative imaginary parts. -/
theorem mem_ker_quadMap [Subsingleton F] {η : Fin q → ℂ} (him : ∀ j, 0 ≤ (η j).im) {c : ℂ}
    (hc : 0 ≤ c.im) {v : (Fin q → ℂ) × F} :
    v ∈ LinearMap.ker (quadMap F η c) ↔ ∀ j, η j ≠ c → v.1 j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h j hj
    have h₁ := quadMap_fst η c v j
    rw [h] at h₁
    have h₂ : η j - conj c ≠ 0 := fun h₂ ↦ hj (by
      have h₃ := sub_eq_zero.1 h₂
      have h₄ := him j
      rw [h₃, Complex.conj_im] at h₄
      rw [h₃, Complex.conj_eq_iff_im]
      linarith)
    exact (mul_eq_zero.1 h₁.symm).resolve_left (mul_ne_zero (sub_ne_zero.2 hj) h₂)
  · intro h
    refine Prod.ext (funext fun j ↦ ?_) (Subsingleton.elim _ _)
    rw [quadMap_fst]
    by_cases hj : η j = c
    · rw [hj, sub_self, zero_mul, zero_mul]
      rfl
    · rw [h j hj, mul_zero]
      rfl

theorem finrank_ker_quadMap [Subsingleton F] {η : Fin q → ℂ} (him : ∀ j, 0 ≤ (η j).im) {c : ℂ}
    (hc : 0 ≤ c.im) : finrank ℝ (LinearMap.ker (quadMap F η c)) =
      2 * Nat.card {j // η j = c} := by
  classical
  let e : LinearMap.ker (quadMap F η c) ≃ₗ[ℝ] ({j // η j = c} → ℂ) :=
    { toFun := fun v j ↦ v.1.1 j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨(fun j ↦ if h : η j = c then z ⟨j, h⟩ else 0, 0),
        (mem_ker_quadMap him hc).2 fun j hj ↦ dite_eq_right hj⟩
      left_inv := fun v ↦ Subtype.ext (Prod.ext (funext fun j ↦ by
        by_cases h : η j = c
        · exact dite_eq_left h
        · exact (dite_eq_right h).trans ((mem_ker_quadMap him hc).1 v.2 j h).symm)
          (Subsingleton.elim _ _))
      right_inv := fun z ↦ funext fun j ↦ dite_eq_left j.2 }
  rw [e.finrank_eq, finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-- **Conjugate rotations.** If a real linear isomorphism of `ℂ^q` carries the multiplication by the
numbers `η_j` to the multiplication by the numbers `η'_j`, and if all these numbers have nonnegative
imaginary parts, then they agree up to a permutation. -/
theorem exists_perm_of_intertwine [Subsingleton F] {η η' : Fin q → ℂ}
    (him : ∀ j, 0 ≤ (η j).im) (him' : ∀ j, 0 ≤ (η' j).im)
    (L : ((Fin q → ℂ) × F) ≃ₗ[ℝ] (Fin q → ℂ) × F)
    (hL : ∀ v, L (diagMap η 1 v) = diagMap η' 1 (L v)) :
    ∃ ρ : Equiv.Perm (Fin q), ∀ j, η' (ρ j) = η j := by
  have key (c : ℂ) : Nonempty ({j // η j = c} ≃ {j // η' j = c}) := by
    by_cases hc : 0 ≤ c.im
    · have hq (v) : L (quadMap F η c v) = quadMap F η' c (L v) := by
        rw [quadMap_apply, quadMap_apply, map_add, map_sub, map_smul, map_smul, hL, hL]
      have h₁ : (LinearMap.ker (quadMap F η c)).map L.toLinearMap =
          LinearMap.ker (quadMap F η' c) := by
        ext v
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact (hq v).symm.trans ((congrArg L hv).trans (map_zero L))
        · refine fun hv ↦ ⟨L.symm v, L.injective ?_, L.apply_symm_apply v⟩
          rw [hq, L.apply_symm_apply, map_zero]
          exact hv
      have h₂ := (L.submoduleMap (LinearMap.ker (quadMap F η c))).finrank_eq
      rw [h₁, finrank_ker_quadMap him hc, finrank_ker_quadMap him' hc] at h₂
      exact Finite.card_eq.1 (by omega)
    · have h₁ {η : Fin q → ℂ} (h : ∀ j, 0 ≤ (η j).im) : IsEmpty {j // η j = c} :=
        ⟨fun j ↦ hc (j.2 ▸ h j)⟩
      have := h₁ him
      have := h₁ him'
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  exact ⟨Equiv.ofFiberEquiv fun c ↦ (key c).some, fun j ↦ Equiv.ofFiberEquiv_map _ j⟩

end Perm

/-! ### Frames at the ends of a path -/

section Frames

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M] [IsManifold IM 1 M] {E : CircleBundle M n}
  {T : TangentModel IM E} {P : Set ℕ} {q : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A permutation of the coordinates of a weight frame. -/
theorem IsTangentFrame.permute {p : M} {k : Fin q → ℕ} {b : Fin q → EuclideanSpace ℂ (Fin n)}
    {e : ((Fin q → ℂ) × F) ≃L[ℝ] EM} (h : IsTangentFrame T p P k b e)
    (ρ : Equiv.Perm (Fin q)) : ∃ e' : ((Fin q → ℂ) × F) ≃L[ℝ] EM,
      IsTangentFrame T p P (k ∘ ρ) (b ∘ ρ) e' := by
  let R : ((Fin q → ℂ) × F) ≃L[ℝ] (Fin q → ℂ) × F :=
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℂ) ρ).prodCongr (.refl ℝ F)
  have hR (v : (Fin q → ℂ) × F) (j) : (R v).1 (ρ j) = v.1 j :=
    Equiv.piCongrLeft_apply_apply (P := fun _ ↦ ℂ) ρ v.1 j
  refine ⟨R.trans e, ⟨⟨h.isWeightFrame.smul_eq, fun c v ↦ ?_⟩, fun i hi v ↦ ?_⟩⟩
  · refine (h.isWeightFrame.dAct_apply c (R v)).trans (congrArg e
      (Prod.ext (funext fun j ↦ ?_) rfl))
    obtain ⟨j, rfl⟩ := ρ.surjective j
    change ((c ^ signWeight P (k (ρ j)) : Circle) : ℂ) * (R v).1 (ρ j) = _
    rw [hR]
    exact (hR (fun j ↦ ((c ^ signWeight P ((k ∘ ρ) j) : Circle) : ℂ) * v.1 j, v.2) j).symm
  · refine (h.coordProj_map i hi (R v)).trans ?_
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp ρ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR]
    rfl

/-- The numbers `w^{m_j}`, where the sign of the weight `m_j = ± k_j` is negative for the `k` with
`Im wᵏ < 0`, have nonnegative imaginary parts. -/
theorem im_signWeight_nonneg {w : Circle} (hP : ∀ i, i ∈ P ↔ ((w ^ i : Circle) : ℂ).im < 0)
    (i : ℕ) : 0 ≤ ((w ^ signWeight P i : Circle) : ℂ).im := by
  rw [signWeight]
  split_ifs with h
  · rw [zpow_neg, Circle.coe_inv_eq_conj, Complex.conj_im, zpow_natCast]
    linarith [(hP i).1 h]
  · rw [zpow_natCast]
    exact not_lt.1 ((hP i).not.1 h)

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
  [ContMDiffConstSMul IM ∞ Circle M] [ContMDiffSMul (𝓡 1) IM ∞ Circle M]
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {A : Set M}

/-- **The eigenvalues at two fixed points.** Two weight frames at the ends of a path of fixed points
of `w` can be numbered such that the numbers `w^{m_j}` agree. -/
theorem IsTangentFrame.exists_perm [Subsingleton F] (θ : TangentFraming IM A V W) {w : Circle}
    (hw : IsOfFinOrder w) (hP : ∀ i, i ∈ P ↔ ((w ^ i : Circle) : ℂ).im < 0) {γ : I → M}
    (hγ : Continuous γ) (hγw : ∀ s, w • γ s = γ s) (hγA : ∀ s, γ s ∈ A) {k k' : Fin q → ℕ}
    {b b' : Fin q → EuclideanSpace ℂ (Fin n)} {e e' : ((Fin q → ℂ) × F) ≃L[ℝ] EM}
    (he : IsTangentFrame T (γ 0) P k b e) (he' : IsTangentFrame T (γ 1) P k' b' e') :
    ∃ ρ : Equiv.Perm (Fin q), ∀ j, w ^ signWeight P (k' (ρ j)) = w ^ signWeight P (k j) := by
  obtain ⟨-, h, -, -, -, -, -, -, -, hb, hhw, -⟩ := exists_transport θ hw hγ hγw hγA
  let L : ((Fin q → ℂ) × F) ≃ₗ[ℝ] (Fin q → ℂ) × F :=
    (e.toLinearEquiv.trans (LinearEquiv.ofBijective (h 1).toLinearMap (hb 1))).trans
      e'.symm.toLinearEquiv
  have hL (v) : e' (L v) = h 1 (e v) := e'.apply_symm_apply _
  obtain ⟨ρ, hρ⟩ := exists_perm_of_intertwine (F := F)
    (fun j ↦ im_signWeight_nonneg hP (k j)) (fun j ↦ im_signWeight_nonneg hP (k' j)) L
      fun v ↦ e'.injective (by
    have h₁ := (he.isWeightFrame.dAct_apply w v).symm
    have h₂ := (he'.isWeightFrame.dAct_apply w (L v)).symm
    have h₃ (k : Fin q → ℕ) (v : (Fin q → ℂ) × F) :
        diagMap (fun j ↦ ((w ^ signWeight P (k j) : Circle) : ℂ)) 1 v =
          (fun j ↦ ((w ^ signWeight P (k j) : Circle) : ℂ) * v.1 j, v.2) :=
      Prod.ext rfl (one_smul ℝ v.2)
    rw [h₃ k, h₃ k', hL, h₁, h₂, hL, hhw])
  exact ⟨ρ, fun j ↦ Circle.coe_injective (hρ j)⟩

end Frames

/-! ### The signs -/

section Signs

/-- The sign `ε` with `zⁱ = ε ν(wⁱ)` is also the sign for the weight `-i` if `wⁱ ≠ -1`. -/
theorem signOf_eq_signWeight {z : Circle} {P : Set ℕ}
    (hP : ∀ i, i ∈ P ↔ (((z ^ 2) ^ i : Circle) : ℂ).im < 0) (i : ℕ) :
    signOf z i = ((z ^ signWeight P i : Circle) : ℂ) *
      ((rootOf ((z ^ 2) ^ signWeight P i))⁻¹ : ℂˣ) := by
  rw [signWeight]
  split_ifs with h
  · have h₁ : (z ^ 2) ^ i ≠ -1 := fun h₁ ↦ by
      have h₂ := (hP i).1 h
      rw [h₁, Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero] at h₂
      exact lt_irrefl _ h₂
    have h₂ := signOf_mul_self z i
    have h₃ : signOf z i * (((z ^ (-(i : ℤ)) : Circle) : ℂ) *
        ((rootOf ((z ^ 2) ^ (-(i : ℤ))))⁻¹ : ℂˣ)) = 1 := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, rootOf_inv h₁, inv_inv, signOf,
        mul_mul_mul_comm, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul,
        Units.inv_mul]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h₂) (h₂.trans h₃.symm)
  · rw [zpow_natCast, zpow_natCast]
    rfl

/-- **The products of the signs at two fixed points.** Let `z² = exp(2 π i u / r)` with `u` odd and
prime to `r`, let `m_j` and `m'_j = m_j + r n_j` be the weights at two fixed points, and let the sum
of the `n_j` be even in the case that `r` is odd. Then the products of the signs agree if this sum
is even, and they are opposite otherwise. -/
theorem prod_signOf_eq {z : Circle} {r : ℕ} (hr : 0 < r) {u : ℤ} (hu : Odd u)
    (hz : z ^ 2 = Circle.exp (2 * Real.pi * (u / r))) {P : Set ℕ}
    (hP : ∀ i, i ∈ P ↔ (((z ^ 2) ^ i : Circle) : ℂ).im < 0) {q : ℕ} {k k' : Fin q → ℕ}
    {n : Fin q → ℤ} (hn : ∀ j, signWeight P (k' j) - signWeight P (k j) = r * n j)
    (hodd : Odd r → Even (∑ j, n j)) :
    ∏ j, signOf z (k' j) =
      (if Even (∑ j, n j) then 1 else -1) * ∏ j, signOf z (k j) := by
  have hr₀ : (r : ℝ) ≠ 0 := by positivity
  have hwr : (z ^ 2) ^ r = 1 := by
    rw [hz, ← Circle.exp_nsmul]
    refine Circle.exp_eq_one.2 ⟨u, ?_⟩
    rw [nsmul_eq_mul]
    field_simp
  have h₁ (j) : signOf z (k' j) = ((z ^ (r * n j) : Circle) : ℂ) * signOf z (k j) := by
    have h₂ : signWeight P (k' j) = r * n j + signWeight P (k j) := by linarith [hn j]
    have h₃ : (z ^ 2) ^ signWeight P (k' j) = (z ^ 2) ^ signWeight P (k j) := by
      rw [h₂, zpow_add, zpow_mul, zpow_natCast, hwr, one_zpow, one_mul]
    rw [signOf_eq_signWeight hP, signOf_eq_signWeight hP, h₃, h₂, zpow_add, Circle.coe_mul,
      mul_assoc]
  rw [Finset.prod_congr rfl fun j _ ↦ h₁ j, Finset.prod_mul_distrib]
  congr 1
  have h₂ : ∏ j, ((z ^ (r * n j) : Circle) : ℂ) = (((z ^ r) ^ (∑ j, n j) : Circle) : ℂ) := by
    refine (map_prod Circle.coeHom (fun j ↦ z ^ (r * n j)) Finset.univ).symm.trans ?_
    change ((∏ j, z ^ (r * n j) : Circle) : ℂ) = _
    refine congrArg (fun c : Circle ↦ (c : ℂ)) ?_
    rw [Finset.prod_congr rfl fun j _ ↦ show z ^ (r * n j) = (z ^ r) ^ n j by
      rw [zpow_mul, zpow_natCast]]
    generalize (Finset.univ : Finset (Fin q)) = S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
  rw [h₂]
  have h₃ : (z ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hwr]
  split_ifs with h
  · obtain ⟨l, hl⟩ := h
    rw [hl, ← two_mul, zpow_mul, zpow_ofNat, h₃, one_zpow, Circle.coe_one]
  · obtain ⟨l, hl⟩ := Int.not_even_iff_odd.1 h
    rw [hl, zpow_add, zpow_mul, zpow_ofNat, h₃, one_zpow, one_mul, zpow_one]
    obtain ⟨s, hs⟩ : Even r := Nat.not_odd_iff_even.1 fun h' ↦ h (hodd h')
    have h₄ : z ^ r = Circle.exp (Real.pi * u) := by
      have h₅ : z ^ r = (z ^ 2) ^ s := by rw [← pow_mul, hs, two_mul]
      rw [h₅, hz, ← Circle.exp_nsmul, nsmul_eq_mul]
      congr 1
      have h₆ : (r : ℝ) = 2 * s := by rw [hs]; push_cast; ring
      rw [h₆] at hr₀ ⊢
      have : (s : ℝ) ≠ 0 := right_ne_zero_of_mul hr₀
      field_simp
    obtain ⟨t, ht⟩ := hu
    rw [h₄, Circle.coe_exp, ht]
    push_cast
    rw [show (Real.pi * (2 * t + 1) : ℂ) * Complex.I = Real.pi * Complex.I + t * (2 * Real.pi *
      Complex.I) by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I]

end Signs

end TopComb.GenusLocalization
