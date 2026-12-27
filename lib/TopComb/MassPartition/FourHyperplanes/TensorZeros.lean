module

public import TopComb.MassPartition.FourHyperplanes.TensorForms

/-!
# The common zeros without the term `x₁x₂x₃`

For `τ = 0` the five equations of `IsCommonZero` hold for an orthonormal frame exactly when the
frame is the standard basis up to order and signs. The proof distinguishes how many of the first
coordinates of the four vectors are nonzero. The matrix `M` has no eigenvector orthogonal to `e₀`,
which excludes two and three nonzero first coordinates; the quartic equation excludes four.

## Main results

* `mForm_frame_ne_zero`: `M` has no eigenvector orthogonal to `e₀`.
* `IsCommonZero.exists_eq_single`: for `τ = 0` each vector of a common zero is `±eₐ` for some `a`.
* `isCommonZero_zero_iff`: the common zeros for `τ = 0`.

From the formalization of arXiv:2608.23312.
-/

@[expose] public section

noncomputable section

namespace TopComb.MassPartition.FourHyperplanes

open Function

variable {q : Fin 4 → E 4}

/-! ### Orthonormal frames in coordinates -/

private theorem inner_eq_sum (x y : E 4) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
  ring

/-- Expansion of a vector in an orthonormal frame. -/
theorem sum_inner_smul_frame (hq : Orthonormal ℝ q) (x : E 4) :
    ∑ i, inner ℝ (q i) x • q i = x := by
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range q) :=
    (hq.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  simpa [OrthonormalBasis.repr_apply_apply] using (OrthonormalBasis.mk hq hs).sum_repr x

/-- The rows of an orthonormal frame are orthonormal. -/
theorem sum_mul_frame (hq : Orthonormal ℝ q) (a b : Fin 4) :
    ∑ i, q i a * q i b = if a = b then 1 else 0 := by
  have h := congrArg (fun x : E 4 => x b) (sum_inner_smul_frame hq (EuclideanSpace.single a 1))
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply] at h
  rw [h]
  simp only [eq_comm]

/-- The bilinear form of `M` against a basis vector, expanded in an orthonormal frame. -/
theorem mForm_single_eq_sum (hq : Orthonormal ℝ q) (x : E 4) (a : Fin 4) :
    mForm x (EuclideanSpace.single a 1) = ∑ i, q i a * mForm x (q i) := by
  conv_lhs => rw [← sum_inner_smul_frame hq (EuclideanSpace.single a 1)]
  simp only [Fin.sum_univ_four, mForm_add_right, mForm_smul_right,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]

/-- The coordinate `a` of the eigenvector equation `M (q l) = m (q l)` with `m = mForm (q l) (q l)`,
if the terms of the other vectors in the expansion of the coordinate `a` are zero. -/
theorem mForm_single_eq_mul (hq : Orthonormal ℝ q) (l a : Fin 4)
    (h : ∀ k, k ≠ l → q k a * mForm (q l) (q k) = 0) :
    mForm (q l) (EuclideanSpace.single a 1) = q l a * mForm (q l) (q l) := by
  rw [mForm_single_eq_sum hq, Finset.sum_eq_single l (fun k _ hk => h k hk) (by simp)]

theorem mForm_single_zero (x : E 4) :
    mForm x (EuclideanSpace.single 0 1) = x 1 + x 2 + x 3 := by
  simp [mForm]

theorem mForm_single_one (x : E 4) : mForm x (EuclideanSpace.single 1 1) = x 0 + x 1 := by
  simp [mForm]

theorem mForm_single_two (x : E 4) : mForm x (EuclideanSpace.single 2 1) = x 0 + 2 * x 2 := by
  simp [mForm]

theorem mForm_single_three (x : E 4) : mForm x (EuclideanSpace.single 3 1) = x 0 + 4 * x 3 := by
  simp [mForm]

/-- At most one of three numbers `v₁, v₂, v₃` with `λv₁ = v₁`, `λv₂ = 2v₂`, `λv₃ = 4v₃` is
nonzero. -/
theorem two_eq_zero_of_eigen {v₁ v₂ v₃ m : ℝ} (h1 : v₁ = v₁ * m) (h2 : 2 * v₂ = v₂ * m)
    (h3 : 4 * v₃ = v₃ * m) : v₁ = 0 ∧ v₂ = 0 ∨ v₁ = 0 ∧ v₃ = 0 ∨ v₂ = 0 ∧ v₃ = 0 := by
  have h1' : v₁ = 0 ∨ m = 1 := by
    rcases mul_eq_zero.1 (show v₁ * (m - 1) = 0 by linarith) with h | h
    exacts [.inl h, .inr (by linarith)]
  have h2' : v₂ = 0 ∨ m = 2 := by
    rcases mul_eq_zero.1 (show v₂ * (m - 2) = 0 by linarith) with h | h
    exacts [.inl h, .inr (by linarith)]
  have h3' : v₃ = 0 ∨ m = 4 := by
    rcases mul_eq_zero.1 (show v₃ * (m - 4) = 0 by linarith) with h | h
    exacts [.inl h, .inr (by linarith)]
  rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> rcases h3' with h3' | h3' <;>
    first
    | tauto
    | (exfalso; linarith)

/-- `M` has no eigenvector orthogonal to `e₀`: a vector of an orthonormal frame with first
coordinate zero is not an eigenvector, so `M (q l)` is not orthogonal to all other vectors. -/
theorem mForm_frame_ne_zero (hq : Orthonormal ℝ q) {l : Fin 4} (hl : q l 0 = 0) :
    ∃ k, k ≠ l ∧ mForm (q l) (q k) ≠ 0 := by
  by_contra! hcon
  have h := fun a => mForm_single_eq_mul hq l a fun k hk => by rw [hcon k hk, mul_zero]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rw [mForm_single_zero, hl, zero_mul] at h0
  rw [mForm_single_one, hl, zero_add] at h1
  rw [mForm_single_two, hl, zero_add] at h2
  rw [mForm_single_three, hl, zero_add] at h3
  have hn : inner ℝ (q l) (q l) = 1 := by simp [hq.1 l]
  rw [inner_eq_sum, hl] at hn
  rcases two_eq_zero_of_eigen h1 h2 h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h0 hn <;>
    simp only [add_zero, zero_add] at h0 <;> rw [h0] at hn <;> norm_num at hn

/-! ### The equations for `τ = 0` -/

/-- The cubic equation for `τ = 0`. -/
theorem IsCommonZero.sum_mul_mForm (h : IsCommonZero 0 q) {i j k : Fin 4} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    q i 0 * mForm (q j) (q k) + q j 0 * mForm (q i) (q k) + q k 0 * mForm (q i) (q j) = 0 := by
  have := h.cubicForm_eq_zero hij hik hjk
  simp only [cubicForm, zero_mul, add_zero] at this
  linarith

/-- The quartic equation. -/
theorem IsCommonZero.sum_nForm_mul (h : IsCommonZero 0 q) {i j k l : Fin 4} (hij : i ≠ j)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    nForm (q i) (q j) * nForm (q k) (q l) + nForm (q i) (q k) * nForm (q j) (q l) +
      nForm (q i) (q l) * nForm (q j) (q k) = 0 := by
  have := (quarticForm_eq_of_distinct q hij hik hil hjk hjl hkl).trans h.2.2.2.2
  simp only [quarticForm] at this
  linarith

/-- Not all four first coordinates are nonzero. -/
theorem IsCommonZero.exists_coord_zero_eq_zero (h : IsCommonZero 0 q) : ∃ i, q i 0 = 0 := by
  by_contra! hc
  have hy : ∀ i j, ∃ y, mForm (q i) (q j) = q i 0 * q j 0 * y := fun i j =>
    ⟨mForm (q i) (q j) / (q i 0 * q j 0), by field_simp [hc i, hc j]⟩
  choose y hy using hy
  have h3 : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k → y j k + y i k + y i j = 0 := by
    intro i j k hij hik hjk
    have := h.sum_mul_mForm hij hik hjk
    rw [hy, hy, hy] at this
    have hne := mul_ne_zero (mul_ne_zero (hc i) (hc j)) (hc k)
    apply (mul_eq_zero.1 _).resolve_left hne
    linear_combination this
  have e0 := h3 (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)
  have e1 := h3 (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide)
  have e2 := h3 (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)
  have e3 := h3 (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have h4 := h.sum_nForm_mul (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  simp only [nForm, hy] at h4
  have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero (hc 0) (hc 1)) (hc 2)) (hc 3)
  have h5 : (1 + y 0 1) * (1 + y 2 3) + (1 + y 0 2) * (1 + y 1 3) +
      (1 + y 0 3) * (1 + y 1 2) = 0 := by
    apply (mul_eq_zero.1 _).resolve_left hne
    linear_combination h4
  have a1 : y 2 3 = y 0 1 := by linarith
  have a2 : y 1 3 = y 0 2 := by linarith
  have a3 : y 1 2 = y 0 3 := by linarith
  rw [a1, a2, a3] at h5
  rw [a1, a2, a3] at e0
  nlinarith [sq_nonneg (y 0 1), sq_nonneg (y 0 2), sq_nonneg (y 0 3)]

/-- If one first coordinate is zero, then a second one is zero. -/
theorem IsCommonZero.coord_mul_eq_zero (h : IsCommonZero 0 q) (hq : Orthonormal ℝ q)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) (hl : q l 0 = 0) (hi : q i 0 ≠ 0) (hj : q j 0 ≠ 0) : q k 0 = 0 := by
  by_contra hk
  have e1 := h.sum_mul_mForm hij hil hjl
  have e2 := h.sum_mul_mForm hik hil hkl
  have e3 := h.sum_mul_mForm hjk hjl hkl
  rw [hl, zero_mul, add_zero] at e1 e2 e3
  have hm : mForm (q i) (q l) = 0 := by
    apply (mul_eq_zero.1 _).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hj) hk)
    linear_combination q k 0 * e1 + q j 0 * e2 - q i 0 * e3
  rw [hm, mul_zero, add_zero] at e1 e2
  have hm1 := (mul_eq_zero.1 e1).resolve_left hi
  have hm2 := (mul_eq_zero.1 e2).resolve_left hi
  obtain ⟨m, hml, hne⟩ := mForm_frame_ne_zero hq hl
  rw [mForm_comm] at hne
  have : m = i ∨ m = j ∨ m = k ∨ m = l := by
    clear * - hij hik hil hjk hjl hkl
    omega
  rcases this with rfl | rfl | rfl | rfl
  exacts [hne hm, hne hm1, hne hm2, hml rfl]

/-- If two first coordinates are zero, then a third one is zero. -/
theorem IsCommonZero.coord_eq_zero_or (h : IsCommonZero 0 q) (hq : Orthonormal ℝ q)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) (hk : q k 0 = 0) (hl : q l 0 = 0) (hi : q i 0 ≠ 0) : q j 0 = 0 := by
  by_contra hj
  have e1 := h.sum_mul_mForm hik hil hkl
  have e2 := h.sum_mul_mForm hij hik hjk
  have e3 := h.sum_mul_mForm hij hil hjl
  have e4 := h.sum_nForm_mul hij hik hil hjk hjl hkl
  simp only [nForm, hk, hl, zero_mul, mul_zero, add_zero] at e1 e2 e3 e4
  have hkl0 := (mul_eq_zero.1 e1).resolve_left hi
  rw [hkl0, mul_zero, zero_add] at e4
  have hcase : mForm (q i) (q k) = 0 ∨ mForm (q i) (q l) = 0 := by
    apply mul_eq_zero.1
    apply (mul_eq_zero.1 _).resolve_left (mul_ne_zero two_ne_zero hj)
    linear_combination mForm (q i) (q k) * e3 + mForm (q i) (q l) * e2 - q i 0 * e4
  have hall : ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by
    clear * - hij hik hil hjk hjl hkl
    omega
  rcases hcase with h0 | h0
  · rw [h0, mul_zero, add_zero] at e2
    have h1 := (mul_eq_zero.1 e2).resolve_left hi
    obtain ⟨m, hmk, hne⟩ := mForm_frame_ne_zero hq hk
    rcases hall m with rfl | rfl | rfl | rfl
    exacts [hne ((mForm_comm _ _).trans h0), hne ((mForm_comm _ _).trans h1), hmk rfl, hne hkl0]
  · rw [h0, mul_zero, add_zero] at e3
    have h1 := (mul_eq_zero.1 e3).resolve_left hi
    obtain ⟨m, hml, hne⟩ := mForm_frame_ne_zero hq hl
    rcases hall m with rfl | rfl | rfl | rfl
    exacts [hne ((mForm_comm _ _).trans h0), hne ((mForm_comm _ _).trans h1),
      hne ((mForm_comm _ _).trans hkl0), hml rfl]

/-- Exactly one of the four vectors has a nonzero first coordinate. -/
theorem IsCommonZero.exists_forall_coord_eq_zero (h : IsCommonZero 0 q) (hq : Orthonormal ℝ q) :
    ∃ i, q i 0 ≠ 0 ∧ ∀ j, j ≠ i → q j 0 = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, q i 0 ≠ 0 := by
    by_contra! hc
    simpa [hc] using sum_mul_frame hq 0 0
  refine ⟨i, hi, ?_⟩
  obtain ⟨l, hl⟩ := h.exists_coord_zero_eq_zero
  have hil : i ≠ l := by rintro rfl; exact hi hl
  intro j hji
  by_contra hj
  have hjl : j ≠ l := by rintro rfl; exact hj hl
  obtain ⟨k, hik, hjk, hkl⟩ : ∃ k, i ≠ k ∧ j ≠ k ∧ k ≠ l := by
    clear * -
    decide +revert
  exact hj (h.coord_eq_zero_or hq hji.symm hik hil hjk hjl hkl
    (h.coord_mul_eq_zero hq hji.symm hik hil hjk hjl hkl hl hi hj) hl hi)

/-- A unit vector with a single nonzero coordinate is a basis vector up to sign. -/
theorem eq_single_or_eq_neg_single {x : E 4} (hx : ‖x‖ = 1) {a : Fin 4}
    (h : ∀ b, b ≠ a → x b = 0) :
    x = EuclideanSpace.single a 1 ∨ x = -EuclideanSpace.single a 1 := by
  have hxa : x = EuclideanSpace.single a (x a) := by
    ext b
    by_cases hb : b = a
    · subst hb; simp
    · simp [h b hb, hb]
  have hn : |x a| = 1 := by
    rw [hxa] at hx
    simpa using hx
  rcases (abs_eq zero_le_one).1 hn with h1 | h1 <;> rw [h1] at hxa
  · exact .inl hxa
  · refine .inr (hxa.trans ?_)
    ext b
    by_cases hb : b = a <;> simp [hb]

/-- For `τ = 0`, each vector of a common zero is a basis vector up to sign. -/
theorem IsCommonZero.exists_eq_single (h : IsCommonZero 0 q) (hq : Orthonormal ℝ q) (j : Fin 4) :
    ∃ a, q j = EuclideanSpace.single a 1 ∨ q j = -EuclideanSpace.single a 1 := by
  obtain ⟨i, hi, hc⟩ := h.exists_forall_coord_eq_zero hq
  have hrow : ∀ a, a ≠ 0 → q i a = 0 := by
    intro a ha
    have hs := sum_mul_frame hq 0 a
    rw [ite_eq_right ha.symm, Finset.sum_eq_single i (fun k _ hk => by rw [hc k hk, zero_mul])
      (by simp)] at hs
    exact (mul_eq_zero.1 hs).resolve_left hi
  by_cases hji : j = i
  · subst hji
    exact ⟨0, eq_single_or_eq_neg_single (hq.1 j) hrow⟩
  have hj := hc j hji
  have hm : ∀ k, k ≠ j → k ≠ i → mForm (q j) (q k) = 0 := by
    intro k hkj hki
    have e := h.sum_mul_mForm (Ne.symm hji) (Ne.symm hki) (Ne.symm hkj)
    rw [hj, hc k hki, zero_mul, zero_mul, add_zero, add_zero] at e
    exact (mul_eq_zero.1 e).resolve_left hi
  have hs := fun a (ha : a ≠ 0) => mForm_single_eq_mul hq j a fun k hk => by
    by_cases hki : k = i
    · rw [hki, hrow a ha, zero_mul]
    · rw [hm k hk hki, mul_zero]
  have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  rw [mForm_single_one, hj, zero_add] at h1
  rw [mForm_single_two, hj, zero_add] at h2
  rw [mForm_single_three, hj, zero_add] at h3
  rcases two_eq_zero_of_eigen h1 h2 h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨3, eq_single_or_eq_neg_single (hq.1 j) fun c hc => by fin_cases c <;> simp_all⟩
  · exact ⟨2, eq_single_or_eq_neg_single (hq.1 j) fun c hc => by fin_cases c <;> simp_all⟩
  · exact ⟨1, eq_single_or_eq_neg_single (hq.1 j) fun c hc => by fin_cases c <;> simp_all⟩

/-- For `τ = 0` the standard basis is a common zero. -/
theorem isCommonZero_zero_single : IsCommonZero 0 fun i => EuclideanSpace.single i (1 : ℝ) := by
  simp [IsCommonZero, cubicForm, quarticForm, nForm, mForm]

/-- The common zeros on orthonormal frames for `τ = 0` are the signed permutations of the
standard basis. First lemma of Section 3 of arXiv:2608.23312. -/
theorem isCommonZero_zero_iff (hq : Orthonormal ℝ q) :
    IsCommonZero 0 q ↔ ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ),
      (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i, q i = s i • EuclideanSpace.single (σ i) 1 := by
  constructor
  · intro h
    have hs : ∀ j, ∃ (a : Fin 4) (s : ℝ), (s = 1 ∨ s = -1) ∧
        q j = s • EuclideanSpace.single a 1 := by
      intro j
      obtain ⟨a, ha | ha⟩ := h.exists_eq_single hq j
      · exact ⟨a, 1, .inl rfl, by rw [ha, one_smul]⟩
      · exact ⟨a, -1, .inr rfl, by rw [ha, neg_one_smul]⟩
    choose a s hs ha using hs
    have hinj : Injective a := by
      intro i j hij
      by_contra hne
      have h0 : inner ℝ (q i) (q j) = 0 := hq.2 hne
      rw [ha i, ha j, hij] at h0
      rcases hs i with h1 | h1 <;> rcases hs j with h2 | h2 <;> simp [h1, h2] at h0
    exact ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.1 hinj), s, hs, ha⟩
  · rintro ⟨σ, s, -, h⟩
    rw [funext h]
    exact isCommonZero_zero_single.smul_perm s σ

end TopComb.MassPartition.FourHyperplanes
