module

public import TopComb.CubeIntersections.Monotonicity

/-!
# Intersection numbers of isometries

The sets `Ĥ(n, k)` of the numbers of vertices of the cube `{0, 1}^k` that are mapped to vertices by
a linear isometry `ℝ^k → ℝ^(n - k)`. They grow if `k` and `n - k` grow, where the step from
`(n, k) = (2k + 1, k)` to `(2k + 2, k + 1)` is not covered. If the image of an isometry has
codimension at least two, then one or two unit vectors orthogonal to the image can be added as
images of further unit vectors. After a generic rotation of these vectors no further vertices are
mapped to vertices.

## Main results

* `TopComb.CubeIntersections.isometrySizes_mono`: monotonicity.
* `TopComb.CubeIntersections.add_one_mem_isometrySizes`: `k + 1 ∈ Ĥ(n, k)` for `k ≥ 3` and
  `n ≥ 3k - 2`.
* `TopComb.CubeIntersections.three_mul_two_pow_mem_isometrySizes`,
  `three_mul_two_pow_mem_contractionSizes`: the numbers `3 ⬝ 2^(k - 3)`.

## References

* N. Melo, A. Winter, *Intersection patterns of linear subspaces with the hypercube*,
  J. Combin. Theory Ser. A 164 (2019), 60–71, arXiv:1712.01763
-/

@[expose] public section

open Finset Module

namespace TopComb.CubeIntersections

variable {ι κ : Type*} {n n' k k' t : ℕ}

/-! ### Adding a unit vector to the image -/

/-- The linear map with an additional coordinate of the domain, whose unit vector is mapped to
`b`. -/
def addMap (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (b : κ → ℝ) : (Option ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  L ∘ₗ LinearMap.funLeft ℝ ℝ some + (LinearMap.proj none).smulRight b

theorem addMap_apply (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (b : κ → ℝ) (v : Option ι → ℝ) :
    addMap L b v = L (v ∘ some) + v none • b := rfl

theorem cubeCount_addMap {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} {b : κ → ℝ}
    (h : ∀ v ∈ cubeVertices ι ℝ, L v + b ∉ cubeVertices κ ℝ) :
    cubeCount (addMap L b) = cubeCount L := by
  rw [cubeCount, cubeCount, ← Set.ncard_image_of_injective (cubeVertices ι ℝ ∩ _)
    (f := fun v (i : Option ι) ↦ i.elim 0 v) fun v w h ↦ funext fun i ↦ congr_fun h (some i)]
  congr 1
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : v ∘ some ∈ cubeVertices ι ℝ := fun i ↦ h1 _
    rw [Set.mem_preimage, addMap_apply] at h2
    rcases h1 none with h0 | h0
    · refine ⟨v ∘ some, ⟨h3, by simpa [h0] using h2⟩, ?_⟩
      ext (_ | i)
      exacts [h0.symm, rfl]
    · exact absurd (by simpa [h0] using h2) (h _ h3)
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro (_ | i)
      exacts [.inl rfl, h1 i]
    · rw [Set.mem_preimage, addMap_apply]
      simpa [Function.comp_def] using h2

variable [Fintype ι] [Fintype κ]

theorem isIsometric_iff {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} : IsIsometric L ↔ ∀ v, L v ⬝ᵥ L v = v ⬝ᵥ v := by
  simp only [IsIsometric, dotProduct, sq]

theorem IsIsometric.addMap {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} (hL : IsIsometric L) {b : κ → ℝ}
    (hb : b ⬝ᵥ b = 1) (h : ∀ v, L v ⬝ᵥ b = 0) : IsIsometric (addMap L b) := by
  rw [isIsometric_iff] at hL ⊢
  intro v
  rw [addMap_apply]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hL, h,
    dotProduct_comm b, hb]
  simp [dotProduct, Fintype.sum_option, add_comm]

/-- If the image of `L` has codimension at least two, then there are orthogonal unit vectors
`b` and `c` in its orthogonal complement such that no vertex of the cube has an image that differs
from a vertex by `b`, `c` or `b + c`. -/
theorem exists_generic_pair (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (h : Fintype.card ι + 2 ≤ Fintype.card κ) :
    ∃ b c : κ → ℝ, b ⬝ᵥ b = 1 ∧ c ⬝ᵥ c = 1 ∧ b ⬝ᵥ c = 0 ∧ (∀ v, L v ⬝ᵥ b = 0) ∧
      (∀ v, L v ⬝ᵥ c = 0) ∧ ∀ v ∈ cubeVertices ι ℝ, L v + b ∉ cubeVertices κ ℝ ∧
        L v + c ∉ cubeVertices κ ℝ ∧ L v + b + c ∉ cubeVertices κ ℝ := by
  -- an orthonormal pair in the orthogonal complement
  obtain ⟨a, f, ha, hf, haf, hLa, hLf⟩ : ∃ a f : κ → ℝ, a ⬝ᵥ a = 1 ∧ f ⬝ᵥ f = 1 ∧ a ⬝ᵥ f = 0 ∧
      (∀ v, L v ⬝ᵥ a = 0) ∧ ∀ v, L v ⬝ᵥ f = 0 := by
    let e := WithLp.linearEquiv 2 ℝ (κ → ℝ)
    let W := LinearMap.range (e.symm.toLinearMap ∘ₗ L)
    have h1 : finrank ℝ W ≤ Fintype.card ι := by
      simpa using LinearMap.finrank_range_le (e.symm.toLinearMap ∘ₗ L)
    have h2 := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at h2
    let B := stdOrthonormalBasis ℝ Wᗮ
    have hB (i j) : (B i : EuclideanSpace ℝ κ).ofLp ⬝ᵥ (B j : EuclideanSpace ℝ κ).ofLp =
        if i = j then 1 else 0 := by
      have := orthonormal_iff_ite.1 B.orthonormal j i
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at this
      simpa [eq_comm] using this
    have hL (i v) : L v ⬝ᵥ (B i : EuclideanSpace ℝ κ).ofLp = 0 := by
      have := Submodule.inner_left_of_mem_orthogonal (K := W) (u := e.symm (L v)) ⟨v, rfl⟩ (B i).2
      rw [EuclideanSpace.inner_eq_star_dotProduct] at this
      simpa [e] using this
    refine ⟨_, _, (hB ⟨0, by omega⟩ _).trans (ite_eq_left rfl),
      (hB ⟨1, by omega⟩ _).trans (ite_eq_left rfl), (hB _ _).trans (ite_eq_right (by simp)),
      hL _, hL _⟩
  -- a generic rotation of the pair
  let D : Set (κ → ℝ) := Set.image2 (fun v w ↦ w - L v) (cubeVertices ι ℝ) (cubeVertices κ ℝ)
  have hD : D.Finite := finite_cubeVertices.image2 _ finite_cubeVertices
  obtain ⟨p, hp, hp'⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).sdiff
    (((hD.image fun d ↦ d ⬝ᵥ a).union (hD.image fun d ↦ d ⬝ᵥ f)).union
      (hD.image fun d ↦ (d ⬝ᵥ a + d ⬝ᵥ f) / 2))).nonempty
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q * q = 1 - p * p :=
    ⟨√(1 - p * p), Real.mul_self_sqrt (by nlinarith [hp.1, hp.2])⟩
  have hfa : f ⬝ᵥ a = 0 := by rw [dotProduct_comm, haf]
  have key {v : ι → ℝ} (hv : v ∈ cubeVertices ι ℝ) {b : κ → ℝ} (hb : L v + b ∈ cubeVertices κ ℝ) :
      p ≠ b ⬝ᵥ a ∧ p ≠ b ⬝ᵥ f ∧ p ≠ (b ⬝ᵥ a + b ⬝ᵥ f) / 2 := by
    have h1 : b ∈ D := ⟨v, hv, _, hb, add_sub_cancel_left _ _⟩
    exact ⟨fun h ↦ hp' (.inl (.inl ⟨b, h1, h.symm⟩)), fun h ↦ hp' (.inl (.inr ⟨b, h1, h.symm⟩)),
      fun h ↦ hp' (.inr ⟨b, h1, h.symm⟩)⟩
  refine ⟨p • a + q • f, -q • a + p • f, ?_, ?_, ?_, fun v ↦ ?_, fun v ↦ ?_,
    fun v hv ↦ ⟨fun h ↦ (key hv h).1 ?_, fun h ↦ (key hv h).2.1 ?_,
      fun h ↦ (key hv (add_assoc (L v) _ _ ▸ h)).2.2 ?_⟩⟩
  all_goals
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, ha, hf, haf, hfa,
      hLa, hLf, smul_eq_mul]
  all_goals linarith

/-! ### Monotonicity -/

theorem isometrySizes_subset_add (n d k : ℕ) : isometrySizes n k ⊆ isometrySizes (n + d) k :=
  fun _ h ↦ by simpa using mul_mem_isometrySizes h (one_mem_isometrySizes_zero d)

/-- If the codimension of the image is at least two, then the dimension of the domain can be raised
by one and by two. -/
theorem isometrySizes_subset_of_add_two_le {m : ℕ} (h : k + 2 ≤ m) :
    isometrySizes (k + m) k ⊆ isometrySizes (k + 1 + m) (k + 1) ∩ isometrySizes (k + 2 + m) (k + 2)
    := by
  intro t ht
  obtain ⟨m', hm', L, hL, rfl⟩ := mem_isometrySizes_iff.1 ht
  obtain rfl : m' = m := by omega
  obtain ⟨b, c, hb, hc, hbc, hLb, hLc, hv⟩ := exists_generic_pair L (by simpa)
  have h1 := cubeCount_addMap fun v h ↦ (hv v h).1
  have h2 := hL.addMap hb hLb
  have h3 : cubeCount (addMap (addMap L b) c) = cubeCount (addMap L b) := by
    refine cubeCount_addMap fun v h ↦ ?_
    have h4 := hv (v ∘ some) fun i ↦ h _
    rw [addMap_apply]
    rcases h none with h0 | h0 <;> rw [h0]
    · simpa using h4.2.1
    · simpa using h4.2.2
  refine ⟨h1 ▸ h2.cubeCount_mem (by simp) (by simp), ?_⟩
  rw [← h1, ← h3]
  refine (h2.addMap hc fun v ↦ ?_).cubeCount_mem (by simp) (by simp)
  simp [addMap_apply, add_dotProduct, hLc, hbc]

/-- **Monotonicity for isometries.** The sets `Ĥ(n, k)` grow if `k` and `n - k` grow, where the
inclusion of `Ĥ(2k + 1, k)` in `Ĥ(2k + 2, k + 1)` is excluded. Proposition 2.2 of
arXiv:1712.01763. -/
theorem isometrySizes_mono (hk : k ≤ k') (hn : n + k' ≤ n' + k) (h2 : 2 * k' ≤ n')
    (h : k' = k + 1 → n' = 2 * k' → n = 2 * k) : isometrySizes n k ⊆ isometrySizes n' k' := by
  obtain ⟨m, rfl⟩ : ∃ m, n' = k' + m := ⟨n' - k', by omega⟩
  have h1 : isometrySizes n k ⊆ isometrySizes (k + m) k := by
    simpa [show n + (k + m - n) = k + m by omega] using isometrySizes_subset_add n (k + m - n) k
  have h3 {l : ℕ} (hl : k ≤ l) (hm : l + 1 ≤ m) :
      isometrySizes (k + m) k ⊆ isometrySizes (l + m) l := by
    induction l, hl using Nat.le_induction with
    | base => exact subset_rfl
    | succ l _ ih =>
      exact (ih (by omega)).trans fun _ h ↦ (isometrySizes_subset_of_add_two_le (by omega) h).1
  rcases hk.eq_or_lt with rfl | hk
  · exact h1
  rcases Nat.lt_or_ge k' m with hm | hm
  · exact h1.trans (h3 hk.le hm)
  obtain rfl : m = k' := by omega
  rcases Nat.lt_or_ge m (k + 2) with hm' | hm'
  · obtain rfl : m = k + 1 := by omega
    obtain rfl := h rfl (by omega)
    intro t ht
    simpa [show k + 1 + (k + 1) = 2 * k + 2 by omega] using
      mul_mem_isometrySizes ht one_mem_isometrySizes_two
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
    exact h1.trans ((h3 (l := l) (by omega) (by omega)).trans fun _ h ↦
      (isometrySizes_subset_of_add_two_le le_rfl h).2)

/-! ### Examples of isometries -/

/-- `k + 1 ∈ Ĥ(n, k)` for `k ≥ 3` and `n ≥ 3k - 2`. Proposition 4.2 of arXiv:1712.01763. -/
theorem add_one_mem_isometrySizes (hk : 3 ≤ k) (hn : 3 * k - 2 ≤ n) :
    k + 1 ∈ isometrySizes n k := by
  classical
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let c : ℝ := ((a + 2 : ℕ) : ℝ)⁻¹
  have hc : c * (a + 2) = 1 := by
    simp only [c, Nat.cast_add, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (by positivity)
  let σ : (Fin (a + 3) → ℝ) →ₗ[ℝ] ℝ := c • ∑ i, LinearMap.proj i
  have hσ (v) : σ v = c * ∑ i, v i := by simp [σ, LinearMap.sum_apply]
  let L : (Fin (a + 3) → ℝ) →ₗ[ℝ] (Fin (a + 3) ⊕ Fin (a + 1) → ℝ) :=
    LinearMap.pi fun j ↦ j.elim (fun i ↦ σ - LinearMap.proj i) fun _ ↦ σ
  have hL : IsIsometric L := fun v ↦ by
    simp only [L, LinearMap.pi_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      LinearMap.sub_apply, LinearMap.proj_apply, sub_sq, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hσ]
    push_cast
    linear_combination (2 * c * (∑ i, v i) ^ 2) * hc
  have h1 : cubeCount L = a + 3 + 1 := by
    have h2 : ({s | ∀ j, ∑ i ∈ s, L (Pi.single i 1) j = 0 ∨ ∑ i ∈ s, L (Pi.single i 1) j = 1} :
        Finset (Finset (Fin (a + 3)))) = insert ∅ (powersetCard (a + 2) univ) := by
      ext s
      have h3 : c * #s = 1 ↔ #s = a + 2 := by
        rw [← hc, mul_right_inj' (left_ne_zero_of_mul_eq_one hc)]
        norm_cast
      have h4 : c * #s = 0 ↔ s = ∅ := by simp [left_ne_zero_of_mul_eq_one hc]
      have h5 (i) : σ (Pi.single i 1) = c := by simp [hσ]
      simp only [mem_filter_univ, L, LinearMap.pi_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr,
        LinearMap.sub_apply, LinearMap.proj_apply, h5, sum_sub_distrib, sum_const, nsmul_eq_mul,
        mul_comm _ c, h3, h4, mem_insert, mem_powersetCard_univ, forall_const,
        and_iff_right_iff_imp]
      rintro (rfl | h) i
      · simp
      · rw [h3.2 h]
        by_cases hi : i ∈ s <;> simp [Pi.single_apply, hi]
    rw [cubeCount_eq_card, h2, card_insert_of_notMem (by simp), card_powersetCard, card_fin,
      Nat.choose_symm_of_eq_add (show a + 3 = a + 2 + 1 by omega), Nat.choose_one_right]
  have h6 := isometrySizes_subset_add _ (n - (3 * (a + 3) - 2)) _
    (hL.cubeCount_mem (n := 3 * (a + 3) - 2) (k := a + 3) (by simp) (by simp; omega))
  rwa [h1, Nat.add_sub_cancel' hn] at h6

/-- An orthogonal map of `ℝ^3` that maps exactly three vertices of the cube to vertices. Section 4
of arXiv:1712.01763. -/
theorem three_mem_isometrySizes : 3 ∈ isometrySizes 6 3 := by
  classical
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    Matrix.mulVecLin !![1 / 3, 2 / 3, 2 / 3; 2 / 3, 1 / 3, -2 / 3; 2 / 3, -2 / 3, 1 / 3]
  have hL : IsIsometric L := fun v ↦ by
    simp [L, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
    ring
  have h1 : cubeCount L = 3 := by
    have h2 : ({s | ∀ j, ∑ i ∈ s, L (Pi.single i 1) j = 0 ∨ ∑ i ∈ s, L (Pi.single i 1) j = 1} :
        Finset (Finset (Fin 3))) = {∅, {0, 1}, {0, 2}} := by
      ext s
      fin_cases s <;> simp [L, Fin.forall_fin_succ] <;> norm_num <;> decide
    rw [cubeCount_eq_card, h2]
    rfl
  have h := hL.cubeCount_mem (n := 6) (k := 3) (by simp) (by simp)
  rwa [h1] at h

/-- `3 ⬝ 2^(k - 3) ∈ Ĥ(n, k)` for `k ≥ 3` and `n ≥ 2k`. Section 4 of arXiv:1712.01763. -/
theorem three_mul_two_pow_mem_isometrySizes (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    3 * 2 ^ (k - 3) ∈ isometrySizes n k := by
  simpa [show 6 + (n - 6) = n by omega, show 3 + (k - 3) = k by omega] using
    mul_mem_isometrySizes three_mem_isometrySizes
      (two_pow_mem_isometrySizes (n := n - 6) (le_refl (k - 3)) (by omega))

/-- `3 ⬝ 2^(k - 3) ∈ H̃(k + 3, k)` for `k ≥ 3`. Section 4 of arXiv:1712.01763. -/
theorem three_mul_two_pow_mem_contractionSizes (hk : 3 ≤ k) :
    3 * 2 ^ (k - 3) ∈ contractionSizes (k + 3) k := by
  have h : 2 ^ (k - 3) ∈ contractionSizes (k - 3) (k - 3) := contractionSizes_self _ ▸ rfl
  simpa [show 6 + (k - 3) = k + 3 by omega, show 3 + (k - 3) = k by omega] using
    mul_mem_contractionSizes
      (isometrySizes_subset_contractionSizes _ _ three_mem_isometrySizes) h

end TopComb.CubeIntersections
