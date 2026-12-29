module

public import TopComb.CubeIntersections.Basic

/-!
# Products and monotonicity of the intersection numbers

The numbers of vertices of the cube in affine subspaces are closed under products, because the
count of a direct sum of linear maps is the product of the counts; the same holds for isometries and
for contractions. The sets `H(n, k)` and `H̃(n, k)`, `n > k`, grow if `k` and `n - k` grow. To raise
`k` by one, a coordinate `y` of the image is replaced by `(1 - c) y + c x`, where `x` is the added
coordinate of the domain and `c` is generic in `(0, 1)`: a vertex `v` of the cube with image `y` in
this coordinate then extends to a solution for exactly one value of `x`, namely `x = y`, if `y` is
`0` or `1`, and for no value otherwise.

## Main results

* `TopComb.CubeIntersections.mul_mem_subspaceSizes`, `mul_mem_isometrySizes`,
  `mul_mem_contractionSizes`: closure under products.
* `TopComb.CubeIntersections.subspaceSizes_mono`, `contractionSizes_mono`: monotonicity.
* `TopComb.CubeIntersections.two_pow_mem_isometrySizes`, `two_pow_mem_contractionSizes`: powers of
  two.
* `TopComb.CubeIntersections.subspaceSizes_self`, `contractionSizes_self`: the case `n = k`.

## References

* N. Melo, A. Winter, *Intersection patterns of linear subspaces with the hypercube*,
  J. Combin. Theory Ser. A 164 (2019), 60–71, arXiv:1712.01763
-/

@[expose] public section

open Finset Module

namespace TopComb.CubeIntersections

variable {ι κ ι' κ' : Type*} {n n' k k' t t' : ℕ}

/-! ### Direct sums -/

/-- The direct sum of two linear maps between coordinate spaces. -/
def sumMap (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (L' : (ι' → ℝ) →ₗ[ℝ] (κ' → ℝ)) :
    (ι ⊕ ι' → ℝ) →ₗ[ℝ] (κ ⊕ κ' → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow κ κ' ℝ ℝ).symm.toLinearMap.comp
    ((L.prodMap L').comp (LinearEquiv.sumArrowLequivProdArrow ι ι' ℝ ℝ).toLinearMap)

theorem sumMap_apply (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (L' : (ι' → ℝ) →ₗ[ℝ] (κ' → ℝ))
    (v : ι ⊕ ι' → ℝ) : sumMap L L' v = Sum.elim (L (v ∘ .inl)) (L' (v ∘ .inr)) := by
  ext (j | j) <;> rfl

theorem cubeCount_sumMap (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (L' : (ι' → ℝ) →ₗ[ℝ] (κ' → ℝ)) :
    cubeCount (sumMap L L') = cubeCount L * cubeCount L' := by
  rw [cubeCount, cubeCount, cubeCount, ← Set.ncard_prod, ← Set.ncard_image_of_injective _
    (LinearEquiv.sumArrowLequivProdArrow ι ι' ℝ ℝ).injective]
  congr 1
  ext ⟨v, w⟩
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h
    exact ⟨⟨fun i ↦ h1 _, fun j ↦ h2 (.inl j)⟩, fun i ↦ h1 _, fun j ↦ h2 (.inr j)⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨Sum.elim v w, ⟨?_, ?_⟩, rfl⟩
    · rintro (i | i)
      exacts [h1 i, h3 i]
    · rintro (i | i)
      exacts [h2 i, h4 i]

section
variable [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem IsContracting.sumMap {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} {L' : (ι' → ℝ) →ₗ[ℝ] (κ' → ℝ)}
    (h : IsContracting L) (h' : IsContracting L') : IsContracting (sumMap L L') := fun v ↦ by
  simp only [sumMap_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact add_le_add (h _) (h' _)

theorem IsIsometric.sumMap {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} {L' : (ι' → ℝ) →ₗ[ℝ] (κ' → ℝ)}
    (h : IsIsometric L) (h' : IsIsometric L') : IsIsometric (sumMap L L') := fun v ↦ by
  simp only [sumMap_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact congr_arg₂ (· + ·) (h _) (h' _)

end

/-- **Products.** If `t ∈ H(n, k)` and `t' ∈ H(n', k')`, then `t t' ∈ H(n + n', k + k')`.
Proposition 2.3 of arXiv:1712.01763. -/
theorem mul_mem_subspaceSizes (h : t ∈ subspaceSizes n k) (h' : t' ∈ subspaceSizes n' k') :
    t * t' ∈ subspaceSizes (n + n') (k + k') := by
  obtain ⟨m, rfl, L, rfl⟩ := mem_subspaceSizes_iff_linearMap.1 h
  obtain ⟨m', rfl, L', rfl⟩ := mem_subspaceSizes_iff_linearMap.1 h'
  exact cubeCount_sumMap L L' ▸ cubeCount_mem_subspaceSizes _ (by simp) (by simp; omega)

/-- **Products for contractions.** If `t ∈ H̃(n, k)` and `t' ∈ H̃(n', k')`, then
`t t' ∈ H̃(n + n', k + k')`. -/
theorem mul_mem_contractionSizes (h : t ∈ contractionSizes n k)
    (h' : t' ∈ contractionSizes n' k') : t * t' ∈ contractionSizes (n + n') (k + k') := by
  obtain ⟨m, rfl, L, hL, rfl⟩ := mem_contractionSizes_iff.1 h
  obtain ⟨m', rfl, L', hL', rfl⟩ := mem_contractionSizes_iff.1 h'
  exact cubeCount_sumMap L L' ▸ (hL.sumMap hL').cubeCount_mem (by simp) (by simp; omega)

/-- **Products for isometries.** If `t ∈ Ĥ(n, k)` and `t' ∈ Ĥ(n', k')`, then
`t t' ∈ Ĥ(n + n', k + k')`. -/
theorem mul_mem_isometrySizes (h : t ∈ isometrySizes n k) (h' : t' ∈ isometrySizes n' k') :
    t * t' ∈ isometrySizes (n + n') (k + k') := by
  obtain ⟨m, rfl, L, hL, rfl⟩ := mem_isometrySizes_iff.1 h
  obtain ⟨m', rfl, L', hL', rfl⟩ := mem_isometrySizes_iff.1 h'
  exact cubeCount_sumMap L L' ▸ (hL.sumMap hL').cubeCount_mem (by simp) (by simp; omega)

/-! ### Powers of two -/

theorem one_mem_isometrySizes_zero (n : ℕ) : 1 ∈ isometrySizes n 0 := by
  refine mem_isometrySizes_iff.2 ⟨n, zero_add n, 0, fun v ↦ by simp, ?_⟩
  exact Set.ncard_eq_one.2 ⟨0, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨fun _ ↦ .inl rfl, fun _ ↦ .inl rfl⟩, fun _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- Reflecting the line maps only the origin to a vertex of the interval. -/
theorem one_mem_isometrySizes_two : 1 ∈ isometrySizes 2 1 := by
  refine mem_isometrySizes_iff.2 ⟨1, rfl, -LinearMap.id, fun v ↦ by simp, ?_⟩
  refine Set.ncard_eq_one.2 ⟨0, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨fun _ ↦ .inl rfl, fun _ ↦ .inl (by simp)⟩, fun v ⟨h1, h2⟩ ↦ funext fun i ↦ ?_⟩⟩
  have h3 := h1 i
  have h4 := h2 i
  simp only [LinearMap.neg_apply, LinearMap.id_apply, Pi.neg_apply] at h4
  rw [Pi.zero_apply]
  grind

theorem two_pow_mem_isometrySizes_two_mul (k : ℕ) : 2 ^ k ∈ isometrySizes (2 * k) k := by
  classical
  refine mem_isometrySizes_iff.2 ⟨k, (two_mul k).symm, LinearMap.id, fun v ↦ rfl, ?_⟩
  rw [cubeCount_eq_card, filter_eq_self.2, card_univ, Fintype.card_finset, Fintype.card_fin]
  intro s _ j
  rw [← Finset.sum_apply]
  by_cases h : j ∈ s <;> simp [Pi.single_apply, h]

theorem one_mem_isometrySizes_two_mul (k : ℕ) : 1 ∈ isometrySizes (2 * k) k := by
  induction k with
  | zero => exact one_mem_isometrySizes_zero 0
  | succ k ih => exact mul_mem_isometrySizes ih one_mem_isometrySizes_two

/-- `Ĥ(n, k)` contains the powers of two `1, 2, …, 2^k` if `n ≥ 2k`. Section 2 of
arXiv:1712.01763. -/
theorem two_pow_mem_isometrySizes {j : ℕ} (hj : j ≤ k) (hn : 2 * k ≤ n) :
    2 ^ j ∈ isometrySizes n k := by
  have h := mul_mem_isometrySizes (mul_mem_isometrySizes (two_pow_mem_isometrySizes_two_mul j)
    (one_mem_isometrySizes_two_mul (k - j))) (one_mem_isometrySizes_zero (n - 2 * k))
  simpa [show 2 * j + 2 * (k - j) + (n - 2 * k) = n by omega, show j + (k - j) = k by omega]
    using h

/-- The only number in `H̃(k, k)` is `2^k`. Section 1 of arXiv:1712.01763. -/
theorem contractionSizes_self (k : ℕ) : contractionSizes k k = {2 ^ k} := by
  classical
  have h (L : (Fin k → ℝ) →ₗ[ℝ] (Fin 0 → ℝ)) : cubeCount L = 2 ^ k := by
    rw [cubeCount_eq_card, filter_eq_self.2 fun _ _ j ↦ j.elim0, card_univ, Fintype.card_finset,
      Fintype.card_fin]
  ext t
  rw [mem_contractionSizes_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, hm, L, -, rfl⟩
    obtain rfl : m = 0 := by omega
    exact h L
  · rintro rfl
    exact ⟨0, rfl, 0, fun v ↦ by simpa using sum_nonneg fun i _ ↦ sq_nonneg (v i), h 0⟩

/-- The only number in `H(k, k)` is `2^k`. Section 1 of arXiv:1712.01763. -/
theorem subspaceSizes_self (k : ℕ) : subspaceSizes k k = {2 ^ k} := by
  refine Set.Subset.antisymm (fun t ht ↦ ?_)
    (contractionSizes_self k ▸ contractionSizes_subset_subspaceSizes k k)
  obtain ⟨m, hm, L, rfl⟩ := mem_subspaceSizes_iff_linearMap.1 ht
  obtain rfl : m = 0 := by omega
  obtain rfl : L = 0 := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  have h : cubeCount (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin 0 → ℝ)) ∈ contractionSizes k k :=
    mem_contractionSizes_iff.2 ⟨0, rfl, 0, fun v ↦ by
      simpa using sum_nonneg fun i _ ↦ sq_nonneg (v i), rfl⟩
  rwa [contractionSizes_self] at h

/-! ### Raising the dimensions -/

/-- The linear map with an additional coordinate `x` of the domain, in which the coordinate `j₀` of
the image is replaced by its convex combination with `x`. -/
noncomputable def mixMap [DecidableEq κ] (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (j₀ : κ) (c : ℝ) :
    (Option ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  LinearMap.pi fun j ↦ if j = j₀ then
    (1 - c) • (LinearMap.proj j ∘ₗ L ∘ₗ LinearMap.funLeft ℝ ℝ some) + c • LinearMap.proj none
    else LinearMap.proj j ∘ₗ L ∘ₗ LinearMap.funLeft ℝ ℝ some

theorem mixMap_apply [DecidableEq κ] (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (j₀ : κ) (c : ℝ)
    (v : Option ι → ℝ) (j : κ) : mixMap L j₀ c v j =
      if j = j₀ then (1 - c) * L (v ∘ some) j + c * v none else L (v ∘ some) j := by
  unfold mixMap
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

theorem IsContracting.mixMap [Fintype ι] [Fintype κ] [DecidableEq κ]
    {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)} (h : IsContracting L) (j₀ : κ) {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    IsContracting (mixMap L j₀ c) := fun v ↦ by
  have h1 := h (v ∘ some)
  rw [Fintype.sum_option]
  rw [← add_sum_erase _ _ (mem_univ j₀)] at h1 ⊢
  rw [sum_congr rfl fun j hj ↦ by rw [mixMap_apply, ite_eq_right (ne_of_mem_erase hj)],
    mixMap_apply, ite_eq_left rfl]
  simp only [Function.comp_apply] at h1
  nlinarith [mul_nonneg (mul_nonneg hc.1.le (sub_nonneg.2 hc.2.le))
    (sq_nonneg (L (v ∘ some) j₀ - v none)), mul_nonneg hc.1.le (sq_nonneg (L (v ∘ some) j₀)),
    mul_nonneg (sub_nonneg.2 hc.2.le) (sq_nonneg (v none))]

/-- For a generic coefficient the additional coordinate does not change the count. -/
theorem exists_cubeCount_mixMap [Finite ι] [DecidableEq κ] (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (j₀ : κ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, cubeCount (mixMap L j₀ c) = cubeCount L := by
  let B : Set ℝ := (fun v ↦ L v j₀) '' cubeVertices ι ℝ
  have hB : B.Finite := finite_cubeVertices.image _
  obtain ⟨c, hc, hc'⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).sdiff
    ((hB.image fun y ↦ 1 - y⁻¹).union (hB.image fun y ↦ y * (y - 1)⁻¹))).nonempty
  refine ⟨c, hc, ?_⟩
  -- the possible values of the coordinate for vertices of the cube
  have key {v : Option ι → ℝ} (hv : v ∈ cubeVertices (Option ι) ℝ) :
      ((1 - c) * L (v ∘ some) j₀ + c * v none = 0 ∨ (1 - c) * L (v ∘ some) j₀ + c * v none = 1) ↔
        ((L (v ∘ some) j₀ = 0 ∨ L (v ∘ some) j₀ = 1) ∧ v none = L (v ∘ some) j₀) := by
    have hy : L (v ∘ some) j₀ ∈ B := ⟨_, fun i ↦ hv (some i), rfl⟩
    generalize L (v ∘ some) j₀ = y at hy
    have h1 : c ≠ 1 - y⁻¹ := fun h ↦ hc' (.inl ⟨y, hy, h.symm⟩)
    have h2 : c ≠ y * (y - 1)⁻¹ := fun h ↦ hc' (.inr ⟨y, hy, h.symm⟩)
    have h3 : 0 < 1 - c := sub_pos.2 hc.2
    have h4 := hc.1
    constructor
    · rcases hv none with hx | hx <;> rw [hx] <;> rintro (h | h)
      · have : y = 0 := by simpa [h3.ne'] using h
        simp [this]
      · refine absurd ?_ h1
        have hy0 : y ≠ 0 := by rintro rfl; norm_num at h
        field_simp
        linarith
      · refine absurd ?_ h2
        have hy0 : y - 1 ≠ 0 := by intro h'; grind
        field_simp
        linarith
      · have : (1 - c) * (y - 1) = 0 := by linarith
        have : y = 1 := by simpa [h3.ne', sub_eq_zero] using this
        simp [this]
    · rintro ⟨h | h, h'⟩ <;> simp [h, h']
  rw [cubeCount, cubeCount, ← Set.ncard_image_of_injective (cubeVertices ι ℝ ∩ _)
    (f := fun v (i : Option ι) ↦ i.elim (L v j₀) v) fun v w h ↦ funext fun i ↦ congr_fun h (some i)]
  congr 1
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 j₀
    rw [mixMap_apply, ite_eq_left rfl, key h1] at h3
    refine ⟨v ∘ some, ⟨fun i ↦ h1 _, fun j ↦ ?_⟩, ?_⟩
    · by_cases hj : j = j₀
      · exact hj ▸ h3.1
      · simpa [mixMap_apply, hj] using h2 j
    · ext (_ | i)
      exacts [h3.2.symm, rfl]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    have h3 : (fun i : Option ι ↦ i.elim (L v j₀) v) ∈ cubeVertices (Option ι) ℝ := by
      rintro (_ | i)
      exacts [h2 j₀, h1 i]
    refine ⟨h3, fun j ↦ ?_⟩
    rw [mixMap_apply]
    split_ifs with hj
    · exact hj ▸ (key h3).2 ⟨h2 j₀, rfl⟩
    · exact h2 j

/-- **Monotonicity.** The sets `H(n, k)`, `n > k`, grow if `k` and `n - k` grow. For `k' > k` it is
assumed that `k' < n'`; note that `H(k', k') = {2^k'}`. Proposition 2.2 of arXiv:1712.01763. -/
theorem subspaceSizes_mono (hk : k ≤ k') (hn : n + k' ≤ n' + k) (h : k' < n' ∨ k = k') :
    subspaceSizes n k ⊆ subspaceSizes n' k' := by
  intro t ht
  have h1 (d : ℕ) : t ∈ subspaceSizes (n + d) k := by
    simpa using mul_mem_subspaceSizes ht (contractionSizes_subset_subspaceSizes _ _
      (isometrySizes_subset_contractionSizes _ _ (one_mem_isometrySizes_zero d)))
  rcases h with h | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n' = k' + (m + 1) := ⟨n' - k' - 1, by omega⟩
    clear h
    induction k', hk using Nat.le_induction with
    | base => simpa [show n + (k + (m + 1) - n) = k + (m + 1) by omega] using h1 (k + (m + 1) - n)
    | succ k' _ ih =>
      obtain ⟨m', hm', L, rfl⟩ := mem_subspaceSizes_iff_linearMap.1 (ih (by omega))
      obtain rfl : m' = m + 1 := by omega
      obtain ⟨c, -, h⟩ := exists_cubeCount_mixMap L 0
      change cubeCount L ∈ _
      exact h ▸ cubeCount_mem_subspaceSizes _ (by simp) (by simp)
  · simpa [show n + (n' - n) = n' by omega] using h1 (n' - n)

/-- **Monotonicity for contractions.** The sets `H̃(n, k)`, `n > k`, grow if `k` and `n - k` grow.
Proposition 2.2 of arXiv:1712.01763. -/
theorem contractionSizes_mono (hk : k ≤ k') (hn : n + k' ≤ n' + k) (h : k' < n' ∨ k = k') :
    contractionSizes n k ⊆ contractionSizes n' k' := by
  intro t ht
  have h1 (d : ℕ) : t ∈ contractionSizes (n + d) k := by
    simpa using mul_mem_contractionSizes ht
      (isometrySizes_subset_contractionSizes _ _ (one_mem_isometrySizes_zero d))
  rcases h with h | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n' = k' + (m + 1) := ⟨n' - k' - 1, by omega⟩
    clear h
    induction k', hk using Nat.le_induction with
    | base => simpa [show n + (k + (m + 1) - n) = k + (m + 1) by omega] using h1 (k + (m + 1) - n)
    | succ k' _ ih =>
      obtain ⟨m', hm', L, hL, rfl⟩ := mem_contractionSizes_iff.1 (ih (by omega))
      obtain rfl : m' = m + 1 := by omega
      obtain ⟨c, hc, h⟩ := exists_cubeCount_mixMap L 0
      exact h ▸ (hL.mixMap 0 hc).cubeCount_mem (by simp) (by simp)
  · simpa [show n + (n' - n) = n' by omega] using h1 (n' - n)

/-- `H̃(n, k)` contains the powers of two `1, 2, …, 2^k` if `n > k`. Section 1 of
arXiv:1712.01763. -/
theorem two_pow_mem_contractionSizes {j : ℕ} (hj : j ≤ k) (hn : k < n) :
    2 ^ j ∈ contractionSizes n k := by
  have h1 : 1 ∈ contractionSizes (n - j) (k - j) := contractionSizes_mono (Nat.zero_le _)
    (by omega) (.inl (by omega)) (isometrySizes_subset_contractionSizes _ _
      (one_mem_isometrySizes_zero 0))
  have h2 : 2 ^ j ∈ contractionSizes j j := contractionSizes_self j ▸ rfl
  simpa [show j + (n - j) = n by omega, show j + (k - j) = k by omega] using
    mul_mem_contractionSizes h2 h1

/-- `H(n, k)` contains the powers of two `1, 2, …, 2^k` if `n > k`. Section 1 of
arXiv:1712.01763. -/
theorem two_pow_mem_subspaceSizes {j : ℕ} (hj : j ≤ k) (hn : k < n) : 2 ^ j ∈ subspaceSizes n k :=
  contractionSizes_subset_subspaceSizes n k (two_pow_mem_contractionSizes hj hn)

end TopComb.CubeIntersections
