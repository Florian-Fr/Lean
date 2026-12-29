module

public import TopComb.CubeIntersections.Monotonicity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Constructions of intersection numbers of subspaces and the cube

Numbers in the sets `H(n, k)` of the numbers of vertices of the cube `{0, 1}^n` in `k`-dimensional
affine subspaces of `ℝ^n`: the numbers of solutions of knapsack problems, in particular binomial
coefficients and all numbers between `1` and `k + 1`; binomial coefficients plus one; and sums of
distinct powers of two. The last are obtained from a general count: if `A δ`, `δ ∈ J`, are pairwise
intersecting subsets of a `t`-element set, then the map that sends the first `t` unit vectors to the
unit vectors and the others to the indicator vectors of the sets `A δ` maps exactly
`2^t + ∑ δ, 2^(t - |A δ|)` vertices to vertices.

## Main results

* `TopComb.CubeIntersections.mem_subspaceSizes_of_le`: every positive number `t` lies in `H(n, k)`
  for `t - 1 ≤ k < n`.
* `TopComb.CubeIntersections.add_one_mem_subspaceSizes`,
  `two_mul_sub_one_mem_subspaceSizes`, `two_pow_add_one_mem_subspaceSizes`: the numbers `k + 1`,
  `2k - 1` and `2^(k - 1) + 1`.
* `TopComb.CubeIntersections.knapsack_mem_subspaceSizes`, `choose_mem_subspaceSizes`,
  `choose_add_one_mem_subspaceSizes`: knapsack problems and binomial coefficients.
* `TopComb.CubeIntersections.two_pow_add_sum_mem_subspaceSizes`,
  `two_pow_add_two_pow_mem_subspaceSizes`, `two_pow_add_two_pow_add_one_mem_subspaceSizes`,
  `sum_two_pow_mem_subspaceSizes`: sums of powers of two.
* `TopComb.CubeIntersections.exists_cubeCount_eq_add_one`: raising the number by one.

## References

* N. Melo, A. Winter, *Intersection patterns of linear subspaces with the hypercube*,
  J. Combin. Theory Ser. A 164 (2019), 60–71, arXiv:1712.01763
-/

@[expose] public section

open Finset Module

namespace TopComb.CubeIntersections

variable {n k : ℕ}

/-! ### Knapsack problems and binomial coefficients -/

/-- **Knapsack problems.** If the equation `∑ i, p i * v i = q`, `p ≠ 0`, has a solution
`v ∈ {0, 1}^ℓ`, then the number of these solutions lies in `H(n, k)` for `ℓ - 1 ≤ k < n`.
Proposition 2.4 of arXiv:1712.01763. -/
theorem knapsack_mem_subspaceSizes {ℓ : ℕ} (hℓ : ℓ ≤ k + 1) (hk : k < n) {p : Fin ℓ → ℝ}
    (hp : p ≠ 0) {q : ℝ} (h : ∃ v ∈ cubeVertices (Fin ℓ) ℝ, ∑ i, p i * v i = q) :
    {v ∈ cubeVertices (Fin ℓ) ℝ | ∑ i, p i * v i = q}.ncard ∈ subspaceSizes n k := by
  classical
  obtain ⟨v₀, hv₀, h₀⟩ := h
  let φ : Dual ℝ (Fin ℓ → ℝ) := ∑ i, p i • LinearMap.proj i
  have hφ (v : Fin ℓ → ℝ) : φ v = ∑ i, p i * v i := by simp [φ, LinearMap.sum_apply]
  have hφ0 : φ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
    intro h
    have := hφ (Pi.single i 1)
    simp [h, Pi.single_apply] at this
    exact hi this.symm
  have hr := Dual.finrank_ker_add_one_of_ne_zero hφ0
  rw [finrank_fin_fun] at hr
  refine subspaceSizes_mono (n := ℓ) (k := ℓ - 1) (by omega) (by omega) (.inl hk) ⟨?_,
    AffineSubspace.mk' v₀ (LinearMap.ker φ), ?_, ?_⟩
  · exact (Set.ncard_pos (finite_cubeVertices.subset (Set.sep_subset _ _))).2 ⟨v₀, hv₀, h₀⟩
  · rw [AffineSubspace.direction_mk']
    omega
  · congr 1
    ext v
    rw [Set.mem_inter_iff, and_comm]
    refine and_congr_right fun _ ↦ ?_
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub,
      sub_eq_zero, hφ, hφ, h₀]

/-- **Binomial coefficients.** For `r ≤ ℓ` and `ℓ - 1 ≤ k < n` the binomial coefficient `ℓ.choose r`
lies in `H(n, k)`. Proposition 2.4 of arXiv:1712.01763. -/
theorem choose_mem_subspaceSizes {ℓ r : ℕ} (hr : r ≤ ℓ) (hℓ : ℓ ≤ k + 1) (hk : k < n) :
    ℓ.choose r ∈ subspaceSizes n k := by
  classical
  rcases Nat.eq_zero_or_pos ℓ with rfl | h0
  · obtain rfl : r = 0 := by omega
    simpa using two_pow_mem_subspaceSizes (Nat.zero_le k) hk
  let f (s : Finset (Fin ℓ)) (i : Fin ℓ) : ℝ := if i ∈ s then 1 else 0
  have hf (s : Finset (Fin ℓ)) : ∑ i, (1 : Fin ℓ → ℝ) i * f s i = #s := by simp [f]
  have hfc (s : Finset (Fin ℓ)) : f s ∈ cubeVertices (Fin ℓ) ℝ := fun i ↦ by
    by_cases h : i ∈ s <;> simp [f, h]
  have h1 : {v ∈ cubeVertices (Fin ℓ) ℝ | ∑ i, (1 : Fin ℓ → ℝ) i * v i = r}.ncard =
      ℓ.choose r := by
    have hinj : Function.Injective f := fun s t h ↦ by
      ext i
      have := congr_fun h i
      by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp_all [f]
    have hc : ℓ.choose r = #(powersetCard r (univ : Finset (Fin ℓ))) := by simp
    rw [hc, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
    congr 1
    ext v
    constructor
    · rintro ⟨h, h'⟩
      have hv : f {i | v i = 1} = v := by
        ext i
        rcases h i with h | h <;> simp [f, h]
      refine ⟨_, ?_, hv⟩
      rw [← hv, hf, Nat.cast_inj] at h'
      simpa using h'
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hfc s, by rw [hf, (mem_powersetCard.1 hs).2]⟩
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ℓ))) (n := r) (by simpa)
  have : Nonempty (Fin ℓ) := ⟨⟨0, h0⟩⟩
  exact h1 ▸ knapsack_mem_subspaceSizes hℓ hk one_ne_zero ⟨f s, hfc s, by rw [hf, hs]⟩

/-- **Every positive number is an intersection number.** For `1 ≤ t ≤ k + 1` and `n > k` there is a
`k`-dimensional affine subspace of `ℝ^n` with exactly `t` vertices of the cube `{0, 1}^n`. Section 2
of arXiv:1712.01763. -/
theorem mem_subspaceSizes_of_le {t : ℕ} (h0 : 0 < t) (ht : t ≤ k + 1) (hk : k < n) :
    t ∈ subspaceSizes n k :=
  Nat.choose_one_right t ▸ choose_mem_subspaceSizes h0 ht hk

/-- Every positive number occurs in some set `H(n, k)`. Section 2 of arXiv:1712.01763. -/
theorem exists_mem_subspaceSizes {t : ℕ} (h : 0 < t) : ∃ n k, t ∈ subspaceSizes n k :=
  ⟨t + 1, t, mem_subspaceSizes_of_le h t.le_succ t.lt_succ_self⟩

/-- `k + 1 ∈ H(k + 1, k)`. Proposition 2.1 of arXiv:1712.01763. -/
theorem add_one_mem_subspaceSizes (k : ℕ) : k + 1 ∈ subspaceSizes (k + 1) k :=
  mem_subspaceSizes_of_le k.succ_pos le_rfl k.lt_succ_self

/-- **Binomial coefficients plus one.** The number `ℓ.choose r + 1` lies in `H(n, k)` for
`ℓ ≤ k < n`; for `r = 0` it is assumed that `k ≥ 1`. Proposition 2.5 of arXiv:1712.01763. -/
theorem choose_add_one_mem_subspaceSizes {ℓ r : ℕ} (hℓ : ℓ ≤ k) (hk : k < n)
    (h : 0 < r ∨ 0 < k) : ℓ.choose r + 1 ∈ subspaceSizes n k := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using two_pow_mem_subspaceSizes (j := 1) (h.resolve_left (lt_irrefl _)) hk
  let L : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := Matrix.mulVecLin (Matrix.of fun _ _ ↦ (r : ℝ)⁻¹)
  have h1 : cubeCount L = ℓ.choose r + 1 := by
    have h2 : ({s | ∀ j, ∑ i ∈ s, L (Pi.single i 1) j = 0 ∨ ∑ i ∈ s, L (Pi.single i 1) j = 1} :
        Finset (Finset (Fin ℓ))) = insert ∅ (univ.powersetCard r) := by
      ext s
      have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
      simp [L, hr', ← div_eq_mul_inv, div_eq_one_iff_eq]
    rw [cubeCount_eq_card, h2, card_insert_of_notMem (by simp [hr.ne]), card_powersetCard, card_fin]
  exact subspaceSizes_mono hℓ (by omega) (.inl hk)
    (h1 ▸ cubeCount_mem_subspaceSizes L (by simp) (n := ℓ + 1) (by simp))

/-! ### Sums of powers of two -/

/-- The linear map that sends the unit vectors of the first summand to the unit vectors and the
others to the indicator vectors of the sets `A δ`. -/
noncomputable def familyMap {ι J : Type*} [DecidableEq ι] [Fintype J] (A : J → Finset ι) :
    (ι ⊕ J → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i ↦ LinearMap.proj (.inl i) +
    ∑ δ, (if i ∈ A δ then (1 : ℝ) else 0) • LinearMap.proj (.inr δ)

theorem familyMap_apply {ι J : Type*} [DecidableEq ι] [Fintype J] (A : J → Finset ι)
    (v : ι ⊕ J → ℝ) (i : ι) :
    familyMap A v i = v (.inl i) + ∑ δ, if i ∈ A δ then v (.inr δ) else 0 := by
  simp only [familyMap, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]

/-- **The count for a family of pairwise intersecting sets.** It is the sum of `2^|ι|` and the
numbers `2^(|ι| - |A δ|)`. -/
theorem cubeCount_familyMap {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {A : J → Finset ι} (hA : ∀ δ δ', δ ≠ δ' → (A δ ∩ A δ').Nonempty) :
    cubeCount (familyMap A) =
      2 ^ Fintype.card ι + ∑ δ, 2 ^ (Fintype.card ι - #(A δ)) := by
  classical
  let good (s : Finset ι) (y : Finset J) : Prop :=
    ∀ i, (if i ∈ s then 1 else 0) + #{δ ∈ y | i ∈ A δ} ≤ 1
  have h1 (s : Finset ι) (y : Finset J) (i : ι) :
      ∑ x ∈ s.disjSum y, familyMap A (Pi.single x 1) i =
        (((if i ∈ s then 1 else 0) + #{δ ∈ y | i ∈ A δ} : ℕ) : ℝ) := by
    have h0 (δ : J) : familyMap A (Pi.single (.inr δ) 1) i = if i ∈ A δ then 1 else 0 := by
      rw [familyMap_apply, sum_eq_single δ (fun δ' _ h ↦ by simp [h]) (by simp)]
      simp
    simp only [sum_disjSum, h0]
    simp [familyMap_apply, Pi.single_apply]
  have h2 : cubeCount (familyMap A) = ∑ y : Finset J, #{s : Finset ι | good s y} := by
    rw [cubeCount_eq_card, card_equiv (t := {p : Finset ι × Finset J | good p.1 p.2})
      sumEquiv.toEquiv fun s ↦ ?_]
    · simp only [card_filter, Fintype.sum_prod_type_right]
    · obtain ⟨⟨s, y⟩, rfl⟩ := sumEquiv.symm.surjective s
      simp only [mem_filter_univ, good]
      refine forall_congr' fun i ↦ ?_
      change (∑ x ∈ s.disjSum y, _ = _ ∨ ∑ x ∈ s.disjSum y, _ = _) ↔ _
      rw [h1]
      simp only [RelIso.coe_fn_toEquiv, OrderIso.apply_symm_apply]
      norm_cast
      omega
  have h3 : ∑ y ∈ insert ∅ (univ.image fun δ : J ↦ {δ}), #{s : Finset ι | good s y} =
      ∑ y : Finset J, #{s : Finset ι | good s y} := by
    refine sum_subset (subset_univ _) fun y _ hy ↦ card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
    intro s _ h
    simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists] at hy
    obtain ⟨δ, hδ⟩ := nonempty_iff_ne_empty.2 hy.1
    obtain ⟨δ', hδ', hne⟩ : ∃ δ' ∈ y, δ' ≠ δ := by
      by_contra! h'
      exact hy.2 δ (eq_singleton_iff_unique_mem.2 ⟨hδ, h'⟩).symm
    obtain ⟨i, hi⟩ := hA δ' δ hne
    rw [mem_inter] at hi
    have h4 : #{δ', δ} ≤ #{δ ∈ y | i ∈ A δ} := card_le_card (by grind)
    rw [card_pair hne] at h4
    have := h i
    omega
  rw [h2, ← h3, sum_insert (by simp), sum_image fun _ _ _ _ ↦ singleton_injective.eq_iff.1]
  congr 1
  · rw [filter_eq_self.2, card_univ, Fintype.card_finset]
    intro s _ i
    by_cases h : i ∈ s <;> simp [h]
  · refine sum_congr rfl fun δ _ ↦ ?_
    rw [← card_compl, ← card_powerset]
    congr 1
    ext s
    simp only [mem_filter_univ, mem_powerset, good]
    refine forall_congr' fun i ↦ ?_
    by_cases h : i ∈ s <;> by_cases h' : i ∈ A δ <;> simp [h, h', filter_singleton]

/-- **Sums of powers of two for a family of sets.** For pairwise intersecting subsets `A δ`,
`δ ∈ J`, of a `t`-element set, `2^t + ∑ δ, 2^(t - |A δ|)` lies in `H(n, k)` if `t + |J| ≤ k < n` and
`k + t ≤ n`. -/
theorem two_pow_add_sum_mem_subspaceSizes {J : Type*} [Fintype J] {t : ℕ}
    {A : J → Finset (Fin t)} (hA : ∀ δ δ', δ ≠ δ' → (A δ ∩ A δ').Nonempty)
    (h : t + Fintype.card J ≤ k) (hk : k < n) (hn : k + t ≤ n) :
    2 ^ t + ∑ δ, 2 ^ (t - #(A δ)) ∈ subspaceSizes n k := by
  have h1 := cubeCount_mem_subspaceSizes (familyMap A) (k := t + Fintype.card J)
    (n := t + Fintype.card J + t) (by simp) (by simp)
  rw [cubeCount_familyMap hA, Fintype.card_fin] at h1
  exact subspaceSizes_mono h (by omega) (.inl hk) h1

/-- `2^(k - 1) + 1 ∈ H(2k - 1, k)` for `k ≥ 1`. Proposition 2.1 of arXiv:1712.01763. -/
theorem two_pow_add_one_mem_subspaceSizes (hk : 1 ≤ k) :
    2 ^ (k - 1) + 1 ∈ subspaceSizes (2 * k - 1) k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := cubeCount_mem_subspaceSizes (familyMap fun _ : Unit ↦ (univ : Finset (Fin t)))
    (k := t + 1) (n := t + 1 + t) (by simp) (by simp)
  rw [cubeCount_familyMap fun _ _ h ↦ (h rfl).elim] at h
  simpa [show 2 * (t + 1) - 1 = t + 1 + t by omega] using h

/-- **Sums of two powers of two.** For `r < t < k` the number `2^t + 2^r` lies in `H(n, k)` for all
`n ≥ k + t`, in particular in `H(∞, k)`. Proposition 2.6 of arXiv:1712.01763. -/
theorem two_pow_add_two_pow_mem_subspaceSizes {r t : ℕ} (hr : r < t) (ht : t < k)
    (hn : k + t ≤ n) : 2 ^ t + 2 ^ r ∈ subspaceSizes n k := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin t))) (n := t - r) (by simp)
  have h := two_pow_add_sum_mem_subspaceSizes (J := Unit) (A := fun _ ↦ A) (n := n) (k := k)
    (fun _ _ h ↦ (h rfl).elim) (by simpa) (by omega) hn
  simpa [hA, show t - (t - r) = r by omega] using h

/-- **Sums of two powers of two plus one.** For `r < t ≤ k - 2` the number `2^t + 2^r + 1` lies in
`H(n, k)` for all `n ≥ k + t`, in particular in `H(∞, k)`. Proposition 2.6 of arXiv:1712.01763. -/
theorem two_pow_add_two_pow_add_one_mem_subspaceSizes {r t : ℕ} (hr : r < t) (ht : t + 2 ≤ k)
    (hn : k + t ≤ n) : 2 ^ t + 2 ^ r + 1 ∈ subspaceSizes n k := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin t))) (n := t - r) (by simp)
  have h0 : A.Nonempty := card_pos.1 (by omega)
  have h := two_pow_add_sum_mem_subspaceSizes (J := Bool) (A := fun b ↦ if b then A else univ)
    (n := n) (k := k) (fun b b' h ↦ by cases b <;> cases b' <;> simp_all) (by simpa) (by omega) hn
  simpa [hA, show t - (t - r) = r by omega, add_assoc] using h

/-- **Sums of distinct powers of two.** For `t₀ < t₁ < ⋯ < t_j ≤ k - j` the number `∑ i, 2^(t_i)`
lies in `H(n, k)` for all `n > k` with `n ≥ k + t_j`, in particular in `H(∞, k)`. Proposition 2.7 of
arXiv:1712.01763. -/
theorem sum_two_pow_mem_subspaceSizes {j : ℕ} {t : Fin (j + 1) → ℕ} (ht : StrictMono t)
    (h : t (Fin.last j) + j ≤ k) (hk : k < n) (hn : k + t (Fin.last j) ≤ n) :
    ∑ i, 2 ^ t i ∈ subspaceSizes n k := by
  set T := t (Fin.last j)
  have hT (δ : Fin j) : t δ.castSucc < T := ht (Fin.castSucc_lt_last δ)
  have h1 := two_pow_add_sum_mem_subspaceSizes (n := n) (k := k)
    (A := fun δ : Fin j ↦ {i : Fin T | t δ.castSucc ≤ i}) (fun δ δ' _ ↦ ?_) (by simpa) hk hn
  · rw [Fin.sum_univ_castSucc, add_comm]
    convert h1 using 4 with δ
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin T)))
      (fun i ↦ t δ.castSucc ≤ (i : ℕ))
    have h3 : #{i : Fin T | ¬ t δ.castSucc ≤ (i : ℕ)} = t δ.castSucc := by
      simp only [not_le]
      rw [Fin.card_filter_val_lt, min_eq_right (hT δ).le]
    rw [h3, card_fin] at h2
    omega
  · have h2 := hT δ
    have h3 := hT δ'
    exact ⟨⟨T - 1, by omega⟩, by simp; omega⟩

/-! ### Raising the number by one -/

/-- **Raising the number by one.** Let `L : ℝ^k → ℝ^m` be a linear map such that for every vertex
`v ≠ 0` of the cube some coordinate of `L v` is positive. Then there is a linear map
`ℝ^(k + 1) → ℝ^m` whose count is larger by one, and for `m > 0` it has the same positivity property.
Proposition 2.8 of arXiv:1712.01763. -/
theorem exists_cubeCount_eq_add_one {m : ℕ} (L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hL : ∀ v ∈ cubeVertices (Fin k) ℝ, v ≠ 0 → ∃ j, 0 < L v j) :
    ∃ Λ : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ), cubeCount Λ = cubeCount L + 1 ∧
      (0 < m → ∀ v ∈ cubeVertices (Fin (k + 1)) ℝ, v ≠ 0 → ∃ j, 0 < Λ v j) := by
  let Λ : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) := L ∘ₗ LinearMap.funLeft ℝ ℝ Fin.castSucc +
    LinearMap.pi fun _ ↦ LinearMap.proj (Fin.last k)
  have hΛ (v : Fin k → ℝ) (x : ℝ) (j : Fin m) :
      Λ (Fin.snoc v x : Fin (k + 1) → ℝ) j = L v j + x := by
    have : (Fin.snoc v x : Fin (k + 1) → ℝ) ∘ Fin.castSucc = v := by ext; simp
    simp [Λ, LinearMap.funLeft, this]
  have hc (v : Fin k → ℝ) (x : ℝ) : (Fin.snoc v x : Fin (k + 1) → ℝ) ∈
      cubeVertices (Fin (k + 1)) ℝ ↔ v ∈ cubeVertices (Fin k) ℝ ∧ (x = 0 ∨ x = 1) := by
    simp [cubeVertices, Fin.forall_fin_succ']
  have h0 : (0 : Fin k → ℝ) ∈ cubeVertices (Fin k) ℝ := fun _ ↦ .inl rfl
  refine ⟨Λ, ?_, fun hm v hv hv0 ↦ ?_⟩
  · have h1 : cubeVertices (Fin (k + 1)) ℝ ∩ Λ ⁻¹' cubeVertices (Fin m) ℝ =
        insert (Fin.snoc (0 : Fin k → ℝ) (1 : ℝ) : Fin (k + 1) → ℝ)
          ((fun v ↦ (Fin.snoc v (0 : ℝ) : Fin (k + 1) → ℝ)) ''
            (cubeVertices (Fin k) ℝ ∩ L ⁻¹' cubeVertices (Fin m) ℝ)) := by
      ext v
      induction v using Fin.snocCases with | _ v x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_preimage, hc,
        Fin.snoc_inj]
      constructor
      · rintro ⟨⟨h1, rfl | rfl⟩, h2⟩
        · exact .inr ⟨v, ⟨h1, fun j ↦ by simpa [hΛ] using h2 j⟩, rfl, rfl⟩
        · refine .inl ⟨by_contra fun h ↦ ?_, rfl⟩
          obtain ⟨j, hj⟩ := hL v h1 h
          have := h2 j
          rw [hΛ] at this
          grind
      · rintro (⟨rfl, rfl⟩ | ⟨w, ⟨h1, h2⟩, rfl, rfl⟩)
        · exact ⟨⟨h0, .inr rfl⟩, fun j ↦ by simp [hΛ]⟩
        · exact ⟨⟨h1, .inl rfl⟩, fun j ↦ by simpa [hΛ] using h2 j⟩
    rw [cubeCount, h1, Set.ncard_insert_of_notMem (by simp [Fin.snoc_inj])
      ((finite_cubeVertices.inter_of_left _).image _), Set.ncard_image_of_injective, cubeCount]
    exact fun v w h ↦ (Fin.snoc_inj.1 h).1
  · induction v using Fin.snocCases with | _ v x
    rw [hc] at hv
    simp only [hΛ]
    by_cases h : v = 0
    · refine ⟨⟨0, hm⟩, ?_⟩
      have hx : x ≠ 0 := by
        rintro rfl
        refine hv0 (funext fun i ↦ ?_)
        induction i using Fin.lastCases <;> simp [h]
      simp [h, hv.2.resolve_left hx]
    · obtain ⟨j, hj⟩ := hL v hv.1 h
      exact ⟨j, by rcases hv.2 with h | h <;> linarith⟩

/-- Under the assumption of `exists_cubeCount_eq_add_one` the number `t + 1` lies in
`H(n + 1, k + 1)`, where `t ∈ H(n, k)` is the count of `L`. Proposition 2.8 of arXiv:1712.01763. -/
theorem cubeCount_add_one_mem_subspaceSizes {m : ℕ} (hn : k + m = n)
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hL : ∀ v ∈ cubeVertices (Fin k) ℝ, v ≠ 0 → ∃ j, 0 < L v j) :
    cubeCount L + 1 ∈ subspaceSizes (n + 1) (k + 1) := by
  obtain ⟨Λ, hΛ, -⟩ := exists_cubeCount_eq_add_one L hL
  exact hΛ ▸ cubeCount_mem_subspaceSizes Λ (by simp) (by simp; omega)

/-- `2k - 1 ∈ H(k + 2, k)` for `k ≥ 1`. Proposition 2.1 of arXiv:1712.01763. -/
theorem two_mul_sub_one_mem_subspaceSizes (hk : 1 ≤ k) :
    2 * k - 1 ∈ subspaceSizes (k + 2) k := by
  classical
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let L : (Fin a ⊕ Unit → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.mulVecLin
    (Matrix.of fun j x ↦ x.elim (fun _ ↦ 1) fun _ ↦ if j = 0 then 0 else -1)
  have h1 (s : Finset (Fin a)) (y : Finset Unit) (j : Fin 2) :
      ∑ x ∈ s.disjSum y, L (Pi.single x 1) j = #s - if j = 0 then 0 else (#y : ℝ) := by
    simp only [L, sum_disjSum, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> simp [sub_eq_add_neg]
  have h2 : cubeCount L = ∑ y : Finset Unit, #{s : Finset (Fin a) |
      (#s = 0 ∨ #s = 1) ∧ (#s = #y ∨ #s = #y + 1)} := by
    rw [cubeCount_eq_card, card_equiv (t := {p : Finset (Fin a) × Finset Unit |
      (#p.1 = 0 ∨ #p.1 = 1) ∧ (#p.1 = #p.2 ∨ #p.1 = #p.2 + 1)}) sumEquiv.toEquiv fun s ↦ ?_]
    · simp only [card_filter, Fintype.sum_prod_type_right]
    · obtain ⟨⟨s, y⟩, rfl⟩ := sumEquiv.symm.surjective s
      simp only [mem_filter_univ, RelIso.coe_fn_toEquiv, OrderIso.apply_symm_apply]
      change (∀ j, ∑ x ∈ s.disjSum y, _ = _ ∨ ∑ x ∈ s.disjSum y, _ = _) ↔ _
      simp only [h1, Fin.forall_fin_two]
      simp only [↓reduceIte, one_ne_zero, sub_zero, sub_eq_iff_eq_add']
      norm_cast
  have h3 : ({s | #s = 0 ∨ #s = 1} : Finset (Finset (Fin a))) = insert ∅ (powersetCard 1 univ) := by
    ext s
    simp
  have h4 : ({s | #s = 1} : Finset (Finset (Fin a))) = powersetCard 1 univ := by
    ext s
    simp
  have h5 : cubeCount L = 2 * (a + 1) - 1 := by
    rw [h2, show (univ : Finset (Finset Unit)) = {∅, {()}} from rfl, sum_pair (by simp)]
    have h6 (c : ℕ) : (c = 0 ∨ c = 1) ∧ (c = 0 ∨ c = 0 + 1) ↔ c = 0 ∨ c = 1 := by omega
    have h7 (c : ℕ) : (c = 0 ∨ c = 1) ∧ (c = 1 ∨ c = 1 + 1) ↔ c = 1 := by omega
    simp only [card_empty, card_singleton, h6, h7, h3, h4]
    rw [card_insert_of_notMem (by simp), card_powersetCard, card_fin, Nat.choose_one_right]
    omega
  exact h5 ▸ cubeCount_mem_subspaceSizes L (by simp) (by simp)

end TopComb.CubeIntersections
