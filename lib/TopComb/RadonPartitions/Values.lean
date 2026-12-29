module

public import TopComb.RadonPartitions.ProductBound
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TopComb.RadonPartitions.UniqueCommonPartition

/-!
# Radon numbers of products of Euclidean spaces

The convexity structure on `ℝ^n = ℝ^{n_1} × … × ℝ^{n_k}` whose convex sets are the products of
convex sets of the factors has a Radon number that lies between the values for boxes and for all
convex sets. This module determines some of these numbers.

* `productRadonNumber n`: the Radon number for the dimensions `n i`.
* `productRadonNumber_mono`: monotonicity in the number and in the dimensions of the factors.
* `productRadonNumber_one_factor`, `productRadonNumber_two_factors`: for one and for two factors it
  is the Radon number of `ℝ^n`.
* `productRadonNumber_one_mul_mul`, `productRadonNumber_two_mul_mul`,
  `productRadonNumber_one_one_mul_mul`, `productRadonNumber_one_two_mul_mul`,
  `productRadonNumber_one_one_one_mul_mul`: products of `ℝ^m × ℝ^n` with small further factors.

The library counts the least `N` such that every set of `N` points has a Radon partition, so the
Radon number of `ℝ^n` is `n + 2`. In the reference below it is `n`, and all the values are smaller
by two.

## References

* J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73 (1969), 7–30.
-/

@[expose] public section

open Finset Module

namespace TopComb.RadonPartitions

/-- The Radon number of the product of the Euclidean spaces of dimensions `n i`, where the convex
sets are the products of convex sets of the factors. -/
noncomputable def productRadonNumber {κ : Type*} (n : κ → ℕ) : ℕ∞ :=
  (euclideanProduct fun i ↦ EuclideanSpace ℝ (Fin (n i))).radonNumber 2

variable {κ : Type*} {n : κ → ℕ}

/-- **Monotonicity**: the Radon number does not decrease if factors are added and if the dimensions
of the factors are increased. -/
theorem productRadonNumber_mono {κ' : Type*} [Nonempty κ'] {n' : κ' → ℕ} {f : κ' → κ}
    (hf : Function.Injective f) (h : ∀ j, n' j ≤ n (f j)) :
    productRadonNumber n' ≤ productRadonNumber n := by
  classical
  have : Nonempty κ := Nonempty.map f inferInstance
  refine radonNumber_euclideanProduct_mono f
    (fun x i ↦ WithLp.toLp 2 fun a ↦ if hi : ∃ j, f j = i then
      if ha : (a : ℕ) < n' hi.choose then x hi.choose ⟨a, ha⟩ else 0 else 0)
    (fun j ↦ (WithLp.linearEquiv 2 ℝ (Fin (n' j) → ℝ)).symm.toLinearMap ∘ₗ
      (LinearMap.funLeft ℝ ℝ (Fin.castLE (h j))) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin (n (f j)) → ℝ)).toLinearMap) fun x j ↦ ?_
  ext a
  have h1 : ∃ j', f j' = f j := ⟨j, rfl⟩
  have h2 : h1.choose = j := hf h1.choose_spec
  have h3 : ∀ j' (h' : j' = j), (if ha : (a : ℕ) < n' j' then x j' ⟨a, ha⟩ else 0) = x j a := by
    rintro _ rfl
    simp
  simpa [LinearMap.funLeft_apply] using h3 _ h2

/-- The Radon number is at most that of `ℝ^n`, where `n` is the sum of the dimensions. -/
theorem productRadonNumber_le_sum [Fintype κ] [Nonempty κ] (n : κ → ℕ) :
    productRadonNumber n ≤ (∑ i, n i + 2 : ℕ) := by
  have h := radonNumber_euclideanProduct_le_finrank fun i ↦ EuclideanSpace ℝ (Fin (n i))
  simp only [finrank_euclideanSpace_fin] at h
  exact h

/-- The counting bound for Euclidean spaces. -/
theorem productRadonNumber_le_of_lt [Fintype κ] [Nonempty κ] {N : ℕ} (hn : ∀ i, 1 ≤ n i)
    (hN : ∀ i, n i + 2 ≤ N) (h : (Fintype.card κ - 1) * (2 ^ (N - 1) - 1) + N <
      ∑ i, minRadonPartitions (n i) N + ∑ i, n i + Fintype.card κ) :
    productRadonNumber n ≤ N :=
  radonNumber_euclideanProduct_le_of_lt (by simpa using hn) (by simpa using hN) (by simpa using h)

/-! ### Lower bounds -/

section LowerBounds

variable {ι ι' E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Radon partitions of a subfamily extend to the whole family. -/
theorem IsRadonPart.of_comp {p : ι → E} {f : ι' → ι} {A : Finset ι'} {B : Finset ι}
    (h : IsRadonPart (fun k ↦ p (f k)) A) (hA : ∀ k ∈ A, f k ∈ B) (hA' : ∀ k ∉ A, f k ∉ B) :
    IsRadonPart p B := by
  refine h.mono (Set.inter_subset_inter (convexHull_mono ?_) (convexHull_mono ?_))
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨f k, hA k hk, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨f k, hA' k hk, rfl⟩

/-- Two sets of points that are separated by a linear functional do not form a Radon partition. -/
theorem not_isRadonPart_of_separated {p : ι → E} {A : Finset ι} (φ : E →ₗ[ℝ] ℝ) {a b : ℝ}
    (hab : a < b) (h : ∀ k ∈ A, φ (p k) ≤ a) (h' : ∀ k ∉ A, b ≤ φ (p k)) :
    ¬ IsRadonPart p A := by
  rintro ⟨x, hx, hx'⟩
  have h1 : φ x ≤ a := by
    refine convexHull_min ?_ (convex_halfSpace_le φ.isLinear a) hx
    rintro _ ⟨k, hk, rfl⟩
    exact h k hk
  have h2 : b ≤ φ x := by
    refine convexHull_min ?_ (convex_halfSpace_ge φ.isLinear b) hx'
    rintro _ ⟨k, hk, rfl⟩
    exact h' k hk
  linarith

end LowerBounds

/-- **A line and two factors, lower bound** (J. Eckhoff, *Der Satz von Radon in konvexen
Produktstrukturen II*, formula (11.1)): there are `m + n + 2` points in `ℝ × ℝ^m × ℝ^n` whose
projections have no common Radon partition. -/
theorem le_productRadonNumber_one_mul_mul (m n : ℕ) :
    ((m + n + 3 : ℕ) : ℕ∞) ≤ productRadonNumber ![1, m, n] := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_unique_common_partition (E := EuclideanSpace ℝ (Fin m))
    (F := EuclideanSpace ℝ (Fin n))
  let z : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1) ⊕
      Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1) → EuclideanSpace ℝ (Fin 1) :=
    Sum.elim (fun _ ↦ 0) fun _ ↦ EuclideanSpace.single 0 1
  have h := lt_radonNumber_euclideanProduct (E := fun i ↦ EuclideanSpace ℝ (Fin (![1, m, n] i)))
    (fun k ↦ Fin.cons (z k) (Fin.cons (x k) (Fin.cons (y k) finZeroElim))) fun A ↦ by
      by_contra! hA
      have h0 : IsRadonPart z A := hA 0
      have h1 : IsRadonPart x A := hA 1
      have h2 : IsRadonPart y A := hA 2
      have key : ∀ B, (∀ i, Sum.inl i ∈ B) → (∀ j, Sum.inr j ∉ B) → ¬ IsRadonPart z B := by
        intro B hB hB'
        refine not_isRadonPart_of_separated (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap
          (a := 0) (b := 1) one_pos ?_ ?_
        · rintro (i | j) hk
          · simp [z]
          · exact absurd hk (hB' j)
        · rintro (i | j) hk
          · exact absurd (hB i) hk
          · simp [z]
      rcases hxy A h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact key A h3 h4 h0
      · exact key Aᶜ (fun i ↦ mem_compl.2 (h3 i)) (fun j hj ↦ mem_compl.1 hj (h4 j))
          (isRadonPart_compl_iff.2 h0)
  refine le_trans (le_of_eq ?_) h
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]
  congr 1
  ring

/-- **Two factors, lower bound** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*,
formula (9.1)): there are `m + n + 1` points in `ℝ^m × ℝ^n` whose projections have no common Radon
partition. -/
theorem le_productRadonNumber_two_factors (m n : ℕ) :
    ((m + n + 2 : ℕ) : ℕ∞) ≤ productRadonNumber ![m, n] := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_unique_common_partition (E := EuclideanSpace ℝ (Fin m))
    (F := EuclideanSpace ℝ (Fin n))
  -- Leave out one of the points.
  let c : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1) ⊕
      Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1) := .inr 0
  have h := lt_radonNumber_euclideanProduct (ι := {k // k ≠ c})
    (E := fun i ↦ EuclideanSpace ℝ (Fin (![m, n] i)))
    (fun k ↦ Fin.cons (x k) (Fin.cons (y k) finZeroElim)) fun A ↦ by
      by_contra! hA
      have h1 : IsRadonPart (fun k : {k // k ≠ c} ↦ x k) A := hA 0
      have h2 : IsRadonPart (fun k : {k // k ≠ c} ↦ y k) A := hA 1
      let B := A.map (Function.Embedding.subtype _)
      have hc : c ∉ B := fun h ↦ by simp [B] at h
      have hB : ∀ k ∈ A, (k : _ ⊕ _) ∈ B := fun k hk ↦
        mem_map_of_mem (Function.Embedding.subtype _) hk
      have hB' : ∀ k ∉ A, (k : _ ⊕ _) ∉ B := fun k hk h ↦ hk (by simpa [B, k.2] using h)
      have hC : ∀ k ∉ A, (k : _ ⊕ _) ∉ insert c B := fun k hk h ↦
        (mem_insert.1 h).elim k.2 (hB' k hk)
      have h3 := hxy B (h1.of_comp hB hB') (h2.of_comp hB hB')
      have h4 := hxy (insert c B) (h1.of_comp (fun k hk ↦ mem_insert_of_mem (hB k hk)) hC)
        (h2.of_comp (fun k hk ↦ mem_insert_of_mem (hB k hk)) hC)
      rcases h3 with h3 | h3
      · rcases h4 with h4 | h4
        · exact h4.2 0 (mem_insert_self c B)
        · exact h4.1 0 (mem_insert_of_mem (h3.1 0))
      · exact hc (h3.2 0)
  refine le_trans (le_of_eq ?_) h
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  congr 1
  lia

/-! ### Values -/

/-- **One factor** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, formula
(6.3)): Radon's theorem, the Radon number of `ℝ^n` is `n + 2`. -/
theorem productRadonNumber_one_factor (n : ℕ) : productRadonNumber ![n] = (n + 2 : ℕ) := by
  classical
  refine le_antisymm (by simpa using productRadonNumber_le_sum ![n]) ?_
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin (n + 1)) (k := ℝ) (P := EuclideanSpace ℝ (Fin n)) (by simp)
  have h := lt_radonNumber_euclideanProduct (E := fun i ↦ EuclideanSpace ℝ (Fin (![n] i)))
    (fun k ↦ Fin.cons (b k) finZeroElim) fun A ↦ ⟨0, fun hA ↦ by
      have hA : IsRadonPart b A := hA
      obtain ⟨w, hw0, hw, hwb, -⟩ := hA.exists_dependence
      refine hw0 (funext ((affineIndependent_iff_of_fintype ℝ b).1 b.ind w hw ?_))
      rw [weightedVSub_eq_linear_combination _ hw, hwb]⟩
  rwa [Fintype.card_fin] at h

/-- **Two factors** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, formula
(9.1)): the Radon number of the products of convex sets in `ℝ^m` and `ℝ^n` is `m + n + 2`, the same
as for all convex sets in `ℝ^{m + n}`. -/
theorem productRadonNumber_two_factors (m n : ℕ) :
    productRadonNumber ![m, n] = (m + n + 2 : ℕ) :=
  le_antisymm (by simpa using productRadonNumber_le_sum ![m, n])
    (le_productRadonNumber_two_factors m n)

/-- **A line and two factors** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*,
formula (11.1)): the Radon number of the products of convex sets in `ℝ`, `ℝ^m` and `ℝ^n` is
`m + n + 3`, the same as for all convex sets in `ℝ^{m + n + 1}`. -/
theorem productRadonNumber_one_mul_mul (m n : ℕ) :
    productRadonNumber ![1, m, n] = (m + n + 3 : ℕ) := by
  refine le_antisymm ?_ (le_productRadonNumber_one_mul_mul m n)
  have h := productRadonNumber_le_sum ![1, m, n]
  rwa [show ∑ i, ![1, m, n] i + 2 = m + n + 3 by
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, univ_eq_empty,
      sum_empty]
    ring] at h

/-- Binomial coefficients increase towards the middle. -/
theorem choose_le_choose_of_add_le {a i j : ℕ} (hij : i ≤ j) (h : i + j ≤ a) :
    a.choose i ≤ a.choose j := by
  have key : ∀ k, i ≤ k → k ≤ a / 2 → a.choose i ≤ a.choose k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ k hk ih => exact fun h ↦ (ih (by lia)).trans (Nat.choose_le_succ_of_lt_half_left h)
  by_cases hj : j ≤ a / 2
  · exact key j hij hj
  · rw [← Nat.choose_symm (show j ≤ a by lia)]
    exact key (a - j) (by lia) (by lia)

/-- The two terms for `ℝ^m` and `ℝ^n` in the counting bound for `m + n + 3` points. -/
theorem minRadonPartitions_add_minRadonPartitions (m n : ℕ) :
    minRadonPartitions m (m + n + 3) + minRadonPartitions n (m + n + 3) =
      2 ^ (m + n + 2) + (m + n + 2).choose (n + 1) := by
  have h := sum_add_minRadonPartitions (n := n) (s := m + n + 3) (by lia)
  rw [show m + n + 3 - 1 = m + n + 2 by lia] at h
  rw [← h, minRadonPartitions, show m + n + 3 - m - 1 = n + 1 + 1 by lia,
    show m + n + 3 - 1 = m + n + 2 by lia, sum_range_succ]
  ring

/-- The values of `f(1, s)` and `f(2, s)` for `s = m + n + 3`, without subtractions. -/
theorem minRadonPartitions_one_two (S : ℕ) :
    minRadonPartitions 1 (S + 3) + (S + 3) = 2 ^ (S + 2) ∧
      2 * minRadonPartitions 2 (S + 3) + (S + 3) * (S + 2) + 2 = 2 * 2 ^ (S + 2) := by
  have h1 := sum_add_minRadonPartitions (n := 1) (s := S + 3) (by lia)
  have h2 := sum_add_minRadonPartitions (n := 2) (s := S + 3) (by lia)
  have h3 := Nat.choose_succ_right_eq (S + 2) 1
  rw [show S + 3 - 1 = S + 2 by lia, sum_range_succ, sum_range_one, Nat.choose_zero_right,
    Nat.choose_one_right] at h1
  rw [show S + 3 - 1 = S + 2 by lia, sum_range_succ, sum_range_succ, sum_range_one,
    Nat.choose_zero_right, Nat.choose_one_right] at h2
  rw [Nat.choose_one_right, show S + 2 - 1 = S + 1 by lia] at h3
  refine ⟨by lia, ?_⟩
  nlinarith

/-- The binomial coefficients `C(S + 2, 2)` and `C(S + 2, 3)`. -/
theorem choose_two_three (S : ℕ) :
    2 * (S + 2).choose 2 = (S + 2) * (S + 1) ∧
      6 * (S + 2).choose 3 = (S + 2) * (S + 1) * S := by
  have h1 := Nat.choose_succ_right_eq (S + 2) 1
  have h2 := Nat.choose_succ_right_eq (S + 2) 2
  rw [Nat.choose_one_right, show S + 2 - 1 = S + 1 by lia] at h1
  rw [show S + 2 - 2 = S by lia] at h2
  refine ⟨by lia, ?_⟩
  rw [← h1]
  linarith

/-- **A plane and two factors** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*,
formula (11.2)): the Radon number of the products of convex sets in `ℝ^2`, `ℝ^m` and `ℝ^n` is
`m + n + 3` for `m, n ≥ 2`. -/
theorem productRadonNumber_two_mul_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    productRadonNumber ![2, m, n] = (m + n + 3 : ℕ) := by
  refine le_antisymm (productRadonNumber_le_of_lt ?_ ?_ ?_)
    ((le_productRadonNumber_one_mul_mul m n).trans (productRadonNumber_mono (f := id) ?_ ?_))
  · intro i
    fin_cases i <;> simp <;> lia
  · intro i
    fin_cases i <;> simp <;> lia
  · have h1 := minRadonPartitions_add_minRadonPartitions m n
    obtain ⟨h2, h3⟩ := minRadonPartitions_one_two (m + n)
    have h4 : (m + n + 2).choose 3 ≤ (m + n + 2).choose (n + 1) :=
      choose_le_choose_of_add_le (by lia) (by lia)
    have h5 := (choose_two_three (m + n)).2
    have h6 : 3 * ((m + n) * (m + n + 5)) < (m + n + 2) * (m + n + 1) * (m + n) := by
      have : 4 ≤ m + n := by lia
      generalize m + n = S at *
      obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le this
      nlinarith [Nat.zero_le (T * T * T), Nat.zero_le (T * T)]
    have hP : 1 ≤ 2 ^ (m + n + 2) := Nat.one_le_two_pow
    have hsum : ∑ i, ![2, m, n] i = 2 + (m + n) := by
      simp [Fin.sum_univ_succ]
    have hf : ∑ i, minRadonPartitions (![2, m, n] i) (m + n + 3) =
        minRadonPartitions 2 (m + n + 3) +
          (minRadonPartitions m (m + n + 3) + minRadonPartitions n (m + n + 3)) := by
      simp [Fin.sum_univ_succ]
    rw [hsum, hf, h1, Fintype.card_fin, show m + n + 3 - 1 = m + n + 2 by lia]
    generalize m + n = S at *
    generalize 2 ^ (S + 2) = P at *
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by lia⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  · exact Function.injective_id
  · intro i
    fin_cases i <;> simp

/-- If one of `m, n ≥ 1` is at least two, then the middle binomial coefficients are larger than
`3 (m + n)`. -/
theorem three_mul_add_lt_choose {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : 3 ≤ m + n) :
    3 * (m + n) < (m + n + 2).choose (n + 1) := by
  have h4 : (m + n + 2).choose 2 ≤ (m + n + 2).choose (n + 1) :=
    choose_le_choose_of_add_le (by lia) (by lia)
  have h5 := (choose_two_three (m + n)).1
  generalize m + n = S at *
  nlinarith

/-- **Two lines and two factors** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen
II*, formula (11.3)): the Radon number of the products of convex sets in `ℝ`, `ℝ`, `ℝ^m` and `ℝ^n`
is `m + n + 3` for `m, n ≥ 1`. -/
theorem productRadonNumber_one_one_mul_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    productRadonNumber ![1, 1, m, n] = (m + n + 3 : ℕ) := by
  refine le_antisymm (productRadonNumber_le_of_lt ?_ ?_ ?_)
    ((le_productRadonNumber_one_mul_mul m n).trans (productRadonNumber_mono (f := Fin.succ) ?_ ?_))
  · intro i
    fin_cases i <;> simp <;> lia
  · intro i
    fin_cases i <;> simp <;> lia
  · have h1 := minRadonPartitions_add_minRadonPartitions m n
    obtain ⟨h2, h3⟩ := minRadonPartitions_one_two (m + n)
    have h6 : 2 * (m + n) < (m + n + 2).choose (n + 1) := by
      by_cases h : 3 ≤ m + n
      · exact lt_of_le_of_lt (by lia) (three_mul_add_lt_choose hm hn h)
      · obtain rfl : m = 1 := by lia
        obtain rfl : n = 1 := by lia
        decide
    have hP : 1 ≤ 2 ^ (m + n + 2) := Nat.one_le_two_pow
    have hsum : ∑ i, ![1, 1, m, n] i = 2 + (m + n) := by
      simp [Fin.sum_univ_succ]
      ring
    have hf : ∑ i, minRadonPartitions (![1, 1, m, n] i) (m + n + 3) =
        2 * minRadonPartitions 1 (m + n + 3) +
          (minRadonPartitions m (m + n + 3) + minRadonPartitions n (m + n + 3)) := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hsum, hf, h1, Fintype.card_fin, show m + n + 3 - 1 = m + n + 2 by lia]
    generalize m + n = S at *
    generalize 2 ^ (S + 2) = P at *
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by lia⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  · exact Fin.succ_injective _
  · intro i
    fin_cases i <;> simp

/-- **A line, a plane and two factors** (J. Eckhoff, *Der Satz von Radon in konvexen
Produktstrukturen II*, formula (11.4)): the Radon number of the products of convex sets in `ℝ`,
`ℝ^2`, `ℝ^m` and `ℝ^n` is `m + n + 3` for `m, n ≥ 2`, `(m, n) ≠ (2, 2)`. -/
theorem productRadonNumber_one_two_mul_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : 5 ≤ m + n) :
    productRadonNumber ![1, 2, m, n] = (m + n + 3 : ℕ) := by
  refine le_antisymm (productRadonNumber_le_of_lt ?_ ?_ ?_)
    ((le_productRadonNumber_one_mul_mul m n).trans (productRadonNumber_mono (f := Fin.succ) ?_ ?_))
  · intro i
    fin_cases i <;> simp <;> lia
  · intro i
    fin_cases i <;> simp <;> lia
  · have h1 := minRadonPartitions_add_minRadonPartitions m n
    obtain ⟨h2, h3⟩ := minRadonPartitions_one_two (m + n)
    have h4 : (m + n + 2).choose 3 ≤ (m + n + 2).choose (n + 1) :=
      choose_le_choose_of_add_le (by lia) (by lia)
    have h5 := (choose_two_three (m + n)).2
    have h6 : 3 * ((m + n) * (m + n + 7)) < (m + n + 2) * (m + n + 1) * (m + n) := by
      generalize m + n = S at *
      obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (T * T * T), Nat.zero_le (T * T)]
    have hP : 1 ≤ 2 ^ (m + n + 2) := Nat.one_le_two_pow
    have hsum : ∑ i, ![1, 2, m, n] i = 3 + (m + n) := by
      simp [Fin.sum_univ_succ]
      ring
    have hf : ∑ i, minRadonPartitions (![1, 2, m, n] i) (m + n + 3) =
        minRadonPartitions 1 (m + n + 3) + minRadonPartitions 2 (m + n + 3) +
          (minRadonPartitions m (m + n + 3) + minRadonPartitions n (m + n + 3)) := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hsum, hf, h1, Fintype.card_fin, show m + n + 3 - 1 = m + n + 2 by lia]
    generalize m + n = S at *
    generalize 2 ^ (S + 2) = P at *
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by lia⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  · exact Fin.succ_injective _
  · intro i
    fin_cases i <;> simp

/-- **Three lines and two factors** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen
II*, formula (11.5)): the Radon number of the products of convex sets in `ℝ`, `ℝ`, `ℝ`, `ℝ^m` and
`ℝ^n` is `m + n + 3` for `m, n ≥ 1`, `(m, n) ≠ (1, 1)`. -/
theorem productRadonNumber_one_one_one_mul_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : 3 ≤ m + n) :
    productRadonNumber ![1, 1, 1, m, n] = (m + n + 3 : ℕ) := by
  refine le_antisymm (productRadonNumber_le_of_lt ?_ ?_ ?_)
    ((le_productRadonNumber_one_mul_mul m n).trans (productRadonNumber_mono
      (f := fun i ↦ i.succ.succ) ?_ ?_))
  · intro i
    fin_cases i <;> simp <;> lia
  · intro i
    fin_cases i <;> simp <;> lia
  · have h1 := minRadonPartitions_add_minRadonPartitions m n
    obtain ⟨h2, h3⟩ := minRadonPartitions_one_two (m + n)
    have h6 := three_mul_add_lt_choose hm hn h
    have hP : 1 ≤ 2 ^ (m + n + 2) := Nat.one_le_two_pow
    have hsum : ∑ i, ![1, 1, 1, m, n] i = 3 + (m + n) := by
      simp [Fin.sum_univ_succ]
      ring
    have hf : ∑ i, minRadonPartitions (![1, 1, 1, m, n] i) (m + n + 3) =
        3 * minRadonPartitions 1 (m + n + 3) +
          (minRadonPartitions m (m + n + 3) + minRadonPartitions n (m + n + 3)) := by
      simp [Fin.sum_univ_succ]
      ring
    rw [hsum, hf, h1, Fintype.card_fin, show m + n + 3 - 1 = m + n + 2 by lia]
    generalize m + n = S at *
    generalize 2 ^ (S + 2) = P at *
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by lia⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  · exact (Fin.succ_injective _).comp (Fin.succ_injective _)
  · intro i
    fin_cases i <;> simp

end TopComb.RadonPartitions
