/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.Algebra.BorelProjectiveGenerator

/-!
# Steenrod squares on a graded ring

Let `A = ⨁ₙ Vₙ` be a graded algebra over `ℤ₂`. A family of maps `Sqⁱ : Vₙ → Vᵢ₊ₙ` with the
properties of the Steenrod squares (`Sq⁰ = 1`, `Sqⁿ x = x²` in degree `n`, `Sqⁱ x = 0` for `i`
greater than the degree of `x`, the Cartan formula) is a `TopComb.SquareFamily`. It gives linear
maps `Sqⁱ : A → A` (`SquareFamily.single`) and the total square `Sq = ∑ᵢ Sqⁱ`
(`SquareFamily.total`), which is multiplicative (`SquareFamily.total_mul`).
-/

@[expose] public section

noncomputable section

open DirectSum Finset

namespace TopComb

/-- **A family of Steenrod squares** on the graded algebra `⨁ₙ Vₙ` over `ℤ₂`: maps
`Sqⁱ : Vₙ → Vᵢ₊ₙ` with `Sq⁰ = 1`, `Sqⁿ x = x²` in degree `n`, `Sqⁱ x = 0` for `i` greater than the
degree of `x` and the Cartan formula. -/
structure SquareFamily (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
    [GRing V] [GAlgebra (ZMod 2) V] where
  /-- The square `Sqⁱ` in degree `n`. -/
  sq : ∀ i n, V n →ₗ[ZMod 2] V (i + n)
  sq_zero : ∀ n x, DirectSum.of V (0 + n) (sq 0 n x) = DirectSum.of V n x
  sq_self : ∀ n x, DirectSum.of V (n + n) (sq n n x) = DirectSum.of V n x * DirectSum.of V n x
  sq_eq_zero : ∀ {i n}, n < i → sq i n = 0
  cartan : ∀ k {p q} (x : V p) (y : V q),
    DirectSum.of V _ (sq k (p + q) (GradedMonoid.GMul.mul x y)) =
      ∑ q' ∈ antidiagonal k, DirectSum.of V _ (sq q'.1 p x) * DirectSum.of V _ (sq q'.2 q y)

namespace SquareFamily

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
    [GRing V] [GAlgebra (ZMod 2) V] (S : SquareFamily V)

/-- The square `Sqⁱ` on the graded ring. -/
def single (i : ℕ) : (⨁ n, V n) →ₗ[ZMod 2] ⨁ n, V n :=
  DirectSum.toModule (ZMod 2) ℕ _ fun n => DirectSum.lof (ZMod 2) ℕ V (i + n) ∘ₗ S.sq i n

/-- The square `Sqⁱ` on a homogeneous element. -/
theorem single_of (i : ℕ) {n : ℕ} (x : V n) :
    S.single i (DirectSum.of V n x) = DirectSum.of V (i + n) (S.sq i n x) :=
  DirectSum.toModule_lof (ZMod 2) n x

/-- `Sqⁱ` vanishes on the elements of degrees less than `i`. -/
theorem single_of_eq_zero {i n : ℕ} (h : n < i) (x : V n) :
    S.single i (DirectSum.of V n x) = 0 := by
  rw [single_of, S.sq_eq_zero h, LinearMap.zero_apply, map_zero]

/-- `Sqⁿ x = x²` for `x` of degree `n`. -/
theorem single_of_self {n : ℕ} (x : V n) :
    S.single n (DirectSum.of V n x) = DirectSum.of V n x * DirectSum.of V n x :=
  (S.single_of n x).trans (S.sq_self n x)

/-- `Sq⁰` is the identity. -/
theorem single_zero (z : ⨁ n, V n) : S.single 0 z = z := by
  induction z using DirectSum.induction_on with
  | zero => exact map_zero _
  | of n x => exact (S.single_of 0 x).trans (S.sq_zero n x)
  | add x y hx hy => rw [map_add, hx, hy]

/-- **The Cartan formula** on the graded ring. -/
theorem single_mul (k : ℕ) (z z' : ⨁ n, V n) : S.single k (z * z') =
    ∑ q ∈ antidiagonal k, S.single q.1 z * S.single q.2 z' := by
  induction z using DirectSum.induction_on with
  | zero => simp only [zero_mul, map_zero, sum_const_zero]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, sum_add_distrib]
  | of n x =>
    induction z' using DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero, sum_const_zero]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, sum_add_distrib]
    | of m y =>
      rw [DirectSum.of_mul_of, single_of, S.cartan]
      exact sum_congr rfl fun q _ => by rw [single_of, single_of]

/-- `Sq¹` is a derivation. -/
theorem single_one_mul (z z' : ⨁ n, V n) :
    S.single 1 (z * z') = z * S.single 1 z' + S.single 1 z * z' := by
  rw [single_mul, show antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
    sum_pair (by decide), single_zero, single_zero]

/-- **The total square** `Sq = ∑ᵢ Sqⁱ`. -/
def total : (⨁ n, V n) →ₗ[ZMod 2] ⨁ n, V n :=
  DirectSum.toModule (ZMod 2) ℕ _ fun n =>
    ∑ i ∈ range (n + 1), DirectSum.lof (ZMod 2) ℕ V (i + n) ∘ₗ S.sq i n

/-- The total square of an element of degree less than `M` is `∑_{i < M} Sqⁱ x`. -/
theorem total_of {n M : ℕ} (h : n < M) (x : V n) :
    S.total (DirectSum.of V n x) = ∑ i ∈ range M, S.single i (DirectSum.of V n x) := by
  have h1 : S.total (DirectSum.of V n x) =
      ∑ i ∈ range (n + 1), S.single i (DirectSum.of V n x) := by
    refine (DirectSum.toModule_lof (ZMod 2) n x).trans ?_
    rw [LinearMap.sum_apply]
    exact sum_congr rfl fun i _ => (S.single_of i x).symm
  rw [h1]
  refine sum_subset (range_subset_range.2 h) fun i _ hi => S.single_of_eq_zero ?_ x
  exact not_le.1 fun h => hi (mem_range.2 (Nat.lt_succ_of_le h))

/-- **The total square is multiplicative.** -/
theorem total_mul (z z' : ⨁ n, V n) : S.total (z * z') = S.total z * S.total z' := by
  induction z using DirectSum.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | of n x =>
    induction z' using DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | of m y =>
      rw [DirectSum.of_mul_of, S.total_of (show n + m < n + m + 1 by omega),
        S.total_of n.lt_succ_self, S.total_of m.lt_succ_self, sum_mul_sum, ← sum_product',
        ← sum_fiberwise_of_maps_to (s := range n.succ ×ˢ range m.succ) (t := range (n + m + 1))
          (g := fun q => q.1 + q.2) fun q hq => by
            have := mem_product.1 hq
            simp only [mem_range] at this ⊢
            omega]
      refine sum_congr rfl fun k _ => ?_
      rw [← DirectSum.of_mul_of, single_mul]
      refine (sum_subset (fun q hq => mem_antidiagonal.2 (mem_filter.1 hq).2)
        fun q hq hq' => ?_).symm
      by_cases h : q.1 ≤ n
      · have h' : m < q.2 := by
          by_contra h'
          exact hq' (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le h),
            mem_range.2 (Nat.lt_succ_of_le (not_lt.1 h'))⟩, mem_antidiagonal.1 hq⟩)
        rw [S.single_of_eq_zero h', mul_zero]
      · rw [S.single_of_eq_zero (not_le.1 h), zero_mul]

/-- The total square preserves `1`. -/
theorem total_one : S.total 1 = 1 :=
  (S.total_of (M := 1) one_pos _).trans (by rw [sum_range_one, single_zero]; rfl)

/-- The total square preserves powers. -/
theorem total_pow (z : ⨁ n, V n) (j : ℕ) : S.total (z ^ j) = S.total z ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, total_one]
  | succ j ih => rw [pow_succ, pow_succ, total_mul, ih]

/-- The component of degree `j` of `Sqⁱ z`. -/
theorem degreePart_single (i j : ℕ) (z : ⨁ n, V n) :
    degreePart (ZMod 2) V (i + j) (S.single i z) = S.single i (degreePart (ZMod 2) V j z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n x =>
    rw [single_of]
    by_cases h : j = n
    · subst h
      rw [degreePart_of_same, degreePart_of_same, single_of]
    · rw [degreePart_of_ne h, degreePart_of_ne (by omega), map_zero]

/-- `Sqⁱ z` has no components of degrees less than `i`. -/
theorem degreePart_single_of_lt {i j : ℕ} (h : j < i) (z : ⨁ n, V n) :
    degreePart (ZMod 2) V j (S.single i z) = 0 := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | of n x => rw [single_of, degreePart_of_ne (by omega)]

/-- The total square of a homogeneous element of degree `n` has no components of degrees less than
`n`, and its component of degree `n` is the element. -/
theorem degreePart_total_of {n j : ℕ} (h : j ≤ n) (x : V n) :
    degreePart (ZMod 2) V j (S.total (DirectSum.of V n x)) =
      degreePart (ZMod 2) V j (DirectSum.of V n x) := by
  rw [S.total_of n.lt_succ_self, map_sum, sum_eq_single 0, single_zero]
  · intro i _ hi
    rw [single_of, degreePart_of_ne (by omega)]
  · exact fun h => absurd (mem_range.2 n.succ_pos) h

variable {W : ℕ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod 2) (W i)]
    [GRing W] [GAlgebra (ZMod 2) W] (T : SquareFamily W)

/-- The squares are natural for linear maps given by maps `Vₙ → Wₙ` that commute with them. -/
theorem single_map {f : (⨁ n, V n) →ₗ[ZMod 2] ⨁ n, W n} {f' : ∀ n, V n →ₗ[ZMod 2] W n}
    (hf : ∀ n x, f (DirectSum.of V n x) = DirectSum.of W n (f' n x))
    (h : ∀ i n x, f' (i + n) (S.sq i n x) = T.sq i n (f' n x)) (i : ℕ) (z : ⨁ n, V n) :
    f (S.single i z) = T.single i (f z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n x => rw [single_of, hf, hf, single_of, h]

/-- The total square is natural for linear maps given by maps `Vₙ → Wₙ` that commute with the
squares. -/
theorem total_map {f : (⨁ n, V n) →ₗ[ZMod 2] ⨁ n, W n} {f' : ∀ n, V n →ₗ[ZMod 2] W n}
    (hf : ∀ n x, f (DirectSum.of V n x) = DirectSum.of W n (f' n x))
    (h : ∀ i n x, f' (i + n) (S.sq i n x) = T.sq i n (f' n x)) (z : ⨁ n, V n) :
    f (S.total z) = T.total (f z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n x =>
    rw [S.total_of n.lt_succ_self, map_sum, hf, T.total_of n.lt_succ_self]
    exact sum_congr rfl fun i _ => (S.single_map T hf h i _).trans (by rw [hf])

end SquareFamily

end TopComb
