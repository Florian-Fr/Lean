/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.Algebra.BorelProjectiveSquares
public import Mathlib.Algebra.Field.ZMod

/-!
# The equation `Sq(uₙ) = d + e u + u²`

Let `A` be a graded algebra over `ℤ₂` with Steenrod squares, and let `u` be an element of `A` with
components `u₀ = v ∈ ℤ₂`, `uₘ ≠ 0` and `uᵢ = 0` if `m` does not divide `i`. We consider the two
equations

* `Sq(uₙ) = d + e u + u²`, where `Sq` is the total square and `d, e ∈ ℤ₂`,
* `d + e u = Sq¹ u + ∑ⱼ (n - j) uⱼ`.

The first one implies `v² + e v + d = 0`; it implies `e = 0` if `m < n`, and `n = 2m` and
`uₙ = uₘ²` if moreover `uₘ² ≠ 0`. The second one implies `e = 0` if `n ≥ 2`, `uₙ ≠ 0` and
`uₙ₋₁ = 0`, and `e = 1` if `n = 2` and `m = 1`.

These facts are used for Theorems VII.3.2 and VII.3.3 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), pp. 382–385.
-/

@[expose] public section

noncomputable section

open DirectSum Finset

namespace TopComb.SquareFamily

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
    [GRing V] [GAlgebra (ZMod 2) V] (S : SquareFamily V)

omit [GAlgebra (ZMod 2) V] in
/-- In a `ℤ₂`-algebra `x + x = 0`. -/
theorem add_self_ring (x : ⨁ i, V i) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

section Components

variable {u : ⨁ i, V i} {v : ZMod 2} {m : ℕ}
  (hv : degreePart (ZMod 2) V 0 u = algebraMap (ZMod 2) _ v)

include hv in
/-- The products with the component of degree zero cancel in `u²`. -/
theorem zero_mul_add_mul_zero (x : ⨁ i, V i) :
    degreePart (ZMod 2) V 0 u * x + x * degreePart (ZMod 2) V 0 u = 0 := by
  rw [hv, Algebra.commutes, add_self_ring]

variable (hm : 1 ≤ m) (hz : ∀ i, ¬ m ∣ i → degreePart (ZMod 2) V i u = 0)

include hv hm hz in
/-- The component of degree `m` of `u²` vanishes. -/
theorem degreePart_mul_self : degreePart (ZMod 2) V m (u * u) = 0 := by
  classical
  rw [degreePart_mul]
  refine (sum_subset (s₁ := {(0, m), (m, 0)}) (fun q hq => ?_) fun q hq hq' => ?_).symm.trans ?_
  · rcases mem_insert.1 hq with rfl | h
    · exact mem_antidiagonal.2 (zero_add m)
    · rw [mem_singleton.1 h]
      exact mem_antidiagonal.2 (add_zero m)
  · have h := mem_antidiagonal.1 hq
    rw [hz q.1, zero_mul]
    rintro ⟨j, hj⟩
    refine hq' (mem_insert.2 ?_)
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact Or.inl (Prod.ext (by simpa using hj) (by simp only at *; omega))
    · have := Nat.le_mul_of_pos_right m h0
      exact Or.inr (mem_singleton.2 (Prod.ext (by simp only; omega) (by simp only; omega)))
  · rw [sum_pair (fun h => by have := congrArg Prod.fst h; simp only at this; omega)]
    exact zero_mul_add_mul_zero hv _

include hv hm hz in
/-- The component of degree `2m` of `u²` is `uₘ²`. -/
theorem degreePart_two_mul_mul_self : degreePart (ZMod 2) V (m + m) (u * u) =
    degreePart (ZMod 2) V m u * degreePart (ZMod 2) V m u := by
  classical
  rw [degreePart_mul]
  refine (sum_subset (s₁ := {(m, m), (0, m + m), (m + m, 0)}) (fun q hq => ?_)
    fun q hq hq' => ?_).symm.trans ?_
  · simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> exact mem_antidiagonal.2 (by simp)
  · have h := mem_antidiagonal.1 hq
    rw [hz q.1, zero_mul]
    rintro ⟨j, hj⟩
    refine hq' ?_
    simp only [mem_insert, mem_singleton]
    rcases Nat.lt_or_ge j 3 with h3 | h3
    · interval_cases j
      · exact Or.inr (Or.inl (Prod.ext (by simpa using hj) (by simp only at *; omega)))
      · exact Or.inl (Prod.ext (by simp only at *; omega) (by simp only at *; omega))
      · exact Or.inr (Or.inr (Prod.ext (by simp only at *; omega) (by simp only at *; omega)))
    · have := Nat.mul_le_mul_left m h3
      omega
  · rw [sum_insert, sum_pair (fun h => by have := congrArg Prod.fst h; simp only at this; omega),
      zero_mul_add_mul_zero hv, add_zero]
    simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
    omega

end Components

section Total

variable {u : ⨁ i, V i} {v d e : ZMod 2} {n : ℕ} (hn : 1 ≤ n)
  (hv : degreePart (ZMod 2) V 0 u = algebraMap (ZMod 2) _ v)
  (hE : S.total (degreePart (ZMod 2) V n u) = algebraMap (ZMod 2) _ d + e • u + u * u)

include hn hv hE in
/-- **The component of degree zero** of `Sq(uₙ) = d + e u + u²`: `v² + e v + d = 0`. -/
theorem root_of_total [Nontrivial (⨁ i, V i)] : d + e * v + v * v = 0 := by
  have h := congrArg (degreePart (ZMod 2) V 0) hE
  rw [degreePart_apply (R := ZMod 2) n u, S.degreePart_total_of (Nat.zero_le n),
    degreePart_of_ne (by omega), map_add, map_add, degreePart_zero_algebraMap, map_smul, hv,
    degreePart_mul, Nat.antidiagonal_zero, sum_singleton, hv, ← map_mul, Algebra.smul_def,
    ← map_mul, ← map_add, ← map_add] at h
  exact (algebraMap (ZMod 2) (⨁ i, V i)).injective (h.symm.trans (map_zero _).symm)

variable {m : ℕ} (hm : 1 ≤ m) (hz : ∀ i, ¬ m ∣ i → degreePart (ZMod 2) V i u = 0)
  (hum : degreePart (ZMod 2) V m u ≠ 0) (hmn : m < n)

include hv hE hm hz hum hmn in
/-- **The component of degree `m < n`** of `Sq(uₙ) = d + e u + u²`: the coefficient `e` is
zero. -/
theorem coeff_eq_zero_of_total : e = 0 := by
  have h := congrArg (degreePart (ZMod 2) V m) hE
  rw [degreePart_apply (R := ZMod 2) n u, S.degreePart_total_of hmn.le,
    degreePart_of_ne hmn.ne, map_add, map_add, degreePart_algebraMap (by omega), map_smul,
    degreePart_mul_self hv hm hz, zero_add, add_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_right hum

include hv hE hm hz hum hmn in
/-- **The component of degree `2m`** of `Sq(uₙ) = d + e u + u²`: if `m < n` and `uₘ² ≠ 0`, then
`n = 2m` and `uₙ = uₘ²`. -/
theorem eq_two_mul_of_total (hsq : degreePart (ZMod 2) V m u * degreePart (ZMod 2) V m u ≠ 0) :
    n = m + m ∧ degreePart (ZMod 2) V n u =
      degreePart (ZMod 2) V m u * degreePart (ZMod 2) V m u := by
  have he := S.coeff_eq_zero_of_total hv hE hm hz hum hmn
  have h := congrArg (degreePart (ZMod 2) V (m + m)) hE
  rw [map_add, map_add, degreePart_algebraMap (by omega), he, zero_smul, map_zero, zero_add,
    zero_add, degreePart_two_mul_mul_self hv hm hz] at h
  have hn2 : n = m + m := by
    rcases lt_trichotomy n (m + m) with h1 | h1 | h1
    · have h2 : degreePart (ZMod 2) V n u = 0 := hz n (by
        rintro ⟨j, rfl⟩
        rcases Nat.lt_or_ge j 2 with h3 | h3
        · interval_cases j <;> omega
        · have := Nat.mul_le_mul_left m h3
          omega)
      rw [h2, map_zero, map_zero] at h
      exact absurd h.symm hsq
    · exact h1
    · rw [degreePart_apply (R := ZMod 2) n u, S.degreePart_total_of h1.le,
        degreePart_of_ne h1.ne] at h
      exact absurd h.symm hsq
  refine ⟨hn2, ?_⟩
  subst hn2
  rwa [degreePart_apply (R := ZMod 2) (m + m) u, S.degreePart_total_of le_rfl,
    degreePart_of_same] at h

end Total

section First

variable {u : ⨁ i, V i} {d e : ZMod 2} {n : ℕ}
  (hE : algebraMap (ZMod 2) _ d + e • u = S.single 1 u +
    ∑ j ∈ range (n + 1), ((n - j : ℕ) : ZMod 2) • degreePart (ZMod 2) V j u)

omit [GAlgebra (ZMod 2) V] in
/-- The component of degree `i ≤ n` of `∑ⱼ (n - j) uⱼ`. -/
theorem degreePart_weight {i : ℕ} (hi : i ≤ n) : degreePart (ZMod 2) V i
    (∑ j ∈ range (n + 1), ((n - j : ℕ) : ZMod 2) • degreePart (ZMod 2) V j u) =
      ((n - i : ℕ) : ZMod 2) • degreePart (ZMod 2) V i u := by
  rw [map_sum, sum_eq_single i (fun j _ hj => ?_) fun h =>
    absurd (mem_range.2 (Nat.lt_succ_of_le hi)) h, map_smul, degreePart_degreePart_same]
  rw [map_smul, degreePart_degreePart_ne hj.symm, smul_zero]

include hE in
/-- If `d + e u = Sq¹ u + ∑ⱼ (n - j) uⱼ`, `n ≥ 2`, `uₙ ≠ 0` and `uₙ₋₁ = 0`, then `e = 0`. -/
theorem coeff_eq_zero_of_first {k : ℕ} (hk : 1 ≤ k) (hn : n = 1 + k)
    (hun : degreePart (ZMod 2) V n u ≠ 0) (hun' : degreePart (ZMod 2) V k u = 0) : e = 0 := by
  have h := congrArg (degreePart (ZMod 2) V n) hE
  rw [map_add, map_add, degreePart_weight le_rfl, degreePart_algebraMap (by omega), map_smul,
    Nat.sub_self, Nat.cast_zero, zero_smul, add_zero, zero_add] at h
  subst hn
  rw [degreePart_single, hun', map_zero] at h
  exact (smul_eq_zero.1 h).resolve_right hun

include hE in
/-- If `d + e u = Sq¹ u + ∑ⱼ (2 - j) uⱼ` and `u₁ ≠ 0`, then `e = 1`. -/
theorem coeff_eq_one_of_first (hn : n = 2) (hu : degreePart (ZMod 2) V 1 u ≠ 0) : e = 1 := by
  subst hn
  have h := congrArg (degreePart (ZMod 2) V 1) hE
  rw [map_add, map_add, degreePart_weight (by omega), degreePart_algebraMap one_ne_zero, map_smul,
    show ((2 - 1 : ℕ) : ZMod 2) = 1 from rfl, one_smul, zero_add] at h
  rw [show degreePart (ZMod 2) V 1 (S.single 1 u) = 0 from (S.degreePart_single 1 0 u).trans
    ((congrArg _ (degreePart_apply (R := ZMod 2) 0 u)).trans (S.single_of_eq_zero one_pos _)),
    zero_add] at h
  have h1 : (e - 1) • degreePart (ZMod 2) V 1 u = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hu)

end First

end TopComb.SquareFamily
