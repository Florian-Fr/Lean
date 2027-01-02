module

public import Mathlib.Analysis.Convex.Combination
public import TopComb.GeometryOfNumbers.ShakingIntegerPoints

/-!
# Unimodular lattice simplices and shaking

A multiple `m` of a unimodular simplex in `ℝ^n` with integer vertices is described by its `n + 1`
vertices `v_q` and by the integral affine functions `ℓ_q` with `ℓ_q (v_q) = m` and `ℓ_q (v_p) = 0`
for `p ≠ q`. This description does not distinguish a vertex.

* `LatticeSimplex κ ι m`: the vertices and the affine functions; `LatticeSimplex.carrier`: the
  simplex; `LatticeSimplex.eq_sum_vertex`: barycentric coordinates;
* `LatticeSimplex.exists_direction`: if the simplex is down-closed in the direction `i`, then
  `m e_i = v_r - v_s` for two vertices, and all vertices except `v_r` have the `i`-th coordinate
  `0`.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 6.2.
-/

@[expose] public section

open Finset Function

namespace TopComb.GeometryOfNumbers

/-- **A multiple `m` of a unimodular lattice simplex** in `ℝ^ι` with the vertices `vertex q`,
`q ∈ κ`, and the integral affine functions `x ↦ ∑ i, coef q i * x i + const q` that take the value
`m` at the vertex `q` and the value `0` at the other vertices. -/
structure LatticeSimplex (κ ι : Type*) [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (m : ℕ) where
  /-- The vertices. -/
  vertex : κ → ι → ℤ
  /-- The coefficients of the affine functions. -/
  coef : κ → ι → ℤ
  /-- The constant terms of the affine functions. -/
  const : κ → ℤ
  sum_coef : ∀ i, ∑ q, coef q i = 0
  sum_const : ∑ q, const q = m
  sum_coef_mul : ∀ i k, ∑ q, coef q i * vertex q k = if i = k then (m : ℤ) else 0
  sum_const_mul : ∀ k, ∑ q, const q * vertex q k = 0
  eval_vertex : ∀ q p, ∑ i, coef q i * vertex p i + const q = if q = p then (m : ℤ) else 0
  dvd_sub : ∀ q p k, (m : ℤ) ∣ vertex q k - vertex p k

namespace LatticeSimplex

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {m : ℕ}
  (D : LatticeSimplex κ ι m)

/-- The affine function of the vertex `q`. -/
def height (q : κ) (x : ι → ℝ) : ℝ := ∑ i, (D.coef q i : ℝ) * x i + D.const q

/-- The simplex: the points at which all affine functions are nonnegative. -/
def carrier : Set (ι → ℝ) := {x | ∀ q, 0 ≤ D.height q x}

/-- The vertices as real vectors. -/
def realVertex (q : κ) : ι → ℝ := fun i => D.vertex q i

theorem height_realVertex (q p : κ) :
    D.height q (D.realVertex p) = if q = p then (m : ℝ) else 0 := by
  have h := congrArg (fun k : ℤ => (k : ℝ)) (D.eval_vertex q p)
  simpa [height, realVertex, apply_ite] using h

theorem realVertex_mem (q : κ) : D.realVertex q ∈ D.carrier := fun p => by
  rw [height_realVertex]; split_ifs <;> positivity

theorem sum_height (x : ι → ℝ) : ∑ q, D.height q x = m := by
  simp only [height]
  rw [sum_add_distrib, sum_comm]
  have h1 : ∑ i, ∑ q, (D.coef q i : ℝ) * x i = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_mul]
    have : ∑ q, (D.coef q i : ℝ) = 0 := by exact_mod_cast D.sum_coef i
    rw [this, zero_mul]
  rw [h1, zero_add]
  exact_mod_cast D.sum_const

/-- The barycentric coordinates of a point are the values of the affine functions, divided by
`m`. -/
theorem sum_height_mul (x : ι → ℝ) (k : ι) :
    ∑ q, D.height q x * D.realVertex q k = m * x k := by
  simp only [height, add_mul, sum_mul]
  rw [sum_add_distrib, sum_comm]
  have h1 (i : ι) : ∑ q, (D.coef q i : ℝ) * x i * D.realVertex q k =
      if i = k then (m : ℝ) * x i else 0 := by
    have h2 := congrArg (fun l : ℤ => (l : ℝ)) (D.sum_coef_mul i k)
    simp only [Int.cast_sum, Int.cast_mul, apply_ite (fun l : ℤ => (l : ℝ)), Int.cast_natCast,
      Int.cast_zero] at h2
    have h3 : ∑ q, (D.coef q i : ℝ) * x i * D.realVertex q k =
        (∑ q, (D.coef q i : ℝ) * D.vertex q k) * x i := by
      rw [sum_mul]; exact sum_congr rfl fun q _ => by rw [realVertex]; ring
    rw [h3, h2, ite_mul, zero_mul]
  have h4 : ∑ q, (D.const q : ℝ) * D.realVertex q k = 0 := by
    simp only [realVertex]; exact_mod_cast D.sum_const_mul k
  rw [sum_congr rfl fun i _ => h1 i, h4]
  simp

theorem eq_sum_vertex (hm : 0 < m) (x : ι → ℝ) :
    x = ∑ q, (D.height q x / m) • D.realVertex q := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext k
  have h : ∑ q, (D.height q x / m) * D.realVertex q k =
      (∑ q, D.height q x * D.realVertex q k) / m := by
    rw [sum_div]; exact sum_congr rfl fun q _ => by ring
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, sum_height_mul, mul_div_cancel_left₀ _ hm']

/-- A convex set that contains the vertices contains the simplex. -/
theorem carrier_subset (hm : 0 < m) {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (h : ∀ q, D.realVertex q ∈ K) : D.carrier ⊆ K := fun x hx => by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [D.eq_sum_vertex hm x]
  refine hK.sum_mem (fun q _ => div_nonneg (hx q) (Nat.cast_nonneg m)) ?_ fun q _ => h q
  rw [← sum_div, sum_height, div_self hm']

theorem height_update (q : κ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    D.height q (update x i t) = D.height q x + D.coef q i * (t - x i) := by
  have h (y : ι → ℝ) : ∑ k, (D.coef q k : ℝ) * y k =
      D.coef q i * y i + ∑ k ∈ univ.erase i, (D.coef q k : ℝ) * y k :=
    (add_sum_erase _ _ (mem_univ i)).symm
  rw [height, height, h, h x, sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)],
    update_self]
  ring

/-- **The direction of a down-closed simplex.** If the simplex is down-closed in the direction `i`,
then there are two vertices `v_r` and `v_s` such that the coefficient of `x i` in the affine
functions is `1` for `r`, `-1` for `s` and `0` otherwise, and all vertices except `v_r` have the
`i`-th coordinate `0`. -/
theorem exists_direction (hm : 0 < m) {i : ι} (h : IsDownClosed i D.carrier) :
    ∃ r s, r ≠ s ∧ D.coef r i = 1 ∧ D.coef s i = -1 ∧ (∀ q, q ≠ r → q ≠ s → D.coef q i = 0) ∧
      (∀ q, q ≠ r → D.vertex q i = 0) ∧ D.vertex r i = m := by
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hmul : ∑ q, D.coef q i * D.vertex q i = m := by rw [D.sum_coef_mul]; simp
  obtain ⟨r, hr⟩ : ∃ r, 0 < D.coef r i := by
    by_contra hne
    push Not at hne
    have h1 := (sum_eq_zero_iff_of_nonpos fun q _ => hne q).1 (D.sum_coef i)
    rw [sum_eq_zero fun q hq => by rw [h1 q hq, zero_mul]] at hmul
    omega
  have hzero (q : κ) (hq : 0 < D.coef q i) (p : κ) (hp : p ≠ q) : D.vertex p i = 0 := by
    have h1 := h _ (D.realVertex_mem p)
    have h2 : (0 : ℝ) ≤ D.vertex p i := h1.1
    have h3 := h1.2 0 le_rfl h1.1 q
    rw [height_update, height_realVertex, ite_eq_right hp.symm] at h3
    have h4 : (D.vertex p i : ℝ) ≤ 0 := by
      have h5 : (0 : ℝ) < D.coef q i := by exact_mod_cast hq
      have h6 : 0 ≤ (D.coef q i : ℝ) * (-D.vertex p i) := by
        rw [zero_add, zero_sub] at h3; exact h3
      have := nonneg_of_mul_nonneg_right h6 h5
      linarith
    exact_mod_cast le_antisymm h4 h2
  have h1 : D.coef r i * D.vertex r i = m := by
    rw [← hmul]
    exact (sum_eq_single (f := fun q => D.coef q i * D.vertex q i) r
      (fun q _ hq => by rw [hzero r hr q hq, mul_zero]) fun h2 => absurd (mem_univ r) h2).symm
  have hne : ∃ q, q ≠ r ∧ D.coef q i < 0 := by
    by_contra hne
    push Not at hne
    have h2 := D.sum_coef i
    rw [← add_sum_erase _ _ (mem_univ r)] at h2
    have := sum_nonneg fun q (hq : q ∈ univ.erase r) => hne q (ne_of_mem_erase hq)
    omega
  obtain ⟨s, hsr, hs⟩ := hne
  have h2 : D.coef r i = 1 := by
    obtain ⟨u, hu⟩ := D.dvd_sub r s i
    rw [hzero r hr s hsr, sub_zero] at hu
    rw [hu, mul_left_comm] at h1
    have h3 : D.coef r i * u = 1 := by
      refine mul_left_cancel₀ hmZ.ne' ?_
      rw [h1, mul_one]
    exact (Int.mul_eq_one_iff_eq_one_or_neg_one.1 h3).elim (·.1) fun h4 => by omega
  rw [h2, one_mul] at h1
  have hle (q : κ) (hq : q ≠ r) : D.coef q i ≤ 0 := by
    by_contra h3
    have := hzero q (not_le.1 h3) r hq.symm
    omega
  have h3 := D.sum_coef i
  rw [← add_sum_erase _ _ (mem_univ r), ← add_sum_erase _ _ (mem_erase.2 ⟨hsr, mem_univ s⟩),
    h2] at h3
  have hle' : ∀ q ∈ (univ.erase r).erase s, D.coef q i ≤ 0 := fun q hq =>
    hle q (ne_of_mem_erase (mem_of_mem_erase hq))
  have h4 := sum_nonpos hle'
  have h5 : ∑ q ∈ (univ.erase r).erase s, D.coef q i = 0 := by omega
  refine ⟨r, s, hsr.symm, h2, by omega, fun q hq hqs => ?_, hzero r hr, h1⟩
  exact (sum_eq_zero_iff_of_nonpos hle').1 h5 q
    (mem_erase.2 ⟨hqs, mem_erase.2 ⟨hq, mem_univ q⟩⟩)

end LatticeSimplex

end TopComb.GeometryOfNumbers
