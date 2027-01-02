module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import TopComb.Planar.CrossingIndex

/-!
# Balanced polygons

A closed polygon with the vertices `p 0, …, p (n - 1)` is balanced if for every direction the sum of
the sides `p (i + 1) - p i` that are parallel to this direction is zero. The condition does not
depend on the first vertex, on the orientation, and on the division of a side into collinear sides.
A polygon is balanced if and only if its sides can be divided into segments that are paired into
opposite vectors. It is balanced if its sides can be paired into opposite vectors, for example if it
is centrally symmetric, and if all sides are parallel to one of two directions.

## Main results

* `TopComb.Planar.IsBalanced`: balanced polygons.
* `TopComb.Planar.isBalanced_add_iff`, `TopComb.Planar.isBalanced_neg_iff`,
  `TopComb.Planar.isBalanced_snoc_iff`: the choice of the first vertex, of the orientation, and of
  the vertices in the interior of a side.
* `TopComb.Planar.isBalanced_iff_exists_pairing`: pairs of opposite segments.
* `TopComb.Planar.IsBalanced.of_perm`, `TopComb.Planar.IsBalanced.of_reflection`,
  `TopComb.Planar.IsBalanced.of_two_directions`: examples.

## References

* S. Stein, *A generalized conjecture about cutting a polygon into triangles of equal areas*,
  Discrete Comput. Geom. 24 (2000), 141–145.
-/

@[expose] public section

open Set

namespace TopComb.Planar

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open scoped Classical in
/-- A closed polygon is **balanced** if for every direction the sum of the sides that are parallel
to this direction is zero. Here the sides are the vectors `p (i + 1) - p i`, with indices modulo
`n`, so that all sides have the orientation given by the order of the vertices. -/
def IsBalanced {n : ℕ} [NeZero n] (p : Fin n → E) : Prop :=
  ∀ u : E, u ≠ 0 → ∑ i with p (i + 1) - p i ∈ Submodule.span ℝ {u}, (p (i + 1) - p i) = 0

section Cyclic

variable {n : ℕ} [NeZero n] {p : Fin n → E}

open scoped Classical in
theorem isBalanced_iff : IsBalanced p ↔ ∀ u : E, u ≠ 0 →
    ∑ i, (if p (i + 1) - p i ∈ Submodule.span ℝ {u} then p (i + 1) - p i else 0) = 0 := by
  simp only [IsBalanced, Finset.sum_filter]

/-- The condition does not depend on the first vertex. -/
theorem isBalanced_add_iff (k : Fin n) : IsBalanced (fun i => p (i + k)) ↔ IsBalanced p := by
  classical
  simp only [isBalanced_iff]
  refine forall₂_congr fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight k) fun i =>
    if p (i + 1) - p i ∈ Submodule.span ℝ {u} then p (i + 1) - p i else 0]
  simp only [Equiv.coe_addRight, add_right_comm _ k 1]

/-- The condition does not depend on the orientation. -/
theorem isBalanced_neg_iff : IsBalanced (fun i => p (-i)) ↔ IsBalanced p := by
  classical
  simp only [isBalanced_iff]
  refine forall₂_congr fun u _ => ?_
  rw [← Equiv.sum_comp ((Equiv.addRight 1).trans (Equiv.neg _)) fun i =>
    if p (i + 1) - p i ∈ Submodule.span ℝ {u} then p (i + 1) - p i else 0, ← neg_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply, neg_add, neg_add_cancel_right]
  rw [← neg_sub (p (-i)), Submodule.neg_mem_iff]
  split_ifs <;> simp

/-- A polygon is balanced if its sides can be paired into opposite vectors. -/
theorem IsBalanced.of_perm (σ : Equiv.Perm (Fin n))
    (h : ∀ i, p (σ i + 1) - p (σ i) = -(p (i + 1) - p i)) : IsBalanced p := by
  classical
  refine isBalanced_iff.2 fun u _ => ?_
  have h1 : ∑ i, (if p (i + 1) - p i ∈ Submodule.span ℝ {u} then p (i + 1) - p i else 0) =
      -∑ i, if p (i + 1) - p i ∈ Submodule.span ℝ {u} then p (i + 1) - p i else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [h, Submodule.neg_mem_iff]
    split_ifs <;> simp
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h1
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **Balanced polygons and opposite pairs of segments**: a polygon is balanced if and only if its
sides can be divided into segments that are paired into opposite vectors. Here the side `i` is
divided into `n` consecutive segments with the vectors `t i j • (p (i + 1) - p i)`, where the
numbers `t i j ≥ 0` have the sum `1` and may be zero, and the segment `j` of the side `i` is paired
with the segment `i` of the side `j`. -/
theorem isBalanced_iff_exists_pairing : IsBalanced p ↔ ∃ t : Fin n → Fin n → ℝ,
    (∀ i j, 0 ≤ t i j) ∧ (∀ i, ∑ j, t i j = 1) ∧
      ∀ i j, t i j • (p (i + 1) - p i) = -(t j i • (p (j + 1) - p j)) := by
  classical
  let s (i : Fin n) : E := p (i + 1) - p i
  constructor
  · intro h
    -- the coefficients `s j = r i j • s i`
    have hr (i j) : ∃ r : ℝ, if s i ≠ 0 ∧ s j ∈ Submodule.span ℝ {s i} then s j = r • s i
        else r = 0 := by
      by_cases hij : s i ≠ 0 ∧ s j ∈ Submodule.span ℝ {s i}
      · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hij.2
        exact ⟨r, by rw [ite_eq_left hij, hr]⟩
      · exact ⟨0, by rw [ite_eq_right hij]⟩
    choose r hr using hr
    have hrs {i j} (hij : r i j ≠ 0) : s i ≠ 0 ∧ s j = r i j • s i := by
      have h1 := hr i j
      split_ifs at h1 with h2
      · exact ⟨h2.1, h1⟩
      · exact absurd h1 hij
    have huniq {i j} {c : ℝ} (hi : s i ≠ 0) (hc : s j = c • s i) : r i j = c := by
      have h1 := hr i j
      rw [ite_eq_left ⟨hi, hc ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩,
        hc] at h1
      exact (smul_left_injective ℝ hi h1).symm
    have hmul {i j} (hij : r i j ≠ 0) (k) : r j k * r i j = r i k := by
      obtain ⟨hi, hj⟩ := hrs hij
      have hj0 : s j ≠ 0 := hj ▸ smul_ne_zero hij hi
      by_cases hk : r j k = 0
      · by_contra hne
        rw [hk, zero_mul] at hne
        have h1 : s k = (r i k * (r i j)⁻¹) • s j := by
          rw [hj, smul_smul, inv_mul_cancel_right₀ hij]
          exact (hrs (Ne.symm hne)).2
        exact mul_ne_zero (Ne.symm hne) (inv_ne_zero hij) ((huniq hj0 h1).symm.trans hk)
      · exact (huniq hi (by rw [mul_smul, ← hj]; exact (hrs hk).2)).symm
    have hsum {i} (hi : s i ≠ 0) : ∑ k, r i k = 0 := by
      have h1 := isBalanced_iff.1 h (s i) hi
      have h2 : ∑ k, r i k • s i = 0 := by
        refine (Finset.sum_congr rfl fun k _ => ?_).trans h1
        have h3 := hr i k
        change _ = if s k ∈ _ then s k else 0
        by_cases hk : s k ∈ Submodule.span ℝ {s i}
        · rw [ite_eq_left ⟨hi, hk⟩] at h3
          rw [ite_eq_left hk, ← h3]
        · rw [ite_eq_right fun h => hk h.2] at h3
          rw [ite_eq_right hk, h3, zero_smul]
      rw [← Finset.sum_smul] at h2
      exact (smul_eq_zero.1 h2).resolve_right hi
    let N (i : Fin n) : ℝ := ∑ k, max (-r i k) 0
    have hN {i} (hi : s i ≠ 0) : ∑ k, max (r i k) 0 = N i := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Eq.trans ?_ (hsum hi)
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases le_total (r i k) 0 with h1 | h1
      · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    have hNpos {i} (hi : s i ≠ 0) : 0 < N i := by
      rw [← hN hi]
      refine Finset.sum_pos' (fun k _ => le_max_right _ _) ⟨i, Finset.mem_univ i, ?_⟩
      rw [huniq hi (one_smul ℝ (s i)).symm]
      exact lt_max_of_lt_left one_pos
    let t (i j : Fin n) : ℝ := if s i = 0 then if j = i then 1 else 0 else max (-r i j) 0 / N i
    have ht {i} (hi : s i ≠ 0) (j) : t i j = max (-r i j) 0 / N i := ite_eq_right hi
    -- a pair of opposite sides
    have key {i j} (hij : r i j < 0) : t i j • s i = -(t j i • s j) := by
      obtain ⟨hi, hj⟩ := hrs hij.ne
      have hj0 : s j ≠ 0 := hj ▸ smul_ne_zero hij.ne hi
      have hji : r j i * r i j = 1 := (hmul hij.ne i).trans (huniq hi (one_smul ℝ (s i)).symm)
      have hNj : N j * -r i j = N i := by
        rw [← hN hi, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [max_mul_of_nonneg _ _ (neg_pos.2 hij).le, zero_mul, neg_mul_neg, hmul hij.ne]
      have hji0 : r j i < 0 := by
        by_contra hcon
        nlinarith
      rw [ht hi, ht hj0, max_eq_left (neg_pos.2 hij).le, max_eq_left (neg_pos.2 hji0).le, hj,
        smul_smul, ← neg_smul, ← hNj]
      congr 1
      have := (hNpos hj0).ne'
      have := hij.ne
      field_simp
      linear_combination -hji
    have hzero {i j} (hi : s i ≠ 0) (hij : 0 ≤ r i j) : t i j • s i = 0 := by
      rw [ht hi, max_eq_right (neg_nonpos.2 hij), zero_div, zero_smul]
    have hzero' {i j} (hij : 0 ≤ r i j) : t i j • s i = 0 := by
      by_cases hi : s i = 0
      · rw [hi, smul_zero]
      · exact hzero hi hij
    refine ⟨t, fun i j => ?_, fun i => ?_, fun i j => ?_⟩
    · simp only [t]
      split_ifs with hi
      · exact zero_le_one
      · exact le_rfl
      · exact div_nonneg (le_max_right _ _) (hNpos hi).le
    · by_cases hi : s i = 0
      · simp [t, hi]
      · simp only [ht hi, ← Finset.sum_div]
        exact div_self (hNpos hi).ne'
    · rcases lt_or_ge (r i j) 0 with h1 | h1
      · exact key h1
      · rcases lt_or_ge (r j i) 0 with h2 | h2
        · rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
          exact key h2
        · exact (hzero' h1).trans (by rw [show t j i • (p (j + 1) - p j) = 0 from hzero' h2,
            neg_zero])
  · rintro ⟨t, -, ht1, ht⟩
    refine isBalanced_iff.2 fun u _ => ?_
    let g (x : E) : E := if x ∈ Submodule.span ℝ {u} then x else 0
    have hg (x : E) : g (-x) = -g x := by
      simp only [g, Submodule.neg_mem_iff]
      split_ifs <;> simp
    have hside (i) : g (s i) = ∑ j, g (t i j • s i) := by
      have h1 (j) : g (t i j • s i) = t i j • g (s i) := by
        rcases eq_or_ne (t i j) 0 with h0 | h0
        · simp [g, h0]
        · simp only [g, Submodule.smul_mem_iff _ h0, smul_ite, smul_zero]
      simp only [h1, ← Finset.sum_smul, ht1, one_smul]
    have h1 : ∑ i, g (s i) = -∑ i, g (s i) := by
      simp only [hside]
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← hg]
      exact congrArg g (ht j i)
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **Centrally symmetric polygons are balanced**: here the vertex `p (i + k)` is the reflection of
the vertex `p i` in the point `c`. -/
theorem IsBalanced.of_reflection (k : Fin n) (c : E)
    (h : ∀ i, p (i + k) = (2 : ℝ) • c - p i) : IsBalanced p :=
  .of_perm (Equiv.addRight k) fun i => by
    rw [Equiv.coe_addRight, add_right_comm, h, h]
    abel

/-- **Polygons with two directions of sides are balanced**, for example polygons whose sides are
parallel to the axes. -/
theorem IsBalanced.of_two_directions {a b : E}
    (hab : Disjoint (Submodule.span ℝ {a}) (Submodule.span ℝ {b}))
    (h : ∀ i, p (i + 1) - p i ∈ Submodule.span ℝ {a} ∨ p (i + 1) - p i ∈ Submodule.span ℝ {b}) :
    IsBalanced p := by
  classical
  -- the sum of the sides that are parallel to one of the directions
  have key {a b : E} (hab : Disjoint (Submodule.span ℝ {a}) (Submodule.span ℝ {b}))
      (h : ∀ i, p (i + 1) - p i ∈ Submodule.span ℝ {a} ∨ p (i + 1) - p i ∈ Submodule.span ℝ {b})
      {u : E} (hu : u ≠ 0) (hua : u ∈ Submodule.span ℝ {a}) :
      ∑ i with p (i + 1) - p i ∈ Submodule.span ℝ {u}, (p (i + 1) - p i) = 0 := by
    have hspan : Submodule.span ℝ {u} = Submodule.span ℝ {a} := by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hua
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 r fun h => hu (by rw [h, zero_smul])) a
    rw [hspan]
    have h1 : ∑ i, (p (i + 1) - p i) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight 1) p
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i =>
      p (i + 1) - p i ∈ Submodule.span ℝ {a}] at h1
    refine Submodule.disjoint_def.1 hab _ (Submodule.sum_mem _ fun i hi =>
      (Finset.mem_filter.1 hi).2) ?_
    rw [eq_neg_of_add_eq_zero_left h1]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
      (h i).resolve_left (Finset.mem_filter.1 hi).2)
  intro u hu
  by_cases hua : u ∈ Submodule.span ℝ {a}
  · convert key hab h hu hua
  by_cases hub : u ∈ Submodule.span ℝ {b}
  · convert key hab.symm (fun i => (h i).symm) hu hub
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (Finset.mem_filter.1 hi).2
  have h2 {a : E} (hua : u ∉ Submodule.span ℝ {a}) (h3 : p (i + 1) - p i ∈ Submodule.span ℝ {a}) :
      p (i + 1) - p i = 0 := by
    rw [← hr] at h3 ⊢
    rcases eq_or_ne r 0 with rfl | h0
    · exact zero_smul _ _
    · exact absurd ((Submodule.smul_mem_iff _ h0).1 h3) hua
  exact (h i).elim (h2 hua) (h2 hub)

end Cyclic

/-- **The condition does not change if a side is divided**: a point `x` of the side from the last
vertex to the first vertex is added as a vertex. By `isBalanced_add_iff` the same holds for every
side. -/
theorem isBalanced_snoc_iff {n : ℕ} {p : Fin (n + 1) → E} {x : E}
    (hx : x ∈ segment ℝ (p (Fin.last n)) (p 0)) :
    IsBalanced (Fin.snoc p x : Fin (n + 2) → E) ↔ IsBalanced p := by
  classical
  simp only [isBalanced_iff]
  refine forall₂_congr fun u _ => ?_
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, -, rfl⟩ := hx
  set x := AffineMap.lineMap (p (Fin.last n)) (p 0) t
  have h1 : x - p (Fin.last n) = t • (p 0 - p (Fin.last n)) := by
    simp [x, AffineMap.lineMap_apply]
  have h2 : p 0 - x = (1 - t) • (p 0 - p (Fin.last n)) := by
    rw [sub_smul, one_smul, ← h1]
    abel
  have hlast : (Fin.snoc p x : Fin (n + 2) → E) (Fin.last (n + 1)) = x := Fin.snoc_last ..
  have hcast (i : Fin (n + 1)) : (Fin.snoc p x : Fin (n + 2) → E) i.castSucc = p i :=
    Fin.snoc_castSucc ..
  have hzero : (Fin.snoc p x : Fin (n + 2) → E) 0 = p 0 := hcast 0
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
  refine Eq.congr_left (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_)
  · rw [Fin.coeSucc_eq_succ, ← Fin.castSucc_succ, hcast, hcast, Fin.coeSucc_eq_succ]
  · rw [Fin.coeSucc_eq_succ, Fin.succ_last, hlast, hcast, Fin.last_add_one, Fin.last_add_one, hzero,
      h1, h2]
    by_cases h : p 0 - p (Fin.last n) ∈ Submodule.span ℝ {u}
    · rw [ite_eq_left (Submodule.smul_mem _ _ h), ite_eq_left (Submodule.smul_mem _ _ h),
        ite_eq_left h, ← add_smul, add_sub_cancel, one_smul]
    · have h3 (r : ℝ) : (if r • (p 0 - p (Fin.last n)) ∈ Submodule.span ℝ {u} then
          r • (p 0 - p (Fin.last n)) else 0) = 0 := by
        split_ifs with h4
        · rcases eq_or_ne r 0 with rfl | h0
          · exact zero_smul _ _
          · exact absurd ((Submodule.smul_mem_iff _ h0).1 h4) h
        · rfl
      rw [h3, h3, ite_eq_right h, add_zero]

end TopComb.Planar
