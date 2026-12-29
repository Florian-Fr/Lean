module

public import TopComb.ConvexPosition.PerturbedLattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TopComb.ConvexPosition.DenseSets

/-!
# The sides of convex lattice polygons

Consider the sides of a convex polygon whose vertices are lattice points in an `m × m` square, and
write every side as `L v` times a vector `v` with coprime coordinates. The sides on which a
coordinate increases have disjoint projections to the axis of this coordinate. Therefore
`∑ L v (|v₁| + |v₂|) ≤ 4 m`, where the sum is over all sides. As there are only `O(P²)` vectors `v`
with `|v₁| + |v₂| ≤ P`, the sum of the numbers `√(L v)` is `O(m / P + P²)` for every `P`, and hence
`O(m^(2/3))`.

## Main results

* `TopComb.ConvexPosition.LatticeSides`: the sides of a convex polygon in an `m × m` square.
* `TopComb.ConvexPosition.LatticeSides.sum_le`: the length of the boundary.
* `TopComb.ConvexPosition.LatticeSides.sum_sqrt_le`: the sum of the square roots of the lengths.

## References

* P. Valtr, *Convex independent sets and 7-holes in restricted planar point sets*, Discrete Comput.
  Geom. 7 (1992), 135–152.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.ConvexPosition

/-- Two sides of a convex polygon with different directions, both with positive values of a linear
functional, have disjoint projections. -/
private theorem side_disjoint {v v' A C : ℤ × ℤ} {L L' a b s : ℤ} (hv : IsCoprime v.1 v.2)
    (hv' : IsCoprime v'.1 v'.2) (hvv : v ≠ v')
    (h1 : 0 ≤ latticeDet v (C - A)) (h2 : 0 ≤ latticeDet v (C + (L' * v'.1, L' * v'.2) - A))
    (h3 : 0 ≤ latticeDet v' (A - C)) (h4 : 0 ≤ latticeDet v' (A + (L * v.1, L * v.2) - C))
    (hp : 0 < a * v.1 + b * v.2) (hp' : 0 < a * v'.1 + b * v'.2)
    (hs1 : a * A.1 + b * A.2 ≤ s) (hs2 : s < a * A.1 + b * A.2 + L * (a * v.1 + b * v.2))
    (hs3 : a * C.1 + b * C.2 ≤ s) (hs4 : s < a * C.1 + b * C.2 + L' * (a * v'.1 + b * v'.2)) :
    False := by
  simp only [latticeDet, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h1 h2 h3 h4
  have h5 : (v.1 * v'.2 - v.2 * v'.1) * ((a * C.1 + b * C.2) - (a * A.1 + b * A.2)) =
      (v'.1 * (A.2 - C.2) - v'.2 * (A.1 - C.1)) * (a * v.1 + b * v.2) +
        (v.1 * (C.2 - A.2) - v.2 * (C.1 - A.1)) * (a * v'.1 + b * v'.2) := by ring
  rcases lt_trichotomy (v.1 * v'.2 - v.2 * v'.1) 0 with h6 | h6 | h6
  · have h7 : L' * -(v.1 * v'.2 - v.2 * v'.1) ≤ v.1 * (C.2 - A.2) - v.2 * (C.1 - A.1) := by
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hp'.le
    have h9 := mul_nonneg h3 hp.le
    have h10 : 0 < -(v.1 * v'.2 - v.2 * v'.1) := by linarith
    have h11 : -(v.1 * v'.2 - v.2 * v'.1) * (L' * (a * v'.1 + b * v'.2)) ≤
        -(v.1 * v'.2 - v.2 * v'.1) * ((a * A.1 + b * A.2) - (a * C.1 + b * C.2)) := by
      linarith
    have h12 := le_of_mul_le_mul_left h11 h10
    linarith
  · -- equal directions
    obtain ⟨t, ht1, ht2⟩ := exists_eq_mul_of_latticeDet_eq_zero hv (u := v') h6
    obtain ⟨x, y, hxy⟩ := hv'
    have ht : 0 < t := by
      rw [ht1, ht2] at hp'
      have h7 : 0 < t * (a * v.1 + b * v.2) := by linarith
      exact pos_of_mul_pos_left h7 hp.le
    have h7 : t * (x * v.1 + y * v.2) = 1 := by
      rw [← hxy, ht1, ht2]
      ring
    have h8 : t = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one h7 with h8 | h8 <;> omega
    exact hvv (Prod.ext (by rw [ht1, h8, one_mul]) (by rw [ht2, h8, one_mul]))
  · have h7 : L * (v.1 * v'.2 - v.2 * v'.1) ≤ v'.1 * (A.2 - C.2) - v'.2 * (A.1 - C.1) := by
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hp.le
    have h9 := mul_nonneg h1 hp'.le
    have h11 : (v.1 * v'.2 - v.2 * v'.1) * (L * (a * v.1 + b * v.2)) ≤
        (v.1 * v'.2 - v.2 * v'.1) * ((a * C.1 + b * C.2) - (a * A.1 + b * A.2)) := by
      linarith
    have h12 := le_of_mul_le_mul_left h11 h6
    linarith

/-- The sides of a convex polygon in an `m × m` square: for every direction `v ∈ V` the side starts
at `A v` and has the length `L v` in terms of `v`. -/
structure LatticeSides (m : ℕ) (V : Finset (ℤ × ℤ)) (A : ℤ × ℤ → ℤ × ℤ) (L : ℤ × ℤ → ℕ) :
    Prop where
  /-- The coordinates of the directions are coprime. -/
  coprime : ∀ v ∈ V, IsCoprime v.1 v.2
  /-- The lengths are positive. -/
  one_le : ∀ v ∈ V, 1 ≤ L v
  /-- The sides start in the square. -/
  mem : ∀ v ∈ V, A v ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m
  /-- The sides end in the square. -/
  mem' : ∀ v ∈ V, A v + (L v * v.1, L v * v.2) ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m
  /-- All starting points lie to the left of every side or on it. -/
  det : ∀ v ∈ V, ∀ v' ∈ V, 0 ≤ latticeDet v (A v' - A v)
  /-- All end points lie to the left of every side or on it. -/
  det' : ∀ v ∈ V, ∀ v' ∈ V, 0 ≤ latticeDet v (A v' + (L v' * v'.1, L v' * v'.2) - A v)

/-- The length of the sides on which a coordinate increases. -/
theorem LatticeSides.sum_max_le {m : ℕ} {V : Finset (ℤ × ℤ)} {A : ℤ × ℤ → ℤ × ℤ}
    {L : ℤ × ℤ → ℕ} (h : LatticeSides m V A L) (a b c : ℤ)
    (hc : ∀ z ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m, c ≤ a * z.1 + b * z.2 ∧
      a * z.1 + b * z.2 ≤ c + m) :
    ∑ v ∈ V, (L v : ℤ) * max (a * v.1 + b * v.2) 0 ≤ m := by
  classical
  let W := {v ∈ V | 0 < a * v.1 + b * v.2}
  let I : ℤ × ℤ → Finset ℤ := fun v => Ico (a * (A v).1 + b * (A v).2)
    (a * (A v).1 + b * (A v).2 + L v * (a * v.1 + b * v.2))
  have h1 : ∑ v ∈ V, (L v : ℤ) * max (a * v.1 + b * v.2) 0 = ∑ v ∈ W, (#(I v) : ℤ) := by
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h2
    · rw [max_eq_left h2.le, Int.card_Ico_of_le _ _ (by
        have := mul_nonneg (Int.natCast_nonneg (L v)) h2.le
        linarith)]
      ring
    · rw [max_eq_right (not_lt.1 h2), mul_zero]
  have hdisj : (W : Set (ℤ × ℤ)).PairwiseDisjoint I := by
    intro v hv v' hv' hvv
    obtain ⟨hv, hp⟩ := mem_filter.1 (mem_coe.1 hv)
    obtain ⟨hv', hp'⟩ := mem_filter.1 (mem_coe.1 hv')
    refine disjoint_left.2 fun s hs hs' => ?_
    obtain ⟨s1, s2⟩ := mem_Ico.1 hs
    obtain ⟨s3, s4⟩ := mem_Ico.1 hs'
    exact side_disjoint (h.coprime v hv) (h.coprime v' hv') hvv (h.det v hv v' hv')
      (h.det' v hv v' hv') (h.det v' hv' v hv) (h.det' v' hv' v hv) hp hp' s1 s2 s3 s4
  have hsub : W.biUnion I ⊆ Ico c (c + m) := by
    intro s hs
    obtain ⟨v, hv, hs⟩ := mem_biUnion.1 hs
    obtain ⟨hv, -⟩ := mem_filter.1 hv
    obtain ⟨s1, s2⟩ := mem_Ico.1 hs
    have h2 := (hc _ (h.mem v hv)).1
    have h3 := (hc _ (h.mem' v hv)).2
    simp only [Prod.fst_add, Prod.snd_add] at h3
    refine mem_Ico.2 ⟨by linarith, by linarith⟩
  have h2 := card_le_card hsub
  rw [card_biUnion hdisj, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] at h2
  rw [h1]
  exact_mod_cast h2

/-- **The length of the boundary** of a convex polygon in an `m × m` square. -/
theorem LatticeSides.sum_le {m : ℕ} {V : Finset (ℤ × ℤ)} {A : ℤ × ℤ → ℤ × ℤ}
    {L : ℤ × ℤ → ℕ} (h : LatticeSides m V A L) :
    ∑ v ∈ V, (L v : ℝ) * (|(v.1 : ℝ)| + |(v.2 : ℝ)|) ≤ 4 * m := by
  have h1 := h.sum_max_le 1 0 0 fun z hz => by
    rw [mem_product, mem_Ico, mem_Ico] at hz
    omega
  have h2 := h.sum_max_le (-1) 0 (-m) fun z hz => by
    rw [mem_product, mem_Ico, mem_Ico] at hz
    omega
  have h3 := h.sum_max_le 0 1 0 fun z hz => by
    rw [mem_product, mem_Ico, mem_Ico] at hz
    omega
  have h4 := h.sum_max_le 0 (-1) (-m) fun z hz => by
    rw [mem_product, mem_Ico, mem_Ico] at hz
    omega
  have h5 : ∑ v ∈ V, (L v : ℤ) * (|v.1| + |v.2|) ≤ 4 * m := by
    calc _ = ∑ v ∈ V, ((L v : ℤ) * max (1 * v.1 + 0 * v.2) 0 +
          (L v : ℤ) * max (-1 * v.1 + 0 * v.2) 0 + (L v : ℤ) * max (0 * v.1 + 1 * v.2) 0 +
          (L v : ℤ) * max (0 * v.1 + -1 * v.2) 0) := by
          refine sum_congr rfl fun v _ => ?_
          rw [← mul_add, ← mul_add, ← mul_add]
          congr 1
          rcases abs_cases v.1 with h6 | h6 <;> rcases abs_cases v.2 with h7 | h7 <;> omega
      _ ≤ 4 * m := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
          linarith
  exact_mod_cast h5

/-- The number of the vectors with small coordinates. -/
private theorem card_norm_le (V : Finset (ℤ × ℤ)) (hV : ∀ v ∈ V, IsCoprime v.1 v.2) (ρ : ℝ) :
    (#{v ∈ V | |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ ρ} : ℝ) ≤ (3 * ρ) ^ 2 := by
  obtain h0 | ⟨v, hv⟩ := ({v ∈ V | |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ ρ} : Finset _).eq_empty_or_nonempty
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  have hρ : 1 ≤ ρ := by
    obtain ⟨hv, h1⟩ := mem_filter.1 hv
    refine le_trans ?_ h1
    have h2 : 1 ≤ |v.1| + |v.2| := by
      by_contra! h2
      have h3 : v.1 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg v.1, abs_nonneg v.2])
      have h4 : v.2 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg v.1, abs_nonneg v.2])
      have h5 := hV v hv
      rw [h3, h4] at h5
      exact not_isCoprime_zero_zero h5
    exact_mod_cast h2
  have h1 : ({v ∈ V | |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ ρ} : Finset (ℤ × ℤ)) ⊆
      Icc (-⌊ρ⌋) ⌊ρ⌋ ×ˢ Icc (-⌊ρ⌋) ⌊ρ⌋ := by
    intro v hv
    have h2 := (mem_filter.1 hv).2
    have h3 : |v.1| ≤ ⌊ρ⌋ := Int.le_floor.2 (by
      push_cast
      linarith [abs_nonneg (v.2 : ℝ)])
    have h4 : |v.2| ≤ ⌊ρ⌋ := Int.le_floor.2 (by
      push_cast
      linarith [abs_nonneg (v.1 : ℝ)])
    exact mem_product.2 ⟨mem_Icc.2 (abs_le.1 h3), mem_Icc.2 (abs_le.1 h4)⟩
  have h2 : 1 ≤ ⌊ρ⌋ := Int.le_floor.2 (by simpa using hρ)
  have h3 : ((#(Icc (-⌊ρ⌋) ⌊ρ⌋) : ℤ) : ℝ) = 2 * ⌊ρ⌋ + 1 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    push_cast
    ring
  rw [Int.cast_natCast] at h3
  calc _ ≤ ((#(Icc (-⌊ρ⌋) ⌊ρ⌋ ×ˢ Icc (-⌊ρ⌋) ⌊ρ⌋) : ℕ) : ℝ) := Nat.cast_le.2 (card_le_card h1)
    _ = (2 * ⌊ρ⌋ + 1) ^ 2 := by
        rw [card_product, Nat.cast_mul, h3, sq]
    _ ≤ (3 * ρ) ^ 2 := by
        have h4 : (1 : ℝ) ≤ ⌊ρ⌋ := by exact_mod_cast h2
        have h5 := Int.floor_le ρ
        gcongr
        linarith

/-- The sum of the square roots of the lengths of the sides. -/
theorem LatticeSides.sum_sqrt_le {m P : ℕ} {V : Finset (ℤ × ℤ)} {A : ℤ × ℤ → ℤ × ℤ}
    {L : ℤ × ℤ → ℕ} (h : LatticeSides m V A L) (hP : 1 ≤ P) (hPm : m ≤ 8 * P ^ 3) :
    ∑ v ∈ V, √(L v) ≤ 41 * P ^ 2 := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  let w : ℤ × ℤ → ℝ := fun v => |(v.1 : ℝ)| + |(v.2 : ℝ)|
  have hw : ∀ v ∈ V, 0 < w v := by
    intro v hv
    by_contra! h1
    have h2 := card_norm_le V h.coprime 0
    rw [mul_zero, zero_pow two_ne_zero] at h2
    have h3 : (0 : ℝ) < #{v ∈ V | |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ 0} :=
      Nat.cast_pos.2 (card_pos.2 ⟨v, mem_filter.2 ⟨hv, h1⟩⟩)
    linarith
  set U := {v ∈ V | w v ≤ P} with hU
  have hUV {v} (hv : v ∈ U) : v ∈ V := (mem_filter.1 hv).1
  -- the short vectors
  have h1 : ∑ v ∈ U, (w v)⁻¹ ≤ 18 * P := by
    have h2 := sum_inv_le_of_card_le_sq U w 3 (by norm_num) (fun v hv => hw v (hUV hv)) fun ρ =>
      card_norm_le U (fun v hv => h.coprime v (hUV hv)) ρ
    have h3 : √(#U) ≤ 3 * P :=
      Real.sqrt_le_iff.2 ⟨by positivity, card_norm_le V h.coprime P⟩
    linarith
  have h2 : ∀ v ∈ V, √(L v) ≤ L v * w v / P + if w v ≤ P then P / 2 * (w v)⁻¹ else 0 := by
    intro v hv
    have hwv := hw v hv
    have h3 : (1 : ℝ) ≤ L v := by exact_mod_cast h.one_le v hv
    have h4 : √(L v) ^ 2 = L v := Real.sq_sqrt (by linarith)
    have h5 : 1 ≤ √(L v) := Real.one_le_sqrt.2 h3
    split_ifs with h6
    · have h7 : √(L v) ≤ (L v * w v / P + P * (w v)⁻¹) / 2 := by
        have h8 : (L v * w v / P + P * (w v)⁻¹) / 2 - √(L v) =
            (√(L v) * w v - P) ^ 2 / (2 * P * w v) := by
          rw [sub_sq, mul_pow, h4]
          field_simp
          ring
        have h9 : 0 ≤ (√(L v) * w v - P) ^ 2 / (2 * P * w v) := by positivity
        linarith
      have h8 : 0 ≤ L v * w v / P := by positivity
      linarith
    · rw [add_zero, le_div_iff₀ hP0]
      have h7 := (not_le.1 h6).le
      have h8 : √(L v) ≤ L v := by nlinarith
      exact mul_le_mul h8 h7 hP0.le (by linarith)
  calc ∑ v ∈ V, √(L v)
      ≤ ∑ v ∈ V, (L v * w v / P + if w v ≤ P then P / 2 * (w v)⁻¹ else 0) := sum_le_sum h2
    _ = (∑ v ∈ V, L v * w v) / P + P / 2 * ∑ v ∈ U, (w v)⁻¹ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_div, mul_sum]
    _ ≤ 4 * m / P + P / 2 * (18 * P) := by
        gcongr
        exact h.sum_le
    _ ≤ 32 * P ^ 2 + 9 * P ^ 2 := by
        have h3 : (m : ℝ) ≤ 8 * P ^ 3 := by exact_mod_cast hPm
        refine add_le_add ?_ (by linarith)
        rw [div_le_iff₀ hP0]
        linarith
    _ = 41 * P ^ 2 := by ring

end TopComb.ConvexPosition
