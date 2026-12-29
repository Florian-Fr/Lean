module

public import TopComb.Discrepancy.HalfSpaceGrid
public import TopComb.TolerantTverberg.Sharp.Defs

/-!
# The lower bound for `N_top(r, d, t)`

For all `r ≥ 2` and `d ≥ 1` there is `c > 0` with `r t + c t^(1/2 - 1/(2d)) ≤ N_top(r, d, t)`
for all `t ≥ 1` (`TopComb.TolerantTverberg.exists_mul_add_rpow_le_topNumber`). This is the lower
bound in Theorem 1.3. It holds already for affine maps (`exists_linear_forall_not_isTolerant`).

The vertices are placed at distinct points of a grid `{0, …, M - 1}^d` with `M` of order
`t^(1/d)`. For a partition with tolerance `t` take two parts. By the discrepancy bound on the grid
(`TopComb.Discrepancy.exists_halfSpace_sum_sq_le`) some half-space `H` has `δ` more vertices of one
of these parts than of the other, where `δ` is of order `t^(1/2 - 1/(2d))`. Deleting the vertices of
the first part outside of `H` and those of the second part in `H` separates the two images, so the
first part has more than `t + δ` vertices (`IsTolerant.add_card_halfSpace_lt`). Every other part has
more than `t` vertices.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Theorem 1.3 and Section 1. For affine maps with `d ≥ 2` the bound and these
examples are due to A. Lopez and P. Soberón, *Discrepancy theory, Tverberg's theorem, and
regression depth*, arXiv:2609.24775. They find the half-space by a theorem of B. Chazelle,
J. Matoušek and M. Sharir; here it comes from the Fourier argument on the grid.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {V : Type*} [Fintype V] {r d t : ℕ}

/-- **Separation by a half-space.** Let the vertices be placed at points `p v`, and let `c` be a
partition with tolerance `t` for the affine map given by `p`. For parts `i`, `j` and a half-space
`H`, the part `i` has more than `t` vertices, plus those of part `i` in `H`, minus those of part `j`
in `H`. -/
theorem IsTolerant.add_card_halfSpace_lt {p : V → Fin d → ℝ} {c : V → Fin r}
    (h : IsTolerant (fun x : V → ℝ => ∑ v, x v • p v) c t) (i j : Fin r)
    (a : Fin d → ℝ) (s : ℝ) :
    t + #{v | c v = i ∧ s ≤ ∑ k, a k * p v k} <
      #{v | c v = i} + #{v | c v = j ∧ s ≤ ∑ k, a k * p v k} := by
  classical
  let l : V → ℝ := fun v => ∑ k, a k * p v k
  have hl : ∀ x : V → ℝ, ∑ k, a k * (∑ v, x v • p v) k = ∑ v, x v * l v := by
    intro x
    simp only [l, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun k _ => by ring
  have hcard : #{v | c v = i ∧ s ≤ l v} + #{v | c v = i ∧ ¬ s ≤ l v} = #{v | c v = i} := by
    simpa only [filter_filter] using
      card_filter_add_card_filter_not (s := univ.filter fun v => c v = i) fun v => s ≤ l v
  by_contra hcon
  obtain ⟨y, hy⟩ := h
    (univ.filter (fun v => c v = i ∧ ¬ s ≤ l v) ∪ univ.filter fun v => c v = j ∧ s ≤ l v)
    ((card_union_le _ _).trans (by simp only [l] at hcard ⊢; omega))
  rw [Set.mem_iInter] at hy
  obtain ⟨x, hx, hxy⟩ := hy i
  obtain ⟨z, hz, hzy⟩ := hy j
  have h1 : s ≤ ∑ k, a k * y k := by
    rw [← hxy, hl]
    calc s = ∑ v, x v * s := by rw [← sum_mul, hx.1.2, one_mul]
      _ ≤ _ := sum_le_sum fun v _ => by
        by_cases hv : c v = i ∧ s ≤ l v
        · exact mul_le_mul_of_nonneg_left hv.2 (hx.1.1 v)
        · rw [hx.2 v (by simp only [mem_union, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
                         tauto)]
          simp
  have h2 : ∑ k, a k * y k < s := by
    rw [← hzy, hl]
    have h3 : ∀ v, z v * l v ≤ z v * s ∧ (0 < z v → z v * l v < z v * s) := by
      intro v
      by_cases hv : c v = j ∧ ¬ s ≤ l v
      · exact ⟨mul_le_mul_of_nonneg_left (not_le.1 hv.2).le (hz.1.1 v),
          fun h0 => mul_lt_mul_of_pos_left (not_le.1 hv.2) h0⟩
      · rw [hz.2 v (by simp only [mem_union, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
                       tauto)]
        simp
    obtain ⟨v, -, hv⟩ : ∃ v ∈ univ, 0 < z v :=
      exists_lt_of_sum_lt (by rw [hz.1.2]; simp)
    calc _ < ∑ v, z v * s := sum_lt_sum (fun v _ => (h3 v).1) ⟨v, mem_univ v, (h3 v).2 hv⟩
      _ = s := by rw [← sum_mul, hz.1.2, one_mul]
  exact absurd h1 (not_le.2 h2)

/-- If the vertices are placed at distinct points of the grid `{0, …, M - 1}^d` and the affine map
has a partition with tolerance `t`, then the number of vertices exceeds `r t` by an amount whose
square is at least of order `t / M`. -/
theorem exists_mul_le_sq_of_isTolerant_grid (hr : 2 ≤ r) (hd : 1 ≤ d) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {V : Type*} [Fintype V] {M t : ℕ} (e : V ↪ (Fin d → Fin M)) (c : V → Fin r), 1 ≤ M →
      IsTolerant (fun x : V → ℝ => ∑ v, x v • fun k => ((e v k : ℕ) : ℝ)) c t →
      c₀ * t ≤ M * ((Fintype.card V : ℝ) - r * t) ^ 2 := by
  classical
  obtain ⟨c₀, hc₀, H⟩ := TopComb.Discrepancy.exists_halfSpace_sum_sq_le d hd
  refine ⟨c₀, hc₀, fun {V} _ {M t} e c hM h => ?_⟩
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let ψ : V → ℝ := fun v => (if c v = i then 1 else 0) - if c v = j then 1 else 0
  obtain ⟨a, s, has⟩ := H M (Function.extend e ψ 0) hM
  have h0 : ∀ x ∉ Set.range e, Function.extend e ψ 0 x = 0 := fun x hx =>
    Function.extend_apply' _ _ _ hx
  -- the two sums
  have h1 : ∑ x, Function.extend e ψ 0 x ^ 2 = #{v | c v = i} + #{v | c v = j} := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => ψ v ^ 2) _
      (fun x hx => by rw [h0 x hx]; simp) fun v => by rw [e.injective.extend_apply]]
    rw [card_filter, card_filter]
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hi : c v = i
    · have : c v ≠ j := hi ▸ hij
      simp [ψ, hi, hij]
    · by_cases hj : c v = j <;> simp [ψ, hj, hij.symm, hi]
  have h2 : ∑ x with s ≤ ∑ k, a k * (x k : ℕ), Function.extend e ψ 0 x =
      (#{v | c v = i ∧ s ≤ ∑ k, a k * (e v k : ℕ)} : ℝ) -
        #{v | c v = j ∧ s ≤ ∑ k, a k * (e v k : ℕ)} := by
    rw [sum_filter, ← Fintype.sum_of_injective e e.injective
      (fun v => if s ≤ ∑ k, a k * (e v k : ℕ) then ψ v else 0) _
      (fun x hx => by rw [h0 x hx]; simp) fun v => by rw [e.injective.extend_apply]]
    rw [card_filter, card_filter]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hs : s ≤ ∑ k, a k * (e v k : ℕ) <;> simp [ψ, hs]
  rw [h1, h2] at has
  have h3 := h.add_card_halfSpace_lt i j a s
  have h4 := h.add_card_halfSpace_lt j i a s
  -- the excess of the parts
  have hsum : (Fintype.card V : ℝ) - r * t = ∑ k : Fin r, ((#{v | c v = k} : ℝ) - t) := by
    rw [sum_sub_distrib]
    have : Fintype.card V = ∑ k : Fin r, #{v | c v = k} :=
      card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (by simp)
    rw [this]
    simp
  have hpart : ∀ k : Fin r, (#{v | c v = k} : ℝ) - t ≤ (Fintype.card V : ℝ) - r * t := by
    intro k
    rw [hsum]
    refine single_le_sum (f := fun k : Fin r => (#{v | c v = k} : ℝ) - t) (fun k _ => ?_)
      (mem_univ k)
    have : (t : ℝ) + 1 ≤ #{v | c v = k} := by exact_mod_cast h.add_one_le_card k
    linarith
  have h5 := hpart i
  have h6 := hpart j
  have h7 : (t : ℝ) + 1 ≤ #{v | c v = i} := by exact_mod_cast h.add_one_le_card i
  have h8 : (0 : ℝ) ≤ #{v | c v = j} := Nat.cast_nonneg _
  refine le_trans ?_ (has.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · gcongr
    linarith
  · have h9 : (t : ℝ) + #{v | c v = i ∧ s ≤ ∑ k, a k * (e v k : ℕ)} <
        #{v | c v = i} + #{v | c v = j ∧ s ≤ ∑ k, a k * (e v k : ℕ)} := by exact_mod_cast h3
    have h10 : (t : ℝ) + #{v | c v = j ∧ s ≤ ∑ k, a k * (e v k : ℕ)} <
        #{v | c v = j} + #{v | c v = i ∧ s ≤ ∑ k, a k * (e v k : ℕ)} := by exact_mod_cast h4
    exact sq_le_sq' (by linarith) (by linarith)

/-- **Affine maps with few vertices.** For `r ≥ 2` and `d ≥ 1` there is `c > 0` such that for all
`t ≥ 1` every set of fewer than `r t + c t^(1/2 - 1/(2d))` vertices has a placement in `ℝ^d` whose
affine map has no Tverberg `r`-partition with tolerance `t`. -/
theorem exists_linear_forall_not_isTolerant (hr : 2 ≤ r) (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧
    ∀ {V : Type*} [Fintype V] {t : ℕ}, 1 ≤ t →
      (Fintype.card V : ℝ) < r * t + c * (t : ℝ) ^ alpha d →
      ∃ p : V → Fin d → ℝ, ∀ col : V → Fin r,
        ¬ IsTolerant (fun x : V → ℝ => ∑ v, x v • p v) col t := by
  obtain ⟨c₀, hc₀, H⟩ := exists_mul_le_sq_of_isTolerant_grid hr hd
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨min 1 √(c₀ / (4 * r)), lt_min one_pos (Real.sqrt_pos.2 (by positivity)), ?_⟩
  intro V _ t ht hn
  set c := min 1 √(c₀ / (4 * r)) with hc
  set n := Fintype.card V with hndef
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hc0 : 0 < c := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  let M : ℕ := ⌈(n : ℝ) ^ (1 / d : ℝ)⌉₊
  have hnM : n ≤ M ^ d := by
    have h1 : ((n : ℝ) ^ (1 / d : ℝ)) ^ d = n := by
      rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)]
    have h2 : (n : ℝ) ≤ (M : ℝ) ^ d := by
      rw [← h1]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) d
    exact_mod_cast h2
  obtain ⟨e⟩ : Nonempty (V ↪ (Fin d → Fin M)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hnM)
  refine ⟨fun v k => ((e v k : ℕ) : ℝ), fun col h => ?_⟩
  have hcard : (r : ℝ) * (t + 1) ≤ n := by exact_mod_cast h.mul_le_card
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 fun h0 => by
    rw [h0, zero_pow (by omega)] at hnM
    have : (n : ℝ) ≤ 0 := by exact_mod_cast hnM
    linarith
  have key := H e col hM1 h
  -- the size of the grid
  have hα : (t : ℝ) ^ alpha d ≤ t := by
    refine (Real.rpow_le_rpow_of_exponent_le ht1 ?_).trans_eq (Real.rpow_one _)
    have : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
    unfold alpha
    linarith
  have hn2 : (n : ℝ) ≤ 2 * r * t := by
    have h1 : c * (t : ℝ) ^ alpha d ≤ 1 * t :=
      mul_le_mul (min_le_left _ _) hα (by positivity) zero_le_one
    nlinarith
  have hM : (M : ℝ) ≤ 4 * r * (t : ℝ) ^ (1 / d : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / d : ℝ) := Real.one_le_rpow hn1 (by positivity)
    have h2 : (n : ℝ) ^ (1 / d : ℝ) ≤ 2 * r * (t : ℝ) ^ (1 / d : ℝ) := by
      calc _ ≤ (2 * r * t : ℝ) ^ (1 / d : ℝ) := by gcongr
        _ = (2 * r : ℝ) ^ (1 / d : ℝ) * (t : ℝ) ^ (1 / d : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (2 * r : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (1 / d : ℝ) := by
            gcongr
            · linarith
            · exact (div_le_one hd0).2 hd1
        _ = _ := by rw [Real.rpow_one]
    have h3 : (M : ℝ) < (n : ℝ) ^ (1 / d : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  -- comparison of the squares
  have h1 : c ^ 2 * (4 * r) ≤ c₀ := by
    have h2 : c ^ 2 ≤ c₀ / (4 * r) := by
      rw [← Real.sq_sqrt (show 0 ≤ c₀ / (4 * r) by positivity)]
      exact pow_le_pow_left₀ hc0.le (min_le_right _ _) 2
    rwa [le_div_iff₀ (by positivity)] at h2
  have h2 : (t : ℝ) = ((t : ℝ) ^ alpha d) ^ 2 * (t : ℝ) ^ (1 / d : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    rw [show alpha d * (2 : ℕ) + 1 / d = 1 by unfold alpha; push_cast; field_simp; ring,
      Real.rpow_one]
  have h3 : 0 ≤ (n : ℝ) - r * t := by nlinarith
  have h4 : ((n : ℝ) - r * t) ^ 2 < (c * (t : ℝ) ^ alpha d) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) h3 two_ne_zero
  have h5 : (0 : ℝ) < (t : ℝ) ^ (1 / d : ℝ) := by positivity
  have h6 : c₀ * t < c₀ * t := by
    calc c₀ * t ≤ M * ((n : ℝ) - r * t) ^ 2 := key
      _ ≤ 4 * r * (t : ℝ) ^ (1 / d : ℝ) * ((n : ℝ) - r * t) ^ 2 := by gcongr
      _ < 4 * r * (t : ℝ) ^ (1 / d : ℝ) * (c * (t : ℝ) ^ alpha d) ^ 2 := by gcongr
      _ = c ^ 2 * (4 * r) * (((t : ℝ) ^ alpha d) ^ 2 * (t : ℝ) ^ (1 / d : ℝ)) := by ring
      _ = c ^ 2 * (4 * r) * t := by rw [← h2]
      _ ≤ c₀ * t := by gcongr
  exact lt_irrefl _ h6

/-- **Theorem 1.3, lower bound:** for `r ≥ 2` and `d ≥ 1` there is `c > 0` with
`r t + c t^(1/2 - 1/(2d)) ≤ N_top(r, d, t)` for all `t ≥ 1`. -/
theorem exists_mul_add_rpow_le_topNumber (hr : 2 ≤ r) (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧
    ∀ t : ℕ, 1 ≤ t → r * t + c * (t : ℝ) ^ alpha d ≤ topNumber r d t := by
  obtain ⟨c, hc, H⟩ := exists_linear_forall_not_isTolerant hr hd
  refine ⟨c, hc, fun t ht => ?_⟩
  by_contra! hcon
  obtain ⟨p, hp⟩ := H (V := Fin (topNumber r d t)) ht (by simpa using hcon)
  obtain ⟨col, hcol⟩ := guarantees_topNumber r d t _
    (show ContinuousOn (fun x : Fin (topNumber r d t) → ℝ => ∑ v, x v • p v) _ by fun_prop)
  exact hp col hcol

end TopComb.TolerantTverberg
