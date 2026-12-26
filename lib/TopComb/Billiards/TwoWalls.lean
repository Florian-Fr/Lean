module

public import TopComb.Billiards.BrokenLines
public import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Broken lines that are reflected at two convex sets

Let `A` and `B` be two convex sets in a Euclidean space such that every point at distance at most
`ε < ε₀` from both sets is at distance at most `c ε` from their intersection. A broken line that is
reflected alternately at `A` and `B`, with segments shorter than `ε₀`, has at most
`2 * (c + 1) ^ 2 + 4` reflections (`IsReflectedLine.le_of_two_walls`).

The proof is the one of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Theorem 9.4.4 for two walls. Replace alternate vertices by shortcuts, except for the vertex `p` for
which the shortcut gains least, and move `p` to a point `z` of the intersection. The new line passes
through `z`, so it is not shorter than the given one. The loss at `z` is at most a constant times
the gain at `p`; this estimate for triangles is `dist_add_dist_sub_dist_le`.
-/

@[expose] public section

open Set Finset
open scoped RealInnerProductSpace

namespace TopComb.Billiards

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### An estimate for triangles -/

/-- The scalar form of the estimate for triangles. -/
theorem sq_add_le_sq_of_sq_eq {s h K x R : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hx : -(K * h) ≤ x) (hR : R ^ 2 = s ^ 2 + h ^ 2) (hsR : s ≤ R) :
    0 ≤ s + x + (K ^ 2 + 1) * (R - s) ∧
      s ^ 2 + 2 * s * x + (K * h) ^ 2 ≤ (s + x + (K ^ 2 + 1) * (R - s)) ^ 2 := by
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 ≤ p ∧ R = s + p := ⟨R - s, sub_nonneg.2 hsR, by ring⟩
  have hh2 : h ^ 2 = p * (p + 2 * s) := by linarith
  rw [add_sub_cancel_left]
  set A := (K ^ 2 + 1) * p with hA
  have hA0 : 0 ≤ A := by positivity
  have hKh : 0 ≤ K * h := by positivity
  have hexp : (s + x + A) ^ 2 - (s ^ 2 + 2 * s * x + (K * h) ^ 2) =
      (x + A) ^ 2 + 2 * s * A - (K * h) ^ 2 := by ring
  rcases le_or_gt (K * h) A with h1 | h1
  · have h2 : (A - K * h) ^ 2 ≤ (x + A) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : 2 * (K * h) ≤ A + 2 * s := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have : (A + 2 * s) ^ 2 - (2 * (K * h)) ^ 2 = (K ^ 2 * p - (p + 2 * s)) ^ 2 := by
        rw [mul_pow, mul_pow, hh2, hA]
        ring
      nlinarith [sq_nonneg (K ^ 2 * p - (p + 2 * s))]
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg hA0 (sub_nonneg.2 h3)]
  · have hp0 : 0 ≤ p * (K ^ 2 * p) := by positivity
    have h2 : A ^ 2 < (K * h) ^ 2 := pow_lt_pow_left₀ h1 hA0 two_ne_zero
    have h3 : K ^ 2 * p ≤ 2 * s := by
      by_contra! h4
      have h5 : (K * h) ^ 2 ≤ K ^ 2 * p * (p + K ^ 2 * p) := by
        rw [mul_pow, hh2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h6 : A ^ 2 = K ^ 2 * p * (p + K ^ 2 * p) + p * (K ^ 2 * p) + p ^ 2 := by
        rw [hA]
        ring
      nlinarith [sq_nonneg p]
    have h4 : (K * h) ^ 2 ≤ 2 * s * A := by
      have : 2 * s * A - (K * h) ^ 2 = p * (2 * s - K ^ 2 * p) := by
        rw [mul_pow, hh2, hA]
        ring
      nlinarith [mul_nonneg hp (sub_nonneg.2 h3)]
    refine ⟨?_, by nlinarith [sq_nonneg (x + A)]⟩
    have h5 : K * h ≤ s + A := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith [sq_nonneg s, sq_nonneg A]
    linarith

/-- One side of the triangle. -/
theorem norm_add_le_of_sq_eq {α v : E} {h K x R : ℝ} (hh : 0 ≤ h) (hK : 0 ≤ K) (hv : ‖v‖ ≤ K * h)
    (hx : |x| ≤ ‖v‖) (hα : ⟪α, v⟫ = ‖α‖ * x) (hR : R ^ 2 = ‖α‖ ^ 2 + h ^ 2) (hsR : ‖α‖ ≤ R) :
    ‖α + v‖ ≤ ‖α‖ + x + (K ^ 2 + 1) * (R - ‖α‖) := by
  have hx' : -(K * h) ≤ x := by linarith [neg_abs_le x]
  obtain ⟨h1, h2⟩ := sq_add_le_sq_of_sq_eq (norm_nonneg α) hh hK hx' hR hsR
  refine abs_le_of_sq_le_sq' ?_ h1 |>.2
  rw [norm_add_sq_real, hα]
  nlinarith [pow_le_pow_left₀ (norm_nonneg v) hv 2]

/-- **An estimate for triangles.** Let `q` be the point of the segment from `a` to `c` next to `p`,
and let `z` be a point whose distance from `q` is at most `K` times the distance of `p` and `q`.
Then the excess `|a z| + |z c| - |a c|` is at most `K ^ 2 + 1` times the excess
`|a p| + |p c| - |a c|`. -/
theorem dist_add_dist_sub_dist_le {a c p q z : E} {K : ℝ} (hK : 0 ≤ K) (hq : q ∈ segment ℝ a c)
    (ha : ⟪p - q, a - q⟫ ≤ 0) (hc : ⟪p - q, c - q⟫ ≤ 0) (hz : dist z q ≤ K * dist p q) :
    dist a z + dist z c - dist a c ≤ (K ^ 2 + 1) * (dist a p + dist p c - dist a c) := by
  have hac : dist a q + dist q c = dist a c := dist_add_dist_of_mem_segment hq
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hqdef⟩ := segment_eq_image' ℝ a c ▸ hq
  replace hqdef : q = a + θ • (c - a) := hqdef.symm
  set h := dist p q
  have hside (b : E) (hb : ⟪p - q, b - q⟫ ≤ 0) : ∃ R, R ^ 2 = ‖b - q‖ ^ 2 + h ^ 2 ∧
      ‖b - q‖ ≤ R ∧ R ≤ dist b p := by
    refine ⟨√(‖b - q‖ ^ 2 + h ^ 2), Real.sq_sqrt (by positivity),
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg h]), Real.sqrt_le_left dist_nonneg |>.2 ?_⟩
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right b p q, norm_sub_sq_real (b - q), real_inner_comm,
      ← dist_eq_norm p q]
    linarith
  obtain ⟨R, hR, hR1, hR2⟩ := hside a ha
  obtain ⟨S, hS, hS1, hS2⟩ := hside c hc
  set e := ‖c - a‖⁻¹ • (c - a) with he
  have he1 : ‖e‖ ≤ 1 := by
    rw [he, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hce : c - a = ‖c - a‖ • e := by
    rcases eq_or_ne (c - a) 0 with h0 | h0
    · rw [h0, norm_zero, zero_smul]
    · rw [he, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  have hea : a - q = -(‖a - q‖ • e) := by
    have h1 : a - q = -(θ • (c - a)) := by rw [hqdef]; abel
    rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg hθ0, mul_smul, ← hce]
  have hec : c - q = ‖c - q‖ • e := by
    have h1 : c - q = (1 - θ) • (c - a) := by rw [hqdef]; module
    rw [h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hθ1), mul_smul, ← hce]
  have hv : ‖-(z - q)‖ ≤ K * h := by rwa [norm_neg, ← dist_eq_norm]
  have hx : |⟪z - q, e⟫| ≤ ‖-(z - q)‖ := by
    rw [norm_neg]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) he1)
  have h1 := norm_add_le_of_sq_eq (α := a - q) dist_nonneg hK hv hx
    (by rw [hea, inner_neg_neg, real_inner_smul_left, ← hea, real_inner_comm]) hR hR1
  have h2 := norm_add_le_of_sq_eq (α := c - q) dist_nonneg hK hv (x := -⟪z - q, e⟫)
    (by rwa [abs_neg])
    (by rw [hec, inner_neg_right, real_inner_smul_left, ← hec, real_inner_comm, mul_neg]) hS hS1
  have e1 : dist a z = ‖a - q + -(z - q)‖ := by rw [dist_eq_norm]; congr 1; abel
  have e2 : dist z c = ‖c - q + -(z - q)‖ := by rw [dist_comm, dist_eq_norm]; congr 1; abel
  rw [e1, e2]
  rw [dist_eq_norm a q, dist_comm q c, dist_eq_norm c q] at hac
  rw [dist_comm c p] at hS2
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hR2 hS2) (by positivity : 0 ≤ K ^ 2 + 1)]

/-- Two sets `A` and `B` are **nondegenerate** with constants `c` and `ε₀` if every point that is
`ε`-close to both sets, `ε < ε₀`, is `c ε`-close to the intersection. -/
def IsNondegeneratePair (A B : Set E) (c ε₀ : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε₀ → ∀ p, (∃ y ∈ A, dist p y ≤ ε) → (∃ y ∈ B, dist p y ≤ ε) →
    ∃ z ∈ A ∩ B, dist p z ≤ c * ε

omit [InnerProductSpace ℝ E] in
theorem IsNondegeneratePair.symm {A B : Set E} {c ε₀ : ℝ} (h : IsNondegeneratePair A B c ε₀) :
    IsNondegeneratePair B A c ε₀ := fun ε h0 h1 p hB hA ↦ by
  rw [inter_comm]
  exact h ε h0 h1 p hA hB

/-- A detour over the intersection of two nondegenerate sets costs at most `(c + 1) ^ 2 + 1` times
as much as a detour from one set to the other and back. -/
theorem exists_mem_inter_excess_le {A B : Set E} {c ε₀ : ℝ} (hA : Convex ℝ A)
    (hAB : IsNondegeneratePair A B c ε₀) {a b p : E} (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ B)
    (hap : dist a p < ε₀) (hd : dist a b < dist a p + dist p b) :
    ∃ z ∈ A ∩ B, dist a z + dist z b - dist a b ≤
      ((c + 1) ^ 2 + 1) * (dist a p + dist p b - dist a b) := by
  have hcomp : IsComplete (segment ℝ a b) := by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isComplete
  obtain ⟨q, hq, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨a, left_mem_segment ℝ a b⟩ hcomp
    (convex_segment a b) p
  rw [norm_eq_iInf_iff_real_inner_le_zero (convex_segment a b) hq] at hmin
  have ha' := hmin a (left_mem_segment ℝ a b)
  have hb' := hmin b (right_mem_segment ℝ a b)
  have hpq : 0 < dist p q := by
    refine dist_pos.2 fun h ↦ ?_
    rw [← h] at hq
    exact hd.ne (dist_add_dist_of_mem_segment hq).symm
  have hle : dist p q ≤ dist a p := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [dist_comm a p, dist_eq_norm p a, ← sub_sub_sub_cancel_right p a q, norm_sub_sq_real,
      ← dist_eq_norm p q]
    nlinarith [sq_nonneg ‖a - q‖]
  obtain ⟨z, hz, hpz⟩ := hAB (dist p q) hpq (hle.trans_lt hap) p
    ⟨q, hA.segment_subset ha hb hq, le_rfl⟩ ⟨p, hp, by rw [dist_self]; exact hpq.le⟩
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (dist_nonneg.trans hpz) hpq
  refine ⟨z, hz, dist_add_dist_sub_dist_le (by positivity) hq ha' hb' ?_⟩
  linarith [dist_triangle z p q, dist_comm z p]

namespace IsReflectedLine

variable {C : ℕ → Set E} {N : ℕ} {w u : ℕ → E}

omit [InnerProductSpace ℝ E] in
/-- Shortcuts at alternate vertices. -/
private theorem dist_add_sum_le (w : ℕ → E) {i j : ℕ} (hij : i ≤ j) :
    dist (w (2 * i + 1)) (w (2 * j + 1)) + ∑ m ∈ Ico i j, (dist (w (2 * m + 1)) (w (2 * m + 2)) +
      dist (w (2 * m + 2)) (w (2 * m + 3)) - dist (w (2 * m + 1)) (w (2 * m + 3))) ≤
      ∑ k ∈ Ico (2 * i + 1) (2 * j + 1), dist (w k) (w (k + 1)) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [sum_Ico_succ_top hij, show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
    have := dist_triangle (w (2 * i + 1)) (w (2 * j + 1)) (w (2 * j + 1 + 1 + 1))
    simp only [add_assoc, Nat.reduceAdd] at *
    linarith

/-- **The number of reflections at two walls.** Let `A = C 0` and `B = C 1` be convex sets that are
nondegenerate with constants `c` and `ε₀`. If a broken line is reflected at the sets
`A, B, A, B, …`, and its segments between two reflections are shorter than `ε₀`, then there are at
most `2 * (c + 1) ^ 2 + 4` reflections. -/
theorem le_of_two_walls (h : IsReflectedLine C N w u) (hC : ∀ k < N, Convex ℝ (C k))
    (hper : ∀ k, k + 2 < N → C (k + 2) = C k) {c ε₀ : ℝ}
    (hnd : IsNondegeneratePair (C 0) (C 1) c ε₀)
    (hdist : ∀ k, k + 1 < N → dist (w (k + 1)) (w (k + 2)) < ε₀) :
    (N : ℝ) ≤ 2 * (c + 1) ^ 2 + 4 := by
  rcases le_or_gt N 2 with hN | hN
  · have : (N : ℝ) ≤ 2 := by exact_mod_cast hN
    nlinarith [sq_nonneg (c + 1)]
  set M := (N - 1) / 2 with hM
  have hM0 : 0 < M := by omega
  have hMN : 2 * M < N := by omega
  have hNM : N ≤ 2 * M + 2 := by omega
  -- the sets with even index are `C 0`, those with odd index are `C 1`
  have heven (m : ℕ) (hm : 2 * m < N) : C (2 * m) = C 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [mul_add, mul_one, hper _ (by omega), ih (by omega)]
  have hodd (m : ℕ) (hm : 2 * m + 1 < N) : C (2 * m + 1) = C 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, hper _ (by omega), ih (by omega)]
  have hmem {k : ℕ} (hk : k < N) : w (k + 1) ∈ C k := (h.reflectsAt k hk).mem
  -- the excess at the middle vertices
  set d : ℕ → ℝ := fun m ↦ dist (w (2 * m + 1)) (w (2 * m + 2)) +
    dist (w (2 * m + 2)) (w (2 * m + 3)) - dist (w (2 * m + 1)) (w (2 * m + 3)) with hd
  have hd0 (m : ℕ) (hm : m < M) : 0 < d m :=
    sub_pos.2 (h.dist_lt_dist_add_dist (k := 2 * m + 1) (by omega))
  obtain ⟨j, hj, hjmin⟩ := (range M).exists_min_image d ⟨0, Finset.mem_range.2 hM0⟩
  rw [Finset.mem_range] at hj
  obtain ⟨z, hz, hzd⟩ := exists_mem_inter_excess_le (a := w (2 * j + 1)) (b := w (2 * j + 3))
    (p := w (2 * j + 2)) (by simpa using hC 0 (by omega)) hnd
    (by rw [← heven j (by omega)]; exact hmem (by omega))
    (by rw [← heven (j + 1) (by omega)]; exact hmem (k := 2 * j + 2) (by omega))
    (by rw [← hodd j (by omega)]; exact hmem (k := 2 * j + 1) (by omega))
    (hdist (2 * j) (by omega)) (sub_pos.1 (hd0 j hj))
  have hzC (k : ℕ) (hk : k < N) : z ∈ C k := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact heven m hk ▸ hz.1
    · exact hodd m hk ▸ hz.2
  -- the way over `z`
  have hL := h.sum_dist_le_of_mem hzC
  have h1 := dist_add_sum_le w j.zero_le
  have h2 := dist_add_sum_le w (i := j + 1) (j := M) hj
  have h3 := dist_le_Ico_sum_dist w (m := 2 * M + 1) (n := N + 1) (by omega)
  have h4 : ∑ k ∈ range (N + 1), dist (w k) (w (k + 1)) = dist (w 0) (w 1) +
      ∑ k ∈ Ico 1 (2 * j + 1), dist (w k) (w (k + 1)) + (dist (w (2 * j + 1)) (w (2 * j + 2)) +
      dist (w (2 * j + 2)) (w (2 * j + 3))) + ∑ k ∈ Ico (2 * j + 3) (2 * M + 1),
      dist (w k) (w (k + 1)) + ∑ k ∈ Ico (2 * M + 1) (N + 1), dist (w k) (w (k + 1)) := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ N + 1),
      ← sum_Ico_consecutive _ (by omega : 1 ≤ 2 * j + 1) (by omega : 2 * j + 1 ≤ N + 1),
      ← sum_Ico_consecutive _ (by omega : 2 * j + 1 ≤ 2 * j + 3) (by omega : 2 * j + 3 ≤ N + 1),
      ← sum_Ico_consecutive _ (by omega : 2 * j + 3 ≤ 2 * M + 1) (by omega : 2 * M + 1 ≤ N + 1),
      sum_Ico_succ_top (by omega : 2 * j + 1 ≤ 2 * j + 2), sum_Ico_succ_top le_rfl]
    simp
    ring
  have h5 : ∑ m ∈ range M, d m = ∑ m ∈ Ico 0 j, d m + d j + ∑ m ∈ Ico (j + 1) M, d m := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le j) hj.le, sum_eq_sum_Ico_succ_bot hj]
    ring
  have h6 : (M : ℝ) * d j ≤ ∑ m ∈ range M, d m := by
    simpa using card_nsmul_le_sum (range M) d (d j) hjmin
  have t1 := dist_triangle4 (w 0) (w 1) (w (2 * j + 1)) z
  have t2 := dist_triangle4 z (w (2 * j + 3)) (w (2 * M + 1)) (w (N + 1))
  have h7 : (M : ℝ) * d j ≤ ((c + 1) ^ 2 + 1) * d j := by
    refine le_trans ?_ hzd
    have e1 : 2 * (j + 1) + 1 = 2 * j + 3 := by ring
    rw [e1] at h2
    simp only [mul_zero, zero_add] at h1
    linarith
  have h8 : (M : ℝ) ≤ (c + 1) ^ 2 + 1 := le_of_mul_le_mul_right h7 (hd0 j hj)
  have h9 : (N : ℝ) ≤ 2 * M + 2 := by exact_mod_cast hNM
  linarith

end IsReflectedLine

end TopComb.Billiards
