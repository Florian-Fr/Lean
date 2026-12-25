module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Enclosing balls with centre in the convex hull, for the maximum norm

Let `n ≥ 2`. A bounded set `X` of diameter `D` in `ℓ_∞ⁿ` lies in a closed ball of radius
`(n - 1)/n · D` whose centre belongs to the closed convex hull of `X`
(`TopComb.exists_mem_closure_convexHull_forall_dist_le`), and the standard basis vectors show that
the constant is best possible (`TopComb.exists_single_dist_ge`). This is the value of the relative
Jung constant of `ℓ_∞ⁿ`, due to S. V. Berdyshev, *The relative Jung constant in the space `ℓ_∞ⁿ`*,
Tr. Inst. Mat. Mekh. (Ekaterinburg) 5 (1998), 97–103, as quoted in Section 2 of arXiv:2607.18447.

The centres `c` of the balls of radius `ρ = (n - 1)/n · D` that contain `X` form a box `B`, the
product of the intervals `[sup xₖ - ρ, inf xₖ + ρ]`. If `B` did not meet the closed convex hull,
a linear functional `φ = ∑ₖ φₖ xₖ` would separate them. A coordinate `j` with the largest `|φⱼ|`
satisfies `|φⱼ| ≥ (∑ₖ |φₖ|)/n`, and a point of `X` with almost extremal coordinate `j` contradicts
the separation.
-/

@[expose] public section

open Finset Metric Bornology

namespace TopComb

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Let `X` be a nonempty set in `ℓ_∞ⁿ` with pairwise distances at most `D`, and `n ≥ 2`. Some
point of the closed convex hull of `X` has distance at most `(n - 1)/n · D` from every point of `X`
(S. V. Berdyshev, *The relative Jung constant in the space `ℓ_∞ⁿ`* (1998)). -/
theorem exists_mem_closure_convexHull_forall_dist_le (hι : 2 ≤ Fintype.card ι) {X : Set (ι → ℝ)}
    (hX : X.Nonempty) {D : ℝ} (hD : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) :
    ∃ c ∈ closure (convexHull ℝ X), ∀ x ∈ X,
      dist x c ≤ (Fintype.card ι - 1) / Fintype.card ι * D := by
  classical
  obtain ⟨a, ha⟩ := hX
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD a ha a ha)
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn2 : 2 ≤ n := by rw [hn]; exact_mod_cast hι
  set ρ : ℝ := (n - 1) / n * D with hρ
  have hcoord {x y : ι → ℝ} (hx : x ∈ X) (hy : y ∈ X) (k : ι) : x k - y k ≤ D :=
    (le_abs_self _).trans ((dist_le_pi_dist x y k).trans (hD x hx y hy))
  -- the largest and the smallest coordinates
  let M (k : ι) : ℝ := sSup ((fun x : ι → ℝ ↦ x k) '' X)
  let m (k : ι) : ℝ := sInf ((fun x : ι → ℝ ↦ x k) '' X)
  have hne (k : ι) : ((fun x : ι → ℝ ↦ x k) '' X).Nonempty := ⟨_, a, ha, rfl⟩
  have hM {x : ι → ℝ} (hx : x ∈ X) (k : ι) : x k ≤ M k :=
    le_csSup ⟨a k + D, by rintro _ ⟨y, hy, rfl⟩; linarith [hcoord hy ha k]⟩ ⟨x, hx, rfl⟩
  have hm {x : ι → ℝ} (hx : x ∈ X) (k : ι) : m k ≤ x k :=
    csInf_le ⟨a k - D, by rintro _ ⟨y, hy, rfl⟩; linarith [hcoord ha hy k]⟩ ⟨x, hx, rfl⟩
  have hMm (k : ι) : M k - m k ≤ D := by
    have h1 : M k ≤ m k + D := csSup_le (hne k) (by
      rintro _ ⟨x, hx, rfl⟩
      have : x k - D ≤ m k := le_csInf (hne k) (by
        rintro _ ⟨y, hy, rfl⟩; linarith [hcoord hx hy k])
      linarith)
    linarith
  have h2ρ : D ≤ 2 * ρ := by
    have : 1 / 2 ≤ (n - 1) / n := by rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
    rw [hρ]
    nlinarith
  let B : Set (ι → ℝ) := Set.Icc (fun k ↦ M k - ρ) fun k ↦ m k + ρ
  suffices h : (closure (convexHull ℝ X) ∩ B).Nonempty by
    obtain ⟨c, hc, hcB⟩ := h
    refine ⟨c, hc, fun x hx ↦ ?_⟩
    refine (dist_pi_le_iff (by linarith)).2 fun k ↦ ?_
    rw [Real.dist_eq, abs_le]
    have h1 := hcB.1 k
    have h2 := hcB.2 k
    simp only at h1 h2
    constructor <;> linarith [hM hx k, hm hx k]
  by_contra hdis
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hdis
  obtain ⟨φ, u, v, hu, huv, hv⟩ := geometric_hahn_banach_closed_compact
    (convex_convexHull ℝ X).closure isClosed_closure (convex_Icc _ _) isCompact_Icc hdis
  let w (k : ι) : ℝ := φ (Pi.single k 1)
  have hφ (x : ι → ℝ) : φ x = ∑ k, x k * w k := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    exact sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun k ↦ |w k|) univ_nonempty
  have hsumj : ∑ k, |w k| ≤ n * |w j| := by
    calc ∑ k, |w k| ≤ ∑ _k : ι, |w j| := sum_le_sum fun k _ ↦ hj k (mem_univ k)
      _ = n * |w j| := by rw [sum_const, card_univ, nsmul_eq_mul]
  -- the corner of the box where `φ` is minimal, and the largest possible value of `φ` on `X`
  let b (k : ι) : ℝ := if 0 ≤ w k then M k - ρ else m k + ρ
  let top (k : ι) : ℝ := if 0 ≤ w k then M k else m k
  have hbB : b ∈ B := by
    constructor <;> intro k <;> simp only [b] <;> split_ifs <;> linarith [hMm k]
  have hbtop (k : ι) : b k * w k = top k * w k - ρ * |w k| := by
    simp only [b, top]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hle {x : ι → ℝ} (hx : x ∈ X) (k : ι) : top k * w k - D * |w k| ≤ x k * w k := by
    simp only [top]
    split_ifs with h
    · rw [abs_of_nonneg h, ← sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hm hx k, hMm k]) h
    · have h' := not_le.1 h
      rw [abs_of_neg h']
      nlinarith [hM hx k, hMm k]
  -- a point of `X` whose coordinate `j` is almost extremal
  obtain ⟨x, hx, hxj⟩ : ∃ x ∈ X, top j * w j - (v - u) ≤ x j * w j := by
    have hvu : 0 < v - u := by linarith
    rcases (abs_nonneg (w j)).eq_or_lt with h0 | h0
    · have : w j = 0 := abs_eq_zero.1 h0.symm
      exact ⟨a, ha, by rw [this]; linarith⟩
    have hε : 0 < (v - u) / |w j| := by positivity
    have hεj : (v - u) / |w j| * |w j| = v - u := div_mul_cancel₀ _ h0.ne'
    simp only [top]
    split_ifs with h
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne j) (sub_lt_self (M j) hε)
      refine ⟨x, hx, ?_⟩
      rw [abs_of_nonneg h] at hεj hlt
      have := mul_le_mul_of_nonneg_right hlt.le h
      rw [sub_mul, hεj] at this
      exact this
    · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne j) (lt_add_of_pos_right (m j) hε)
      refine ⟨x, hx, ?_⟩
      rw [abs_of_neg (not_le.1 h)] at hεj hlt
      have := mul_le_mul_of_nonpos_right hlt.le (not_le.1 h).le
      rw [add_mul] at this
      simp only at this
      linarith
  have h1 : φ x < u := hu x (subset_closure (subset_convexHull ℝ X hx))
  have h2 : v < φ b := hv b hbB
  have h3 : ∑ k, top k * w k - (v - u) - D * (∑ k, |w k| - |w j|) ≤ φ x := by
    rw [hφ, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun k ↦ |w k|) (mem_univ j),
      ← add_sum_erase univ (fun k ↦ x k * w k) (mem_univ j)]
    have : ∑ k ∈ univ.erase j, (top k * w k - D * |w k|) ≤ ∑ k ∈ univ.erase j, x k * w k :=
      sum_le_sum fun k _ ↦ hle hx k
    rw [sum_sub_distrib, ← mul_sum] at this
    linarith
  have h4 : φ b = ∑ k, top k * w k - ρ * ∑ k, |w k| := by
    rw [hφ, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ hbtop k
  have h5 : D * (∑ k, |w k| - |w j|) ≤ ρ * ∑ k, |w k| := by
    have h6 : ρ * ∑ k, |w k| = D * (∑ k, |w k| - (∑ k, |w k|) / n) := by
      rw [hρ]; field_simp
    rw [h6]
    refine mul_le_mul_of_nonneg_left ?_ hD0
    have : (∑ k, |w k|) / n ≤ |w j| := by
      rw [div_le_iff₀ (by linarith), mul_comm]; exact hsumj
    linarith
  linarith

omit [Nonempty ι] in
/-- The standard basis vectors of `ℓ_∞ⁿ` have pairwise distances at most one. -/
theorem dist_single_one_le [DecidableEq ι] (i j : ι) :
    dist (Pi.single i 1 : ι → ℝ) (Pi.single j 1) ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).2 fun k ↦ ?_
  rw [Real.dist_eq]
  by_cases h : k = i <;> by_cases h' : k = j <;> simp [Pi.single_apply, h, h'] <;>
    split_ifs <;> simp

/-- Every point of the convex hull of the standard basis vectors of `ℓ_∞ⁿ` has distance at least
`(n - 1)/n` from one of them; so the constant in
`TopComb.exists_mem_closure_convexHull_forall_dist_le` is best possible. -/
theorem exists_single_dist_ge [DecidableEq ι] {c : ι → ℝ}
    (hc : c ∈ convexHull ℝ (Set.range fun i : ι ↦ (Pi.single i 1 : ι → ℝ))) :
    ∃ i, ((Fintype.card ι : ℝ) - 1) / Fintype.card ι ≤ dist (Pi.single i 1) c := by
  have hsum : ∑ k, c k = 1 := by
    have h : convexHull ℝ (Set.range fun i : ι ↦ (Pi.single i 1 : ι → ℝ)) ⊆
        {c | ∑ k, c k = 1} := by
      refine convexHull_min ?_ fun x hx y hy s t _ _ hst ↦ ?_
      · rintro _ ⟨i, rfl⟩
        simp
      · simp only [Set.mem_ofPred_eq] at hx hy ⊢
        simp [sum_add_distrib, ← mul_sum, hx, hy, hst]
    exact h hc
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, c i ≤ 1 / Fintype.card ι := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [hsum, sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hn.ne']
  refine ⟨i, le_trans ?_ (dist_le_pi_dist _ _ i)⟩
  rw [Pi.single_eq_same, Real.dist_eq, sub_div, div_self hn.ne']
  exact le_trans (by linarith) (le_abs_self _)

end TopComb
