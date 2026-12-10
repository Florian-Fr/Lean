module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Pór's lemma on linear functions along q-ordered sequences

Let `a i t` (`i ≤ ζ K`, `t < K`) be positive numbers which are *ordered `q`-increasing*:
for `i < j` and `t + 1 < K`, `q · a i (t+1) · a j t < a j (t+1) · a i t`, i.e. the consecutive
ratios of the later sequence beat those of the earlier one by a factor `q > 3`. Let
`Δ i = ∑_{u < K} β u · a i u` with `β ≠ 0`, and suppose `Δ` vanishes at the `K - 1` points
`ζ 1 < ⋯ < ζ (K-1)`, where consecutive `ζ`s (including the ends `ζ 0` and `ζ K`) are at
distance `≥ 3`. Then (`plines`) in the `t`-th gap, at distance `≥ 2` from its ends, the term
`β t · a i t` dominates: `β t ≠ 0` and `|Δ i - β t · a i t| ≤ 2/(q-1) · |β t · a i t|`.

## Proof idea

Write `w i u = |β u| · a i u`, and call `s` an *argmax at `i`* (`PLines.IsAM`) if `w i ·`
is maximal at `s` among `u < K`.
* Chaining the ordering gives `q^(v-u) · a i v · a j u ≤ a j v · a i u` for `i < j`, `u ≤ v`
  (`PLines.ratio_chain`); hence argmaxes are monotone in `i` (`PLines.argmax_mono`), and if `s`
  is an argmax at `j` then `w i` decays geometrically away from `s`: to the left of `s` if
  `j < i`, to the right if `i < j` (`PLines.bound_left`, `PLines.bound_right`).
* If `s` is an argmax at points on both sides of `i`, then `w i s` dominates the rest of the sum
  up to a factor `2 ∑_{n ≥ 1} q^{-n} = 2/(q-1) < 1` (`PLines.dominate`).
* So the argmax must jump strictly across every zero of `Δ` (`PLines.jump`). Counting the zeros
  to the left and to the right (`PLines.lower`, `PLines.upper`) pins the argmax in the `t`-th
  gap to be `t`, and domination there is the claim.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace PLines

variable {q : ℝ} {K N : ℕ} {a : ℕ → ℕ → ℝ} {β : ℕ → ℝ}

/-- `s` is an argmax of `u ↦ |β u| * a i u` over `u < K`. -/
def IsAM (K : ℕ) (a : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (i s : ℕ) : Prop :=
  s < K ∧ ∀ v < K, |β v| * a i v ≤ |β s| * a i s

/-- Chaining the ordering: `q ^ n * (a i (u + n) * a j u) ≤ a j (u + n) * a i u`. -/
theorem ratio_chain (hq : 1 ≤ q) (hpos : ∀ i ≤ N, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ N → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) (u : ℕ) :
    ∀ n, u + n < K → q ^ n * (a i (u + n) * a j u) ≤ a j (u + n) * a i u := by
  intro n
  induction n with
  | zero => intro _; simp [mul_comm]
  | succ n ih =>
    intro hn
    have hi : i ≤ N := by omega
    have ih := ih (by omega)
    have hstep := hord i j hij hj (u + n) (by omega)
    have hA := hpos i hi (u + n) (by omega)
    have hB := hpos j hj u (by omega)
    have hC := hpos j hj (u + n) (by omega)
    have hD := hpos i hi u (by omega)
    have hE := hpos i hi (u + n + 1) (by omega)
    have hqn : 0 ≤ q ^ n := pow_nonneg (by linarith) n
    have key := mul_le_mul ih hstep.le
      (mul_nonneg (by linarith) (mul_pos hE hC).le) (mul_pos hC hD).le
    rw [← add_assoc, pow_succ]
    refine le_of_mul_le_mul_right ?_ (mul_pos hA hC)
    linear_combination key

/-- The strict ratio inequality for `u < v`. -/
theorem ratio_lt (hq : 1 < q) (hpos : ∀ i ≤ N, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ N → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) {u v : ℕ} (huv : u < v) (hv : v < K) :
    a i v * a j u < a j v * a i u := by
  have h := ratio_chain hq.le hpos hord hij hj u (v - u) (by omega)
  rw [show u + (v - u) = v by omega] at h
  have hX : 0 < a i v * a j u := mul_pos (hpos i (by omega) v hv) (hpos j hj u (by omega))
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left hX (one_lt_pow₀ hq (by omega))) h

/-- Every point has an argmax (when `K > 0`). -/
theorem argmax_exists (hK : 0 < K) (i : ℕ) : ∃ s, IsAM K a β i s := by
  obtain ⟨s, hs, hmax⟩ := exists_max_image (range K) (fun v => |β v| * a i v)
    (nonempty_range_iff.2 (by omega))
  exact ⟨s, mem_range.1 hs, fun v hv => hmax v (mem_range.2 hv)⟩

/-- The maximal weight is positive. -/
theorem argmax_pos (hpos : ∀ i ≤ N, ∀ t < K, 0 < a i t) (hβ : ∃ t < K, β t ≠ 0)
    {i s : ℕ} (hi : i ≤ N) (hs : IsAM K a β i s) : 0 < |β s| * a i s := by
  obtain ⟨t, ht, hbt⟩ := hβ
  have h1 := hs.2 t ht
  have h2 : 0 < |β t| * a i t := mul_pos (abs_pos.2 hbt) (hpos i hi t ht)
  linarith

/-- The coefficient at an argmax is nonzero. -/
theorem argmax_ne (hpos : ∀ i ≤ N, ∀ t < K, 0 < a i t) (hβ : ∃ t < K, β t ≠ 0)
    {i s : ℕ} (hi : i ≤ N) (hs : IsAM K a β i s) : β s ≠ 0 := by
  intro h
  have := argmax_pos hpos hβ hi hs
  simp [h] at this

/-- Argmaxes are monotone in the point. -/
theorem argmax_mono (hq : 1 < q) (hpos : ∀ i ≤ N, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ N → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    (hβ : ∃ t < K, β t ≠ 0) {i j s s' : ℕ} (hij : i < j) (hj : j ≤ N)
    (hs : IsAM K a β i s) (hs' : IsAM K a β j s') : s ≤ s' := by
  by_contra h
  push Not at h
  have hrat := ratio_lt hq hpos hord hij hj h hs.1
  have hb : 0 < |β s| := abs_pos.2 (argmax_ne hpos hβ (by omega) hs)
  have h1 := mul_le_mul_of_nonneg_right (hs.2 s' hs'.1) (hpos j hj s' hs'.1).le
  have h2 := mul_lt_mul_of_pos_left hrat hb
  have h3 := mul_le_mul_of_nonneg_right (hs'.2 s hs.1) (hpos i (by omega) s' hs'.1).le
  linarith

/-- Geometric decay to the left of an argmax at an earlier point. -/
theorem bound_left (hq : 1 ≤ q) (hpos : ∀ i ≤ N, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ N → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    {i j s v : ℕ} (hji : j < i) (hi : i ≤ N) (hs : IsAM K a β j s) (hv : v < s) :
    q ^ (s - v) * (|β v| * a i v) ≤ |β s| * a i s := by
  have hsK := hs.1
  have hch := ratio_chain hq hpos hord hji hi v (s - v) (by omega)
  rw [show v + (s - v) = s by omega] at hch
  have h1 := mul_le_mul_of_nonneg_left hch (abs_nonneg (β v))
  have h2 := mul_le_mul_of_nonneg_left (hs.2 v (by omega)) (hpos i hi s hsK).le
  refine le_of_mul_le_mul_left ?_ (hpos j (by omega) s hsK)
  linear_combination h1 + h2

/-- Geometric decay to the right of an argmax at a later point. -/
theorem bound_right (hq : 1 ≤ q) (hpos : ∀ i ≤ N, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ N → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    {i j s v : ℕ} (hij : i < j) (hj : j ≤ N) (hs : IsAM K a β j s) (hsv : s < v)
    (hv : v < K) :
    q ^ (v - s) * (|β v| * a i v) ≤ |β s| * a i s := by
  have hsK := hs.1
  have hch := ratio_chain hq hpos hord hij hj s (v - s) (by omega)
  rw [show s + (v - s) = v by omega] at hch
  have h1 := mul_le_mul_of_nonneg_left hch (abs_nonneg (β v))
  have h2 := mul_le_mul_of_nonneg_left (hs.2 v hv) (hpos i (by omega) s hsK).le
  refine le_of_mul_le_mul_left ?_ (hpos j hj s hsK)
  linear_combination h1 + h2

/-- A finite geometric sum: `∑_{k < n} q^{-(k+1)} ≤ 1/(q-1)`. -/
theorem geom_le (hq : 1 < q) (n : ℕ) : ∑ k ∈ range n, (q ^ (k + 1))⁻¹ ≤ 1 / (q - 1) := by
  have hq0 : q - 1 ≠ 0 := by linarith
  have h : ∀ n : ℕ, ∑ k ∈ range n, (q ^ (k + 1))⁻¹ = (1 - (q ^ n)⁻¹) / (q - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      have : q ^ n ≠ 0 := pow_ne_zero n (by linarith)
      field_simp
      ring
  rw [h]
  gcongr
  have : 0 ≤ (q ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) n)
  linarith

/-- From `q ^ n * x ≤ y` to `x ≤ y * (q ^ n)⁻¹`. -/
theorem le_mul_inv_pow (hq : 1 < q) {x y : ℝ} {n : ℕ} (h : q ^ n * x ≤ y) :
    x ≤ y * (q ^ n)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (by linarith) n)]
  linarith

/-- Two-sided domination: if `s` is an argmax at points on both sides of `i`, then the `s`-th
term dominates `Δ i` up to a factor `2 / (q - 1)`. -/
theorem dominate (hq : 1 < q) (hpos : ∀ i ≤ N, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ N → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    {i j j' s : ℕ} (hji : j < i) (hij' : i < j') (hj' : j' ≤ N)
    (hs : IsAM K a β j s) (hs' : IsAM K a β j' s) :
    |∑ u ∈ range K, β u * a i u - β s * a i s| ≤ 2 / (q - 1) * (|β s| * a i s) := by
  set W := |β s| * a i s
  have hsK := hs.1
  have hW : 0 ≤ W := mul_nonneg (abs_nonneg _) (hpos i (by omega) s hsK).le
  have habs : ∀ v < K, |β v * a i v| = |β v| * a i v := fun v hv => by
    rw [abs_mul, abs_of_pos (hpos i (by omega) v hv)]
  have split : ∑ u ∈ range K, β u * a i u - β s * a i s =
      ∑ u ∈ range s, β u * a i u + ∑ u ∈ Ico (s + 1) K, β u * a i u := by
    rw [← sum_range_add_sum_Ico _ hsK.le, sum_eq_sum_Ico_succ_bot hsK]
    ring
  have hL : ∑ u ∈ range s, |β u * a i u| ≤ W * (1 / (q - 1)) := by
    calc ∑ u ∈ range s, |β u * a i u| ≤ ∑ u ∈ range s, W * (q ^ (s - u))⁻¹ := by
          refine sum_le_sum fun v hv => ?_
          have hv := mem_range.1 hv
          rw [habs v (by omega)]
          exact le_mul_inv_pow hq (bound_left hq.le hpos hord hji (by omega) hs hv)
      _ = W * ∑ k ∈ range s, (q ^ (k + 1))⁻¹ := by
          rw [← mul_sum, ← sum_range_reflect (fun k => (q ^ (k + 1))⁻¹) s]
          refine congrArg _ (sum_congr rfl fun v hv => ?_)
          rw [show s - 1 - v + 1 = s - v by have := mem_range.1 hv; omega]
      _ ≤ W * (1 / (q - 1)) :=
          mul_le_mul_of_nonneg_left (geom_le hq s) hW
  have hR : ∑ u ∈ Ico (s + 1) K, |β u * a i u| ≤ W * (1 / (q - 1)) := by
    calc ∑ u ∈ Ico (s + 1) K, |β u * a i u|
          ≤ ∑ u ∈ Ico (s + 1) K, W * (q ^ (u - s))⁻¹ := by
          refine sum_le_sum fun v hv => ?_
          have hv := mem_Ico.1 hv
          rw [habs v hv.2]
          exact le_mul_inv_pow hq (bound_right hq.le hpos hord hij' hj' hs' (by omega) hv.2)
      _ = W * ∑ k ∈ range (K - (s + 1)), (q ^ (k + 1))⁻¹ := by
          rw [← mul_sum, sum_Ico_eq_sum_range]
          refine congrArg _ (sum_congr rfl fun v _ => ?_)
          rw [show s + 1 + v - s = v + 1 by omega]
      _ ≤ W * (1 / (q - 1)) :=
          mul_le_mul_of_nonneg_left (geom_le hq _) hW
  rw [split]
  calc |∑ u ∈ range s, β u * a i u + ∑ u ∈ Ico (s + 1) K, β u * a i u|
        ≤ |∑ u ∈ range s, β u * a i u| + |∑ u ∈ Ico (s + 1) K, β u * a i u| := abs_add_le _ _
    _ ≤ ∑ u ∈ range s, |β u * a i u| + ∑ u ∈ Ico (s + 1) K, |β u * a i u| :=
        add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
    _ ≤ 2 / (q - 1) * W := by
        rw [show 2 / (q - 1) * W = W * (1 / (q - 1)) + W * (1 / (q - 1)) by ring]
        exact add_le_add hL hR

/-- The argmax jumps strictly across a zero of `Δ`. -/
theorem jump (hq : 3 < q) (hpos : ∀ i ≤ N, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ N → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    (hβ : ∃ t < K, β t ≠ 0) {z j j' σ σ' : ℕ} (hjz : j < z) (hzj' : z < j') (hj' : j' ≤ N)
    (h0 : ∑ u ∈ range K, β u * a z u = 0) (hσ : IsAM K a β j σ) (hσ' : IsAM K a β j' σ') :
    σ < σ' := by
  by_contra h
  have h1 := argmax_mono (by linarith) hpos hord hβ (hjz.trans hzj') hj' hσ hσ'
  obtain rfl : σ' = σ := by omega
  have hd := dominate (by linarith) hpos hord hjz hzj' hj' hσ hσ'
  have hz : 0 < a z σ' := hpos z (by omega) σ' hσ.1
  rw [h0, zero_sub, abs_neg, abs_mul, abs_of_pos hz] at hd
  have hW : 0 < |β σ'| * a z σ' := mul_pos (abs_pos.2 (argmax_ne hpos hβ (by omega) hσ)) hz
  have hc : 2 / (q - 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  nlinarith

/-- Gaps between the `ζ`s add up. -/
theorem zeta_add {ζ : ℕ → ℕ} (hζ : ∀ s < K, ζ s + 3 ≤ ζ (s + 1)) :
    ∀ n s, s + n ≤ K → ζ s + 3 * n ≤ ζ (s + n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro s hs
    have h1 := ih s (by omega)
    have h2 := hζ (s + n) (by omega)
    rw [← add_assoc]
    omega

/-- `ζ s ≤ ζ K`. -/
theorem zeta_le {ζ : ℕ → ℕ} (hζ : ∀ s < K, ζ s + 3 ≤ ζ (s + 1)) {s : ℕ} (hs : s ≤ K) :
    ζ s ≤ ζ K := by
  have := zeta_add hζ (K - s) s (by omega)
  rw [show s + (K - s) = K by omega] at this
  omega

/-- Counting zeros to the left: an argmax at a point `> ζ s` is `≥ s`. -/
theorem lower (hq : 3 < q) {ζ : ℕ → ℕ} (hpos : ∀ i ≤ ζ K, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ ζ K → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    (hβ : ∃ t < K, β t ≠ 0) (hζ : ∀ s < K, ζ s + 3 ≤ ζ (s + 1))
    (hzero : ∀ s, 1 ≤ s → s < K → ∑ u ∈ range K, β u * a (ζ s) u = 0) :
    ∀ s < K, ∀ i, ζ s + 1 ≤ i → i ≤ ζ K → ∀ σ, IsAM K a β i σ → s ≤ σ := by
  intro s
  induction s with
  | zero => intros; exact Nat.zero_le _
  | succ s ih =>
    intro hs i hi hiK σ hσ
    have h1 := hζ s (by omega)
    have h2 := zeta_le hζ (s := s + 1) hs.le
    obtain ⟨σ0, h0⟩ := argmax_exists (K := K) (a := a) (β := β) (by omega) (ζ s + 1)
    have h3 := ih (by omega) (ζ s + 1) le_rfl (by omega) σ0 h0
    have h4 := jump hq hpos hord hβ (z := ζ (s + 1)) (by omega) (by omega) hiK
      (hzero (s + 1) (by omega) hs) h0 hσ
    omega

/-- Counting zeros to the right: an argmax at a point `< ζ (s + 1)` is `≤ s`. -/
theorem upper (hq : 3 < q) {ζ : ℕ → ℕ} (hpos : ∀ i ≤ ζ K, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ ζ K → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    (hβ : ∃ t < K, β t ≠ 0) (hζ : ∀ s < K, ζ s + 3 ≤ ζ (s + 1))
    (hzero : ∀ s, 1 ≤ s → s < K → ∑ u ∈ range K, β u * a (ζ s) u = 0) :
    ∀ n s, s < K → K ≤ s + n + 1 → ∀ i, i + 1 ≤ ζ (s + 1) → ∀ σ, IsAM K a β i σ → σ ≤ s := by
  intro n
  induction n with
  | zero => intro s _ hK _ _ σ hσ; have := hσ.1; omega
  | succ n ih =>
    intro s hs hK i hi σ hσ
    by_cases h : s + 1 < K
    · have h1 := hζ (s + 1) h
      have h2 := zeta_le hζ (s := s + 1 + 1) (by omega)
      obtain ⟨σ1, hσ1⟩ := argmax_exists (K := K) (a := a) (β := β) (by omega) (ζ (s + 1) + 1)
      have h3 := ih (s + 1) h (by omega) (ζ (s + 1) + 1) (by omega) σ1 hσ1
      have h4 := jump hq hpos hord hβ (z := ζ (s + 1)) (by omega) (by omega) (by omega)
        (hzero (s + 1) (by omega) h) hσ hσ1
      omega
    · have := hσ.1; omega

end PLines

open PLines in
/-- **Pór's `p`-lines lemma.** In the `t`-th gap between the zeros of `Δ = ∑ β u * a · u`, at
distance `≥ 2` from its ends, the `t`-th term dominates. -/
theorem plines {q : ℝ} (hq : 3 < q) {K : ℕ} {a : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {ζ : ℕ → ℕ}
    (hpos : ∀ i ≤ ζ K, ∀ t < K, 0 < a i t)
    (hord : ∀ i j, i < j → j ≤ ζ K → ∀ t, t + 1 < K →
      q * (a i (t + 1) * a j t) < a j (t + 1) * a i t)
    (hβ : ∃ t < K, β t ≠ 0)
    (hζ : ∀ s < K, ζ s + 3 ≤ ζ (s + 1))
    (hzero : ∀ s, 1 ≤ s → s < K → ∑ u ∈ range K, β u * a (ζ s) u = 0)
    {t i : ℕ} (ht : t < K) (hi1 : ζ t + 2 ≤ i) (hi2 : i + 2 ≤ ζ (t + 1)) :
    β t ≠ 0 ∧
      |∑ u ∈ range K, β u * a i u - β t * a i t| ≤ 2 / (q - 1) * |β t * a i t| := by
  have hK : ζ (t + 1) ≤ ζ K := zeta_le hζ ht
  obtain ⟨σ1, h1⟩ := argmax_exists (K := K) (a := a) (β := β) (by omega) (i - 1)
  obtain ⟨σ2, h2⟩ := argmax_exists (K := K) (a := a) (β := β) (by omega) (i + 1)
  have l1 := lower hq hpos hord hβ hζ hzero t ht (i - 1) (by omega) (by omega) σ1 h1
  have l2 := upper hq hpos hord hβ hζ hzero (K - t - 1) t ht (by omega) (i + 1) (by omega) σ2 h2
  have l3 := argmax_mono (by linarith) hpos hord hβ (by omega) (by omega) h1 h2
  rw [show σ1 = t by omega] at h1
  rw [show σ2 = t by omega] at h2
  refine ⟨argmax_ne hpos hβ (by omega) h1, ?_⟩
  rw [abs_mul (β t), abs_of_pos (hpos i (by omega) t ht)]
  exact dominate (by linarith) hpos hord (by omega) (by omega) (by omega) h1 h2

end AdmissiblePrescribable
