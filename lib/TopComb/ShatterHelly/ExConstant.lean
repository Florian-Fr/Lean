module

public import TopComb.ShatterHelly.ExFamily
public import TopComb.ShatterHelly.ExLimit
public import TopComb.ShatterHelly.ExPlane

/-!
# The constant in the fractional Helly theorem is optimal up to a factor depending on `d`

Suppose that for some `c` the families `A` of `n ≥ d + 1` subsets of `ℝ^d` with `b_q(S) ≤ B` for
all `S ≠ ∅` and `|S| + q ≤ d` satisfy: if at least `α n.choose (d + 1)` of the `(d + 1)`-element
subfamilies intersect, `0 < α ≤ 1`, then some `c α n` members intersect. Then
`c ≤ 2 e² / (d B) < 15 / (d B)`. It suffices that this holds for all families with at least `n₀`
members, for some `n₀`. The Betti numbers are taken over an arbitrary field `F`.

The proof uses the families of `TopComb.ShatterHelly.ExFamily`: `2 m` copies of each of `|Λ|`
cylinders `ℝ^(d-1) × L ℓ` over pairwise intersecting sets `L ℓ ⊆ ℝ` of at most `B` numbers, and
`(d - 1) m |Λ|` hyperplanes in general position, and lets `m → ∞`.

## Main results

* `TopComb.ShatterHelly.mul_le_of_design`: `c |Λ| d ≤ e² D` for every such design.
* `TopComb.ShatterHelly.le_of_hasFractionalHellyConst_euclidean`: **the bound
  `c ≤ 2 e² / (d B) < 15 / (d B)`**.
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace TopComb.ShatterHelly

/-- **The bound from a design.** If the families of subsets of `ℝ^(k+1)` with `b_q(S) ≤ B` for
`|S| + q ≤ k + 1` with at least `n₀` members have the fractional Helly property with constant `c`,
and `L ℓ`, `ℓ ∈ Λ`, are pairwise intersecting sets of at most `B` real numbers such that every real
number lies in at most `D` of them, then `c |Λ| (k + 1) ≤ e² D`. -/
theorem mul_le_of_design (F : Type) [Field F] {k B D n₀ : ℕ} {c : ℝ}
    (hFH : HasFractionalHellyConst (X := EuclideanSpace ℝ (Fin (k + 1)))
      (fun _ A => LowBettiLE F A (k + 1) B) (k + 1) n₀ c)
    (hB : 1 ≤ B) {Λ : Type} [Fintype Λ] [Nonempty Λ] (L : Λ → Finset ℝ)
    (hL : ∀ l, (L l).card ≤ B) (hint : ∀ l l', ∃ v, v ∈ L l ∧ v ∈ L l')
    (hD : ∀ v : ℝ, (univ.filter fun l => v ∈ L l).card ≤ D) :
    c * Fintype.card Λ * (k + 1) ≤ Real.exp 2 * D := by
  set Q := Fintype.card Λ
  have hQ1 : 1 ≤ Q := Fintype.card_pos
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hQ1
  -- the inequality for every large `m`, divided by `m^(k+3)`
  let f : ℕ → ℝ := fun m => c * (((2 * m * Q).choose 2 : ℕ) / (m : ℝ) ^ 2) *
    (((k * m * Q).choose k : ℕ) / (m : ℝ) ^ k) * (((k + 2) * m * Q : ℕ) / (m : ℝ))
  let g : ℕ → ℝ := fun m => (((k + 1 + 2 * m * D : ℕ) : ℝ) / m) *
    ((((k + 2) * m * Q).choose (k + 2) : ℕ) / (m : ℝ) ^ (k + 2))
  have hfg : ∀ᶠ m in atTop, f m ≤ g m := by
    filter_upwards [eventually_ge_atTop (max 1 n₀)] with m hm
    have hm1 : 1 ≤ m := le_of_max_le_left hm
    have hmn : n₀ ≤ (k + 2) * m * Q :=
      (le_of_max_le_right hm).trans (Nat.le_mul_of_pos_right _ hQ1 |>.trans' (by nlinarith))
    have h := le_of_hasFractionalHellyConst (L := L) F hFH hB hL hint hD hm1 hmn
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hpow : (0 : ℝ) < (m : ℝ) ^ (k + 3) := pow_pos hmpos _
    have hf : f m = (c * (((2 * m * Q).choose 2 * (k * m * Q).choose k : ℕ) : ℝ) *
        ((k + 2) * m * Q : ℕ)) / (m : ℝ) ^ (k + 3) := by
      simp only [f]
      push_cast
      field_simp
      ring
    have hg : g m = (((k + 1 + 2 * m * D : ℕ) : ℝ) *
        (((k + 2) * m * Q).choose (k + 2) : ℕ)) / (m : ℝ) ^ (k + 3) := by
      simp only [g]
      field_simp
      ring
    rw [hf, hg]
    exact div_le_div_of_nonneg_right h hpow.le
  -- the limits
  have hc2 : Tendsto (fun m : ℕ => (((2 * m * Q).choose 2 : ℕ) : ℝ) / (m : ℝ) ^ 2) atTop
      (𝓝 (((2 * Q : ℕ) : ℝ) ^ 2 / (2 : ℕ).factorial)) :=
    (tendsto_choose_mul_div_pow (2 * Q) 2).congr fun m => by
      rw [show 2 * Q * m = 2 * m * Q by ring]
  have hck : Tendsto (fun m : ℕ => (((k * m * Q).choose k : ℕ) : ℝ) / (m : ℝ) ^ k) atTop
      (𝓝 (((k * Q : ℕ) : ℝ) ^ k / k.factorial)) :=
    (tendsto_choose_mul_div_pow (k * Q) k).congr fun m => by
      rw [show k * Q * m = k * m * Q by ring]
  have hcn : Tendsto (fun m : ℕ => ((((k + 2) * m * Q).choose (k + 2) : ℕ) : ℝ) /
      (m : ℝ) ^ (k + 2)) atTop (𝓝 ((((k + 2) * Q : ℕ) : ℝ) ^ (k + 2) / (k + 2).factorial)) :=
    (tendsto_choose_mul_div_pow ((k + 2) * Q) (k + 2)).congr fun m => by
      rw [show (k + 2) * Q * m = (k + 2) * m * Q by ring]
  have hlin : Tendsto (fun m : ℕ => (((k + 2) * m * Q : ℕ) : ℝ) / (m : ℝ)) atTop
      (𝓝 (((k + 2) * Q : ℕ) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
  have hD' : Tendsto (fun m : ℕ => (((k + 1 + 2 * m * D : ℕ) : ℝ)) / (m : ℝ)) atTop
      (𝓝 (2 * D : ℝ)) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 1)).add
      (tendsto_const_nhds (x := (2 * D : ℝ)))
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
  have hf : Tendsto f atTop (𝓝 (c * (((2 * Q : ℕ) : ℝ) ^ 2 / (2 : ℕ).factorial) *
      (((k * Q : ℕ) : ℝ) ^ k / k.factorial) * (((k + 2) * Q : ℕ) : ℝ))) :=
    ((tendsto_const_nhds.mul hc2).mul hck).mul hlin
  have hg : Tendsto g atTop (𝓝 ((2 * D : ℝ) *
      ((((k + 2) * Q : ℕ) : ℝ) ^ (k + 2) / (k + 2).factorial))) := hD'.mul hcn
  have hlim := le_of_tendsto_of_tendsto hf hg hfg
  -- the algebra
  have hfac : ((k + 2).factorial : ℝ) = (k + 2) * (k + 1) * k.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · exact pow_pos (by exact_mod_cast h0) k
  set M : ℝ := 2 * (k + 2) * Q ^ (k + 2) / (k.factorial * (k + 1)) with hM
  have hMpos : 0 < M := by positivity
  have h2 : c * Q * (k + 1) * (k : ℝ) ^ k ≤ D * ((k : ℝ) + 2) ^ k := by
    refine le_of_mul_le_mul_right ?_ hMpos
    have e1 : c * (((2 * Q : ℕ) : ℝ) ^ 2 / (2 : ℕ).factorial) *
        (((k * Q : ℕ) : ℝ) ^ k / k.factorial) * (((k + 2) * Q : ℕ) : ℝ) =
        c * Q * (k + 1) * (k : ℝ) ^ k * M := by
      rw [hM]
      push_cast
      field_simp
      simp only [mul_pow]
      ring
    have e2 : (2 * D : ℝ) * ((((k + 2) * Q : ℕ) : ℝ) ^ (k + 2) / (k + 2).factorial) =
        D * ((k : ℝ) + 2) ^ k * M := by
      rw [hM, hfac]
      push_cast
      field_simp
      simp only [mul_pow]
      ring
    rw [← e1, ← e2]
    exact hlim
  have h3 := add_two_pow_le k
  have h4 : c * Q * (k + 1) * (k : ℝ) ^ k ≤ Real.exp 2 * D * (k : ℝ) ^ k := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  exact le_of_mul_le_mul_right h4 hkk

/-- **Proposition (the constant is optimal up to a factor depending on `d`).** Let `d, B ≥ 1`, let
`F` be a field, and let `c` be such that every family `A` of `n ≥ max (d + 1) n₀` subsets of `ℝ^d`
with `H_q(A_S; F)` of dimension at most `B` for all `S ≠ ∅` and `|S| + q ≤ d` has the following
property: if at least `α n.choose (d + 1)` of the `(d + 1)`-element subfamilies intersect, where
`0 < α ≤ 1`, then some `c α n` members intersect. Then `c ≤ 2 e² / (d B) < 15 / (d B)`. -/
theorem le_of_hasFractionalHellyConst_euclidean (F : Type) [Field F] {d B n₀ : ℕ} (hd : 1 ≤ d)
    (hB : 1 ≤ B) {c : ℝ}
    (hFH : HasFractionalHellyConst (X := EuclideanSpace ℝ (Fin d))
      (fun _ A => LowBettiLE F A d B) d n₀ c) :
    c ≤ 2 * Real.exp 2 / (d * B) ∧ 2 * Real.exp 2 / (d * B) < 15 / (d * B) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hdB : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * B := by positivity
  refine ⟨?_, div_lt_div_of_pos_right two_mul_exp_two_lt hdB⟩
  obtain ⟨Λ, _, _, L, D, hL, hint, hD, hDB⟩ := exists_design B hB
  have h := mul_le_of_design F hFH hB L hL hint hD
  have hQ : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hDB' : (D : ℝ) * B ≤ 2 * Fintype.card Λ := by exact_mod_cast hDB
  rw [le_div_iff₀ hdB]
  push_cast
  have hB' : (0 : ℝ) ≤ B := by positivity
  have h5 : c * Fintype.card Λ * (k + 1) * B ≤ Real.exp 2 * (2 * Fintype.card Λ) := by
    calc c * Fintype.card Λ * (k + 1) * B ≤ Real.exp 2 * D * B :=
          mul_le_mul_of_nonneg_right h hB'
      _ = Real.exp 2 * (D * B) := by ring
      _ ≤ Real.exp 2 * (2 * Fintype.card Λ) :=
          mul_le_mul_of_nonneg_left hDB' (Real.exp_pos 2).le
  have h6 : (c * ((k + 1) * B)) * Fintype.card Λ ≤ (2 * Real.exp 2) * Fintype.card Λ := by
    linarith
  exact le_of_mul_le_mul_right h6 hQ

end TopComb.ShatterHelly
