module

public import SignRank.Defs
public import TopComb.Rips.Hamming
public import TopComb.Combinatorics.BinomialTail

@[expose] public section

/-!
# The Vietoris–Rips complexes of the Hamming cube

Section 4 of arXiv:2604.01510, the topological ingredients of the lower bound for Gap Hamming
Distance:

* `vr n k` (Definition 19): `VR(Q_n, k)`, the simplicial complex on `{0, 1}ⁿ` (here
  `Fin n → Bool`) whose faces are the nonempty sets of Hamming diameter at most `k`, from the
  library (`TopComb.HammingVR.vr`). For `k < n` it is the library's flag complex
  `HammingVR.complex n k hk` (`vr_eq`), with the free involution `vrAction` induced by the
  complement `x ↦ x̄`. For `n ≤ k` it is a full simplex (`connGE_vr_of_le`).
* `lemma_18` (Lemma 18): the `r`-skeleton of the cube `[0, 1]ⁿ` is `(r - 1)`-connected
  (`lemma_18_cube` for `[-1, 1]ⁿ`), from the library.
* `theorem_21` (Theorem 21, Bendersky–Grbić): `VR(Q_n, k)` is `(⌈α_{n,k}⌉ - 2)`-connected, where
  `α_{n,k} = 2^{n-1} / ∑_{k < i ≤ n} C(n, i)`; `theorem_21_of_le` is the printed form. From the
  library for `k < n`; for `n ≤ k` the complex is a simplex.
* `claim_23` (Claim 23): if `t ≥ 2` and `k > t/2 + 2√(t log t)`, then `VR(Q_{t'}, k)` is
  `(t - 1)`-connected for every `t' ≤ t`. The arithmetic is `lt_alpha`: under these hypotheses
  `t < 2^m / (2 ∑_{k < i ≤ m} C(m, i))` for `k < m ≤ t`, by the Chernoff bound
  `TopComb.sum_choose_Ioc_le`.
-/

noncomputable section
open Finset Real

namespace SignRank
open TopComb TopComb.Polytope TopComb.Polytope.CubeFace

variable {n k : ℕ}

/-! ### Definition 19 -/

/-- **Definition 19** of arXiv:2604.01510: the Vietoris–Rips complex `VR(Q_n, k)` on
`{0, 1}ⁿ = Fin n → Bool`, whose faces are the nonempty sets of words at pairwise Hamming distance
at most `k` (the library's `HammingVR.vr`). -/
abbrev vr (n k : ℕ) : AbstractSimplicialComplex (Fin n → Bool) := HammingVR.vr n k

theorem mem_vr {s : Finset (Fin n → Bool)} :
    s ∈ vr n k ↔ s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, hammingDist x y ≤ k := Iff.rfl

/-- For `k < n`, `vr n k` is the library's flag complex `HammingVR.complex n k hk`. -/
theorem vr_eq (hk : k < n) : vr n k = HammingVR.complex n k hk := rfl

/-- The involution of `|VR(Q_n, k)|` induced by the complement `x ↦ x̄`, free for `k < n`. -/
abbrev vrAction (hk : k < n) : C((vr n k).Realization, (vr n k).Realization) :=
  HammingVR.action n k hk

theorem vrAction_involutive (hk : k < n) : Function.Involutive (vrAction hk) :=
  HammingVR.action_involutive hk

/-- For `n ≤ k` every set of words has diameter at most `k`, so `VR(Q_n, k)` is a simplex and its
realization is `m`-connected for every `m`. -/
theorem connGE_vr_of_le (h : n ≤ k) (m : ℤ) : ConnGE (vr n k).Realization m :=
  HammingVR.connGE_vr_of_le h m

/-! ### Lemma 18 -/

/-- **Lemma 18** of arXiv:2604.01510: the `r`-skeleton of the cube `[0, 1]ⁿ` is
`(r - 1)`-connected. -/
theorem lemma_18 (n r : ℕ) : ConnGE (skeleton (Set.Icc (0 : Fin n → ℝ) 1) r) ((r : ℤ) - 1) :=
  connGE_skeleton_Icc n r

/-- **Lemma 18** of arXiv:2604.01510 for the cube `[-1, 1]ⁿ` with the antipodal involution, the
form used in the proofs of Theorem 17 and Lemma 5. -/
theorem lemma_18_cube (n r : ℕ) : ConnGE (skeleton (cube n) r) ((r : ℤ) - 1) :=
  connGE_skeleton_cube n r

/-! ### Theorem 21 -/

/-- **Theorem 21** of arXiv:2604.01510 (Bendersky–Grbić, Theorem 2.3 of arXiv:2311.06407):
`VR(Q_n, k)` is `(⌈α_{n,k}⌉ - 2)`-connected, where `α_{n,k} = 2^{n-1} / ∑_{k < i ≤ n} C(n, i)`.
For `n ≤ k` the sum is empty and the complex is a simplex. -/
theorem theorem_21 (n k : ℕ) :
    ConnGE (vr n k).Realization
      (⌈(2 ^ (n - 1) : ℝ) / ∑ i ∈ Ioc k n, (n.choose i : ℝ)⌉ - 2) := by
  rcases lt_or_ge k n with hk | hk
  · exact HammingVR.connGE_realization hk
  · exact connGE_vr_of_le hk _

/-- **Theorem 21** of arXiv:2604.01510, as printed: `VR(Q_n, k)` is `m`-connected for every
integer `m ≤ α_{n,k} - 2`. -/
theorem theorem_21_of_le (n k : ℕ) {m : ℤ}
    (hm : (m : ℝ) ≤ (2 ^ (n - 1) : ℝ) / ∑ i ∈ Ioc k n, (n.choose i : ℝ) - 2) :
    ConnGE (vr n k).Realization m := by
  rcases lt_or_ge k n with hk | hk
  · exact HammingVR.connGE_realization_of_le hk hm
  · exact connGE_vr_of_le hk _

/-! ### Claim 23 -/

/-- The arithmetic of Claim 23: if `t ≥ 2`, `k > t/2 + 2√(t log t)` and `k < m ≤ t`, then
`t < 2^m / (2 ∑_{k < i ≤ m} C(m, i))`. By the Chernoff bound the sum is at most
`2^m exp(-(2k + 2 - m)² / (2m)) < 2^m t^{-8}`. -/
theorem lt_alpha {t m : ℕ} (ht : 2 ≤ t) (hkt : (t : ℝ) / 2 + 2 * √(t * log t) < k)
    (hkm : k < m) (hmt : m ≤ t) :
    (t : ℝ) < 2 ^ m / (2 * ∑ i ∈ Ioc k m, (m.choose i : ℝ)) := by
  set Δ := ∑ i ∈ Ioc k m, (m.choose i : ℝ) with hΔ
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by simp)
    (single_le_sum (fun i _ => Nat.cast_nonneg _) (mem_Ioc.2 ⟨hkm, le_rfl⟩) :
      (m.choose m : ℝ) ≤ Δ)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmt' : (m : ℝ) ≤ t := by exact_mod_cast hmt
  have hsq : 0 ≤ √(t * log t) := sqrt_nonneg _
  have hlog : 0 ≤ log t := log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  -- the Chernoff bound
  have hch := sum_choose_Ioc_le k m (by linarith)
  set a : ℝ := (k + 1 : ℝ) - m / 2 with ha
  have hb : 2 * √(t * log t) < a := by linarith
  have ha2 : 4 * (t * log t) < a ^ 2 := by
    have h1 : (2 * √(t * log t)) ^ 2 = 4 * (t * log t) := by
      rw [mul_pow, sq_sqrt (by positivity)]; norm_num
    rw [← h1]
    exact pow_lt_pow_left₀ hb (by positivity) two_ne_zero
  have hexp : 8 * log t < 2 * a ^ 2 / m := by
    rw [lt_div_iff₀ hm0]
    have : 8 * log t * m ≤ 8 * log t * t := mul_le_mul_of_nonneg_left hmt' (by positivity)
    nlinarith
  have hE : exp (-2 * a ^ 2 / m) < ((t : ℝ) ^ 8)⁻¹ := by
    have h8 : (t : ℝ) ^ 8 = exp (8 * log t) := by
      rw [show (8 : ℝ) * log t = ((8 : ℕ) : ℝ) * log t by norm_num, exp_nat_mul, exp_log ht0]
    rw [h8, ← exp_neg, exp_lt_exp, neg_mul, neg_div]
    exact neg_lt_neg hexp
  have hΔlt : Δ < 2 ^ m * ((t : ℝ) ^ 8)⁻¹ :=
    lt_of_le_of_lt hch (mul_lt_mul_of_pos_left hE (by positivity))
  rw [lt_div_iff₀ (by positivity)]
  have ht7 : (2 : ℝ) ≤ t ^ 7 := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    calc (2 : ℝ) ≤ t := this
      _ = t * 1 := (mul_one _).symm
      _ ≤ t * t ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) ht0.le
      _ = t ^ 7 := by ring
  have key : (t : ℝ) * (2 * (2 ^ m * ((t : ℝ) ^ 8)⁻¹)) ≤ 2 ^ m := by
    have e : (t : ℝ) * (2 * (2 ^ m * ((t : ℝ) ^ 8)⁻¹)) = 2 ^ m * (2 / t ^ 7) := by
      field_simp
    rw [e]
    calc (2 : ℝ) ^ m * (2 / t ^ 7) ≤ 2 ^ m * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 ht7) (by positivity)
      _ = 2 ^ m := mul_one _
  calc (t : ℝ) * (2 * Δ) < t * (2 * (2 ^ m * ((t : ℝ) ^ 8)⁻¹)) :=
        mul_lt_mul_of_pos_left (by linarith) ht0
    _ ≤ 2 ^ m := key

/-- The integer form of `lt_alpha`: `t - 1 ≤ ⌈2^m / (2Δ)⌉ - 2`. -/
theorem sub_one_le_ceil {t m : ℕ} (ht : 2 ≤ t) (hkt : (t : ℝ) / 2 + 2 * √(t * log t) < k)
    (hkm : k < m) (hmt : m ≤ t) :
    (t : ℤ) - 1 ≤ ⌈(2 ^ m : ℝ) / (2 * ∑ i ∈ Ioc k m, (m.choose i : ℝ))⌉ - 2 := by
  have := Int.lt_ceil.2 (lt_alpha ht hkt hkm hmt)
  omega

/-- **Claim 23** of arXiv:2604.01510: let `k ≥ 5` and `t ≥ 2` with `k > t/2 + 2√(t log t)`. Then
for every `t' ≤ t`, `VR(Q_{t'}, k)` is `(t - 1)`-connected. -/
theorem claim_23 {t t' : ℕ} (hk : 5 ≤ k) (ht : 2 ≤ t)
    (hkt : (t : ℝ) / 2 + 2 * √(t * log t) < k) (ht' : t' ≤ t) :
    ConnGE (vr t' k).Realization ((t : ℤ) - 1) := by
  rcases le_or_gt t' k with h | h
  · exact connGE_vr_of_le h _
  · refine (theorem_21 t' k).mono ?_
    have hα : (2 ^ (t' - 1) : ℝ) / ∑ i ∈ Ioc k t', (t'.choose i : ℝ) =
        (2 ^ t' : ℝ) / (2 * ∑ i ∈ Ioc k t', (t'.choose i : ℝ)) := by
      obtain ⟨m, rfl⟩ : ∃ m, t' = m + 1 := ⟨t' - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, mul_comm (2 : ℝ) _, mul_div_mul_right _ _ two_ne_zero]
    rw [hα]
    exact sub_one_le_ceil ht hkt h ht'

end SignRank
