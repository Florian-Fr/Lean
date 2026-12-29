module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TopComb.Probability.BernoulliSamples

/-!
# The deletion method for uniform hypergraphs

A hypergraph with vertex set `V` and edge set `E`, all of whose edges have `r ≥ 1` elements, has an
independent set with at least `p |V| - p ^ r |E|` elements, for every `p ∈ [0, 1]`: choose each
vertex with probability `p` and delete one vertex of each edge that remains.

* `TopComb.exists_independent_card_ge`: this bound;
* `TopComb.exists_independent_card_ge_pow`: if there are `q ^ n` vertices and at most `(q K) ^ n`
  edges, `K ≥ 1`, and `r ≥ 3`, then some independent set has at least
  `(q / K ^ {1 / (r - 1)}) ^ n / 4` elements.
-/

@[expose] public section

open Finset

namespace TopComb

variable {α : Type*} [DecidableEq α]

/-- **The deletion method.** A hypergraph with vertex set `V` and edges of size `r ≥ 1` has an
independent set with at least `p |V| - p ^ r |E|` elements, for every `p ∈ [0, 1]`. -/
theorem exists_independent_card_ge {V : Finset α} {E : Finset (Finset α)} {r : ℕ} (hr : 1 ≤ r)
    (hE : ∀ e ∈ E, e ⊆ V ∧ #e = r) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ S ⊆ V, (∀ e ∈ E, ¬ e ⊆ S) ∧ p * #V - p ^ r * #E ≤ #S := by
  obtain ⟨T, hTV, hT⟩ := FiniteSample.exists_bernoulliMean_le hp hp1 V
    fun S => (#S : ℝ) + (-1) * (#{e ∈ E | e ⊆ S} : ℝ)
  have h1 : ∑ e ∈ E, FiniteSample.bernoulliProb p V (fun S => e ⊆ S) = p ^ r * #E := by
    rw [sum_congr rfl fun e he => by
      rw [FiniteSample.bernoulliProb_subset (hE e he).1, (hE e he).2],
      sum_const, nsmul_eq_mul, mul_comm]
  have h2 : FiniteSample.bernoulliMean p V (fun S => (#S : ℝ)) = p * #V := by
    have h3 := FiniteSample.bernoulliMean_card_filter p V V fun S v => {v} ⊆ S
    rw [sum_congr rfl fun v hv => by
      rw [FiniteSample.bernoulliProb_subset (singleton_subset_iff.2 hv), card_singleton, pow_one],
      sum_const, nsmul_eq_mul, mul_comm] at h3
    rw [← h3]
    refine FiniteSample.bernoulliMean_congr fun S hS => ?_
    simp only [singleton_subset_iff, filter_mem_eq_inter, inter_eq_right.2 hS]
  rw [FiniteSample.bernoulliMean_add, FiniteSample.bernoulliMean_const_mul,
    FiniteSample.bernoulliMean_card_filter, h1, h2] at hT
  have hne : ∀ e ∈ E, e.Nonempty := fun e he => card_pos.1 ((hE e he).2 ▸ hr)
  rcases E.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact ⟨V, Subset.rfl, by simp, by simpa using mul_le_of_le_one_left (Nat.cast_nonneg #V) hp1⟩
  have : Nonempty α := ⟨(hne e₀ he₀).choose⟩
  choose! v hv using hne
  refine ⟨T \ ({e ∈ E | e ⊆ T}.image v), sdiff_subset.trans hTV, fun e he heT => ?_, ?_⟩
  · refine (mem_sdiff.1 (heT (hv e he))).2 (mem_image_of_mem v (mem_filter.2 ⟨he, ?_⟩))
    exact heT.trans sdiff_subset
  · have h3 : #T ≤ #(T \ ({e ∈ E | e ⊆ T}.image v)) + #{e ∈ E | e ⊆ T} :=
      (card_le_card_sdiff_add_card (t := {e ∈ E | e ⊆ T}.image v)).trans
        (Nat.add_le_add_left card_image_le _)
    have h4 : (#T : ℝ) ≤ #(T \ ({e ∈ E | e ⊆ T}.image v)) + #{e ∈ E | e ⊆ T} := by exact_mod_cast h3
    linarith

/-- **The deletion method for exponential bounds.** If a hypergraph has `q ^ n` vertices and at most
`(q K) ^ n` edges, all of size `r ≥ 3`, where `K ≥ 1`, then it has an independent set with at least
`(q / K ^ {1 / (r - 1)}) ^ n / 4` elements. -/
theorem exists_independent_card_ge_pow {V : Finset α} {E : Finset (Finset α)} {r n : ℕ}
    (hr : 3 ≤ r) (hE : ∀ e ∈ E, e ⊆ V ∧ #e = r) {q K : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hV : (#V : ℝ) = q ^ n) (hEc : (#E : ℝ) ≤ (q * K) ^ n) :
    ∃ S ⊆ V, (∀ e ∈ E, ¬ e ⊆ S) ∧
      1 / 4 * (q / K ^ (1 / ((r : ℝ) - 1))) ^ n ≤ #S := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hK0 : 0 < K := by linarith
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = m by push_cast; ring]
  set a := K ^ (1 / (m : ℝ)) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hK (by positivity)
  have ha0 : 0 < a := by linarith
  have ham : a ^ m = K := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le, one_div_mul_cancel hm, Real.rpow_one]
  set b := (a ^ n)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha1)
  have hbm : b ^ m * K ^ n = 1 := by
    rw [hb, inv_pow, ← pow_mul, mul_comm n, pow_mul, ham]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨S, hS, h1, h2⟩ := exists_independent_card_ge (by omega) hE (p := b / 2) (by positivity)
    (by linarith)
  refine ⟨S, hS, h1, le_trans ?_ h2⟩
  have h3 : (b / 2) ^ (m + 1) * #E ≤ (b / 2) ^ (m + 1) * (q * K) ^ n :=
    mul_le_mul_of_nonneg_left hEc (by positivity)
  have h4 : (b / 2) ^ (m + 1) * (q * K) ^ n = (1 / 2) ^ (m + 1) * (b * q ^ n) := by
    rw [mul_pow, div_pow, div_pow, one_pow, pow_succ b]
    linear_combination (b * q ^ n / 2 ^ (m + 1)) * hbm
  have h5 : ((1 : ℝ) / 2) ^ (m + 1) ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ m + 1)).trans (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ b * q ^ n)
  rw [hV, div_pow, div_eq_mul_inv (q ^ n)]
  linarith

end TopComb
