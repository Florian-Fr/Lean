module

public import FairDivisionKKM.Necklace.Binary

/-!
# Binary splittings for at most two kinds of beads

The summary after Example 2.10 of arXiv:1701.04955 states that binary necklace splittings exist
for every number `k` of thieves and `q ≤ 2` kinds of beads (`binary_splitting_of_le_two`). For
`q = 2` this is Theorem 2.7. For `q = 1` the necklace is cut into `k` equal pieces, given to the
thieves along a path in the hypercube of binary strings of length `⌈log₂ k⌉` that visits `k`
distinct strings, consecutive strings differing in one bit (the start of the reflected Gray code,
`exists_grayPath`). For `q = 0` the necklace is empty.
-/

@[expose] public section

noncomputable section

open Finset

namespace FairDivisionKKM

/-- A path of `k ≤ 2^t` distinct binary strings of length `t` in which consecutive strings differ
in one bit (the reflected Gray code). -/
theorem exists_grayPath : ∀ t k : ℕ, k ≤ 2 ^ t → ∃ σ : ℕ → Fin t → Bool,
    Set.InjOn σ (Set.Iio k) ∧ ∀ i, i + 1 < k → hammingDist (σ i) (σ (i + 1)) = 1 := by
  intro t
  induction t with
  | zero =>
    intro k hk
    refine ⟨fun _ _ ↦ false, fun a ha b hb _ ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [Set.mem_Iio] at ha hb
      simp at hk
      omega
    · simp at hk
      omega
  | succ t ih =>
    intro k hk
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    obtain ⟨σa, hσa, hσa'⟩ := ih (2 ^ t) le_rfl
    obtain ⟨σb, hσb, hσb'⟩ := ih (k - 2 ^ t) (by omega)
    have hpos : 0 < 2 ^ t := pow_pos (by norm_num) t
    set z : Fin t → Bool := fun r ↦ xor (σb 0 r) (σa (2 ^ t - 1) r) with hz
    set σ : ℕ → Fin (t + 1) → Bool := fun i ↦
      if i < 2 ^ t then Fin.cons false (σa i)
      else Fin.cons true (fun r ↦ xor (σb (i - 2 ^ t) r) (z r))
      with hσ
    refine ⟨σ, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Set.mem_Iio] at ha hb
      have h := congrFun hab
      simp only [hσ] at h
      by_cases ha' : a < 2 ^ t <;> by_cases hb' : b < 2 ^ t <;> simp only [ha', hb', ite_true,
        ite_false] at h
      · exact hσa (Set.mem_Iio.mpr ha') (Set.mem_Iio.mpr hb')
          (funext fun r ↦ by simpa using h r.succ)
      · simpa using h 0
      · simpa using h 0
      · have : σb (a - 2 ^ t) = σb (b - 2 ^ t) := by
          funext r
          have h' := h r.succ
          simp only [Fin.cons_succ] at h'
          cases h1 : σb (a - 2 ^ t) r <;> cases h2 : σb (b - 2 ^ t) r <;> cases z r <;> simp_all
        have := hσb (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) this
        omega
    · intro i hi
      by_cases h1 : i + 1 < 2 ^ t
      · simp only [hσ, h1, (show i < 2 ^ t by omega), ite_true, hammingDist_cons]
        simpa using hσa' i h1
      · by_cases h2 : i < 2 ^ t
        · have hi' : i = 2 ^ t - 1 := by omega
          simp only [hσ, h2, h1, ite_true, ite_false, hammingDist_cons]
          have : (fun r ↦ xor (σb (i + 1 - 2 ^ t) r) (z r)) = σa i := by
            funext r
            rw [show i + 1 - 2 ^ t = 0 by omega, hi']
            simp only [hz]
            cases σb 0 r <;> cases σa (2 ^ t - 1) r <;> rfl
          rw [this]
          simp
        · simp only [hσ, h1, h2, ite_false, hammingDist_cons, hammingDist_xor]
          rw [show i + 1 - 2 ^ t = i - 2 ^ t + 1 by omega]
          simpa using hσb' (i - 2 ^ t) (by omega)

theorem card_filter_val_lt (N x : ℕ) : #{m : Fin N | (m : ℕ) < x} = min x N := by
  have : (univ.filter fun m : Fin N ↦ (m : ℕ) < x).map Fin.valEmbedding = range (min x N) := by
    ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact lt_min hm m.isLt
    · intro h
      exact ⟨⟨n, lt_of_lt_of_le h (min_le_right _ _)⟩, lt_of_lt_of_le h (min_le_left _ _), rfl⟩
  rw [← card_range (min x N), ← this, card_map]

/-- Binary splittings for one kind of beads: `k` equal pieces along a Gray code. -/
theorem binary_splitting_one_type {N k : ℕ} (hk : 1 ≤ k) (b : Fin N → Fin 1)
    (hb : ∀ i, k ∣ beadCount b i) : ∃ c : Fin ((k - 1) * 1 + 2) → ℕ,
      ∃ T : Fin ((k - 1) * 1 + 1) → Fin k, IsSplitting b c T ∧ IsBinary c T := by
  have hcount : beadCount b 0 = N := by
    unfold beadCount
    rw [filter_true_of_mem (fun m _ ↦ Subsingleton.elim _ _)]
    simp
  obtain ⟨a, ha⟩ := hb 0
  rw [hcount] at ha
  have hbelow : ∀ i x, beadsBelow b i x = min x N := by
    intro i x
    unfold beadsBelow
    rw [← card_filter_val_lt]
    congr 1
    ext m
    simp [Subsingleton.elim (b m) i]
  obtain ⟨σ, hσinj, hσ⟩ := exists_grayPath (Nat.clog 2 k) k (Nat.le_pow_clog one_lt_two k)
  have hcut : IsBeadCutSeq N (fun i : Fin ((k - 1) * 1 + 2) ↦ (i : ℕ) * a) := by
    refine ⟨fun i j hij ↦ Nat.mul_le_mul_right _ (Fin.le_def.mp hij), by simp, ?_⟩
    simp only [Fin.val_last]
    rw [ha]
    have : (k - 1) * 1 + 1 = k := by omega
    rw [this, mul_comm]
  refine ⟨fun i ↦ (i : ℕ) * a, fun p ↦ ⟨p, by have := p.isLt; omega⟩, ⟨hcut, ?_⟩,
    fun j ↦ σ j, ?_, ?_⟩
  · intro i j j'
    have hshare : ∀ j : Fin k, beadShare b (fun i : Fin ((k - 1) * 1 + 2) ↦ (i : ℕ) * a)
        (fun p ↦ ⟨p, by have := p.isLt; omega⟩) j i = a := by
      intro j
      rw [beadShare_eq_sum hcut.1]
      have hfilt : (univ.filter fun p : Fin ((k - 1) * 1 + 1) ↦
          (⟨p, by have := p.isLt; omega⟩ : Fin k) = j) = {⟨j, by have := j.isLt; omega⟩} := by
        ext p
        simp [Fin.ext_iff]
      rw [hfilt, sum_singleton]
      simp only [Fin.succ_mk, Fin.castSucc_mk, hbelow]
      have h1 : ((j : ℕ) + 1) * a ≤ N := by
        rw [ha, mul_comm k a, mul_comm _ a]
        exact Nat.mul_le_mul_left a (Nat.succ_le_of_lt j.isLt)
      rw [min_eq_left h1, min_eq_left (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) h1)]
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [hshare, hshare]
  · intro j j' h
    exact Fin.ext (hσinj (Set.mem_Iio.mpr j.isLt) (Set.mem_Iio.mpr j'.isLt) h)
  · intro i _ _ _
    simp only [Fin.val_castSucc, Fin.val_succ]
    exact hσ i (by have := i.isLt; omega)

/-- **Summary after Example 2.10** of arXiv:1701.04955, for at most two kinds of beads: a necklace
with `q ≤ 2` kinds of beads, whose number of beads of each kind is divisible by the number
`k ≥ 1` of thieves, has a binary `k`-splitting of size `(k - 1) q`. -/
theorem binary_splitting_of_le_two {N q k : ℕ} (hq : q ≤ 2) (hk : 1 ≤ k) (b : Fin N → Fin q)
    (hb : ∀ i, k ∣ beadCount b i) : ∃ c : Fin ((k - 1) * q + 2) → ℕ,
      ∃ T : Fin ((k - 1) * q + 1) → Fin k, IsSplitting b c T ∧ IsBinary c T := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · have hN : N = 0 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exact h
      · exact (b ⟨0, h⟩).elim0
    subst hN
    obtain ⟨σ, hσinj, -⟩ := exists_grayPath (Nat.clog 2 k) k (Nat.le_pow_clog one_lt_two k)
    refine ⟨fun _ ↦ 0, fun _ ↦ ⟨0, hk⟩, ⟨⟨fun _ _ _ ↦ le_rfl, rfl, rfl⟩, fun i ↦ i.elim0⟩,
      fun j ↦ σ j, fun j j' h ↦ Fin.ext (hσinj (Set.mem_Iio.mpr j.isLt)
        (Set.mem_Iio.mpr j'.isLt) h), fun i ↦ ?_⟩
    simp only [mul_zero] at i
    exact i.elim0
  · exact binary_splitting_one_type hk b hb
  · rw [show (k - 1) * 2 = 2 * (k - 1) by ring]
    exact theorem_2_7 hk b hb

end FairDivisionKKM
