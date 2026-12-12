module

public import TopComb.MassPartition.MomentCurve.Classify

/-!
# The signed count of the subsets of an interval family

At the zero of the reference map for `ℓ = 1` (arXiv:1509.02959, Section 4) given by a set `S` of
intervals, the local index is a fixed sign times `(-1)^{inv S}`, where `inv S` is the number of
pairs `i < j` with `i ∈ S` and `j ∉ S`. The sum of `(-1)^{inv S}` over the sets of size `k` is
the Gaussian binomial coefficient `[m, k]_q` at `q = -1`, which is `0` for `m` even and `k` odd
and `C(⌊m/2⌋, ⌊k/2⌋)` otherwise (`signedCount_eq`). For `m = 2^s + 1` and `k = 2^{s-1} + 1`,
`s ≥ 2`, it is `C(2^{s-1}, 2^{s-2})` (`signedCount_two_pow_add_one_eq`), which is `≡ 2 mod 4`
(`signedCount_two_pow_add_one`).
-/

@[expose] public section

open Finset

namespace TopComb.MassPartition

variable {m : ℕ}

/-- The number of pairs `i < j` with `i ∈ S` and `j ∉ S`. -/
def invCount (S : Finset (Fin m)) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if i ∈ S ∧ j ∉ S ∧ i < j then 1 else 0

/-- The sum of `(-1)^{inv S}` over the sets `S ⊆ {0, …, m-1}` of size `k`. -/
def signedCount (m k : ℕ) : ℤ :=
  ∑ S ∈ powersetCard k (univ : Finset (Fin m)), (-1) ^ invCount S

/-- The Gaussian binomial coefficient `[m, k]_q` at `q = -1`. -/
def negOneBinom (m k : ℕ) : ℕ :=
  if Even m ∧ Odd k then 0 else (m / 2).choose (k / 2)

theorem invCount_map_succ (T : Finset (Fin m)) : invCount (T.map (Fin.succEmb m)) = invCount T := by
  simp only [invCount, Fin.sum_univ_succ, Finset.mem_map, Fin.coe_succEmb,
    Fin.succ_inj, exists_eq_right, Fin.succ_ne_zero, exists_false, false_and, ite_false,
    Fin.succ_lt_succ_iff, Fin.not_lt_zero, and_false, Finset.sum_const_zero, zero_add]

theorem invCount_insert_zero (T : Finset (Fin m)) :
    invCount (insert 0 (T.map (Fin.succEmb m))) = invCount T + (m - T.card) := by
  have h0 : ∀ j : Fin m, (0 : Fin (m + 1)) < j.succ := fun j => Fin.succ_pos j
  simp only [invCount, Fin.sum_univ_succ, Finset.mem_insert, Finset.mem_map,
    Fin.coe_succEmb, Fin.succ_inj, exists_eq_right, Fin.succ_ne_zero, false_or,
    true_or, not_true_eq_false, and_false, ite_false, zero_add, Fin.succ_lt_succ_iff,
    Fin.not_lt_zero, h0, and_true, true_and]
  rw [add_comm]
  congr 1
  rw [Finset.sum_boole, Nat.cast_id, show m - #T = #Tᶜ by rw [card_compl, Fintype.card_fin]]
  congr 1
  ext j
  simp

theorem signedCount_zero_right (m : ℕ) : signedCount m 0 = 1 := by
  simp [signedCount, invCount]

theorem signedCount_zero_succ (k : ℕ) : signedCount 0 (k + 1) = 0 := by
  rw [signedCount, Finset.powersetCard_eq_empty.mpr (by simp), sum_empty]

/-- The `q`-Pascal recursion at `q = -1`, by the first element. -/
theorem signedCount_succ_succ (m k : ℕ) :
    signedCount (m + 1) (k + 1) =
      signedCount m (k + 1) + (-1) ^ (m - k) * signedCount m k := by
  classical
  have hnot : (0 : Fin (m + 1)) ∉ (univ : Finset (Fin m)).map (Fin.succEmb m) := by simp
  have huniv : (univ : Finset (Fin (m + 1))) =
      insert 0 ((univ : Finset (Fin m)).map (Fin.succEmb m))
    := by rw [Fin.univ_succ, Finset.cons_eq_insert]; rfl
  have hinj : Set.InjOn (insert (0 : Fin (m + 1)))
      ((powersetCard k ((univ : Finset (Fin m)).map (Fin.succEmb m)) :
        Finset (Finset (Fin (m + 1)))) : Set (Finset (Fin (m + 1)))) := by
    intro T₁ h₁ T₂ h₂ h
    rw [mem_coe, mem_powersetCard] at h₁ h₂
    have hn1 : (0 : Fin (m + 1)) ∉ T₁ := fun h0 => hnot (h₁.1 h0)
    have hn2 : (0 : Fin (m + 1)) ∉ T₂ := fun h0 => hnot (h₂.1 h0)
    rw [← erase_insert hn1, ← erase_insert hn2]
    exact congrArg (fun T => erase T 0) h
  have hdisj : Disjoint (powersetCard (k + 1) ((univ : Finset (Fin m)).map (Fin.succEmb m)))
      ((powersetCard k ((univ : Finset (Fin m)).map (Fin.succEmb m))).image (insert 0)) := by
    rw [disjoint_left]
    intro T h₁ h₂
    obtain ⟨T', -, rfl⟩ := mem_image.mp h₂
    exact hnot ((mem_powersetCard.mp h₁).1 (mem_insert_self _ _))
  rw [signedCount, huniv, powersetCard_succ_insert hnot, sum_union hdisj, sum_image hinj,
    powersetCard_map, powersetCard_map, sum_map, sum_map, signedCount, signedCount, mul_sum]
  congr 1
  · refine sum_congr rfl fun T _ => ?_
    rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, invCount_map_succ]
  · refine sum_congr rfl fun T hT => ?_
    rw [mem_powersetCard] at hT
    rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, invCount_insert_zero, pow_add, hT.2,
      mul_comm]

theorem negOneBinom_zero_right (m : ℕ) : negOneBinom m 0 = 1 := by
  simp [negOneBinom]

theorem negOneBinom_zero_succ (k : ℕ) : negOneBinom 0 (k + 1) = 0 := by
  unfold negOneBinom
  split_ifs with h
  · rfl
  · rw [Nat.zero_div, Nat.choose_eq_zero_of_lt]
    rcases Nat.even_or_odd (k + 1) with h' | h'
    · obtain ⟨r, hr⟩ := h'; omega
    · exact absurd ⟨⟨0, rfl⟩, h'⟩ h

theorem negOneBinom_even_even (p q : ℕ) : negOneBinom (2 * p) (2 * q) = p.choose q := by
  have h1 : ¬(Even (2 * p) ∧ Odd (2 * q)) := fun h =>
    Nat.not_odd_iff_even.mpr ⟨q, two_mul q⟩ h.2
  simp only [negOneBinom, h1, ite_false]
  congr 1 <;> omega

theorem negOneBinom_even_odd (p q : ℕ) : negOneBinom (2 * p) (2 * q + 1) = 0 := by
  have h1 : Even (2 * p) ∧ Odd (2 * q + 1) := ⟨⟨p, two_mul p⟩, ⟨q, rfl⟩⟩
  simp only [negOneBinom, h1, and_self, ite_true]

theorem negOneBinom_odd (p k : ℕ) : negOneBinom (2 * p + 1) k = p.choose (k / 2) := by
  have h1 : ¬(Even (2 * p + 1) ∧ Odd k) := fun h =>
    Nat.not_even_iff_odd.mpr ⟨p, rfl⟩ h.1
  simp only [negOneBinom, h1, ite_false]
  congr 1
  omega

theorem negOneBinom_eq_zero_of_lt {m k : ℕ} (h : m < k) : negOneBinom m k = 0 := by
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' m <;> obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [negOneBinom_even_even, Nat.choose_eq_zero_of_lt (by omega)]
  · rw [negOneBinom_even_odd]
  · rw [negOneBinom_odd, Nat.choose_eq_zero_of_lt (by omega)]
  · rw [negOneBinom_odd, Nat.choose_eq_zero_of_lt (by omega)]

/-- The same recursion for `negOneBinom`. -/
theorem negOneBinom_succ_succ (m k : ℕ) :
    (negOneBinom (m + 1) (k + 1) : ℤ) =
      negOneBinom m (k + 1) + (-1) ^ (m - k) * negOneBinom m k := by
  rcases lt_or_ge m k with hlt | hle
  · rw [negOneBinom_eq_zero_of_lt (by omega), negOneBinom_eq_zero_of_lt (by omega),
      negOneBinom_eq_zero_of_lt hlt]
    simp
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' m <;> obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [negOneBinom_odd, negOneBinom_even_odd, negOneBinom_even_even,
      show 2 * p - 2 * q = 2 * (p - q) by omega, pow_mul]
    norm_num
    congr 1; omega
  · rw [negOneBinom_odd, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, negOneBinom_even_even,
      negOneBinom_even_odd]
    simp only [CharP.cast_eq_zero, mul_zero, add_zero]
    congr 2; omega
  · rw [show 2 * p + 1 + 1 = 2 * (p + 1) by ring, negOneBinom_even_odd, negOneBinom_odd,
      negOneBinom_odd, show 2 * p + 1 - 2 * q = 2 * (p - q) + 1 by omega, pow_succ, pow_mul,
      show (2 * q + 1) / 2 = 2 * q / 2 by omega]
    norm_num
  · rw [show 2 * p + 1 + 1 = 2 * (p + 1) by ring, show 2 * q + 1 + 1 = 2 * (q + 1) by ring,
      negOneBinom_even_even, negOneBinom_odd, negOneBinom_odd,
      show 2 * p + 1 - (2 * q + 1) = 2 * (p - q) by omega, pow_mul,
      show 2 * (q + 1) / 2 = q + 1 by omega, show (2 * q + 1) / 2 = q by omega,
      Nat.choose_succ_succ', Nat.cast_add]
    norm_num
    ring

/-- **The signed count is the Gaussian binomial coefficient at `q = -1`.** -/
theorem signedCount_eq (m k : ℕ) : signedCount m k = negOneBinom m k := by
  induction m generalizing k with
  | zero =>
    rcases k with _ | k
    · rw [signedCount_zero_right, negOneBinom_zero_right]; rfl
    · rw [signedCount_zero_succ, negOneBinom_zero_succ]; rfl
  | succ m ih =>
    rcases k with _ | k
    · rw [signedCount_zero_right, negOneBinom_zero_right]; rfl
    · rw [signedCount_succ_succ, negOneBinom_succ_succ, ih, ih]

/-- **The signed count for `m = 2^s + 1`**: for sets of size `(m + 1)/2 = 2^{s-1} + 1`, `s ≥ 2`,
the signed count is `C(2^{s-1}, 2^{s-2})`. -/
theorem signedCount_two_pow_add_one_eq {s : ℕ} (hs : 2 ≤ s) :
    signedCount (2 ^ s + 1) (2 ^ (s - 1) + 1) = (Nat.choose (2 ^ (s - 1)) (2 ^ (s - 2)) : ℤ) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have h1 : 2 ^ (t + 2) + 1 = 2 * 2 ^ (t + 1) + 1 := by ring
  have h2 : (2 ^ (t + 2 - 1) + 1) / 2 = 2 ^ t := by
    rw [show t + 2 - 1 = t + 1 by omega, pow_succ]; omega
  rw [signedCount_eq, h1, negOneBinom_odd, h2, show t + 2 - 1 = t + 1 by omega,
    show t + 2 - 2 = t by omega]

/-- **The signed count modulo four**: for `m = 2^s + 1` intervals and sets of size
`(m + 1)/2 = 2^{s-1} + 1`, `s ≥ 2`, the signed count is `C(2^{s-1}, 2^{s-2}) ≡ 2 mod 4`. -/
theorem signedCount_two_pow_add_one {s : ℕ} (hs : 2 ≤ s) :
    signedCount (2 ^ s + 1) (2 ^ (s - 1) + 1) ≡ 2 [ZMOD 4] := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have h1 : 2 ^ (t + 2) + 1 = 2 * 2 ^ (t + 1) + 1 := by ring
  have h2 : (2 ^ (t + 2 - 1) + 1) / 2 = 2 ^ t := by
    rw [show t + 2 - 1 = t + 1 by omega, pow_succ]; omega
  rw [signedCount_eq, h1, negOneBinom_odd, h2, choose_two_pow_succ]
  obtain ⟨r, hr⟩ := odd_choose_two_pow_sub_one (t + 1) (k := 2 ^ t - 1)
    (by rw [pow_succ]; omega)
  rw [hr]
  refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨r, ?_⟩)
  push_cast
  ring

end TopComb.MassPartition
