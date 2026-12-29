module

public import TopComb.HammingBalls.PointPairs

/-!
# Pairs of points over small alphabets and pairs of sets

Two consequences of the bound `2^{t + 1}` for pairs of binary strings:

* `TopComb.HammingBalls.exists_isGreatest_symmetricPairSizes`: for an alphabet `X` with three or
  four letters, the largest number `m` of pairs of points `a_i, b_i` in some `X^n`, such that `a_i`
  and `b_i` have distance greater than `t` and the distances of `a_i`, `b_j` and of `a_j`, `b_i` for
  `i ≠ j` have the sum at most `2 t`, is between `3^t` and `3^{t + 1}`;
* `TopComb.HammingBalls.card_mul_sum_choose_le`: a bound for the number of pairs of sets
  `A_i, B_i` with `|A_i| + |B_i| = s`, `|A_i ∩ B_i| ≤ l` and
  `|A_i ∩ B_j| + |A_j ∩ B_i| ≥ 2 (k + 1)` for `i ≠ j`.

## References

* N. Alon, Z. Jin, B. Sudakov, *The Helly number of Hamming balls and related problems*,
  arXiv:2405.10275.
-/

@[expose] public section

open Finset

namespace TopComb.HammingBalls

variable {X ι : Type*} [DecidableEq X] {m n t : ℕ}

/-! ### Alphabets with three or four letters -/

/-- Three divisions of four letters into two pairs. -/
private def pairDivision (c : Fin 3) (x : Fin 4) : Bool :=
  if c = 0 then decide (x = 1 ∨ x = 3) else if c = 1 then decide (2 ≤ x) else
    decide (x = 1 ∨ x = 2)

private theorem card_pairDivision_ne :
    ∀ x y : Fin 4, x ≠ y → #{c | pairDivision c x ≠ pairDivision c y} = 2 := by
  decide

/-- The upper bound in Theorem 3.3 of arXiv:2405.10275, for all alphabets with at most four
letters. -/
theorem card_le_three_pow_of_pairs [Fintype X] (hX : Fintype.card X ≤ 4) [Fintype ι]
    {a b : ι → Fin n → X} (h : ∀ i, t + 1 ≤ hammingDist (a i) (b i))
    (hab : ∀ i j, i ≠ j → hammingDist (a i) (b j) + hammingDist (a j) (b i) ≤ 2 * t) :
    Fintype.card ι ≤ 3 ^ (t + 1) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  obtain ⟨φ⟩ : Nonempty (X ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using hX)
  have htn : t + 1 ≤ n := (h i₀).trans (hammingDist_le_card_fintype.trans_eq (by simp))
  -- the binary strings for a choice `σ` of one division in every coordinate
  let g (σ : Fin n → Fin 3) (x : Fin n → X) (k : Fin n) : Bool := pairDivision (σ k) (φ (x k))
  have hg : ∀ σ x y, hammingDist (g σ x) (g σ y) ≤ hammingDist x y := fun σ x y =>
    card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, fun hxy =>
      (mem_filter.1 hk).2 (by simp only [g, hxy])⟩
  let r (i : ι) (σ : Fin n → Fin 3) : Prop := t + 1 ≤ hammingDist (g σ (a i)) (g σ (b i))
  have h1 : ∀ i, 2 ^ (t + 1) * 3 ^ (n - (t + 1)) ≤ #{σ | r i σ} := by
    intro i
    obtain ⟨T, hT, hTt⟩ := exists_subset_card_eq (h i)
    let P (k : Fin n) : Finset (Fin 3) :=
      if k ∈ T then univ.filter fun c => pairDivision c (φ (a i k)) ≠ pairDivision c (φ (b i k))
      else univ
    have hP : ∀ k, #(P k) = if k ∈ T then 2 else 3 := by
      intro k
      by_cases hk : k ∈ T
      · simp only [P, hk, ite_true]
        exact card_pairDivision_ne _ _ (φ.injective.ne (mem_filter.1 (hT hk)).2)
      · simp [P, hk]
    calc 2 ^ (t + 1) * 3 ^ (n - (t + 1)) = #(Fintype.piFinset P) := by
          rw [Fintype.card_piFinset, prod_congr rfl fun k _ => hP k, prod_ite, prod_const,
            prod_const, filter_mem_eq_inter, univ_inter, hTt, filter_not, filter_mem_eq_inter,
            univ_inter, card_univ_sdiff, hTt, Fintype.card_fin]
      _ ≤ _ := by
        refine card_le_card fun σ hσ => mem_filter.2 ⟨mem_univ _, ?_⟩
        refine hTt.ge.trans ?_
        refine card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, ?_⟩
        have := Fintype.mem_piFinset.1 hσ k
        simp only [P, hk, ite_true, mem_filter] at this
        exact this.2
  have h2 : ∀ σ, #{i | r i σ} ≤ 2 ^ (t + 1) := by
    intro σ
    rw [← Fintype.card_subtype]
    exact card_le_two_pow_of_pairs_bool (a := fun i : {i // r i σ} => g σ (a i))
      (b := fun i => g σ (b i)) (fun i => i.2) fun i j hij =>
        (Nat.add_le_add (hg _ _ _) (hg _ _ _)).trans (hab i j fun h => hij (Subtype.ext h))
  have h3 : ∑ i, #{σ | r i σ} = ∑ σ, #{i | r i σ} := by
    simp only [card_filter]
    exact sum_comm
  have h4 : Fintype.card ι * (2 ^ (t + 1) * 3 ^ (n - (t + 1))) ≤ 3 ^ n * 2 ^ (t + 1) := by
    calc _ ≤ ∑ i, #{σ | r i σ} := by
          rw [← card_univ, ← smul_eq_mul]
          exact card_nsmul_le_sum _ _ _ fun i _ => h1 i
      _ = ∑ σ, #{i | r i σ} := h3
      _ ≤ ∑ _σ : Fin n → Fin 3, 2 ^ (t + 1) := sum_le_sum fun σ _ => h2 σ
      _ = _ := by simp
  have h5 : (3 : ℕ) ^ n = 3 ^ (t + 1) * 3 ^ (n - (t + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' htn]
  rw [h5] at h4
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (t + 1) * 3 ^ (n - (t + 1))) ?_ (by positivity)
  linarith

/-- The lower bound in Theorem 3.3 of arXiv:2405.10275, for all alphabets with at least three
letters. The points `a_i` are the strings of length `t + 1` over `ℤ/3` with the sum zero, and `b_i`
is obtained by adding `1` to every letter. -/
theorem three_pow_mem_symmetricPairSizes [Fintype X] (hX : 3 ≤ Fintype.card X) (t : ℕ) :
    3 ^ t ∈ symmetricPairSizes X t 1 := by
  obtain ⟨ψ⟩ : Nonempty (ZMod 3 ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by simpa [ZMod.card] using hX)
  let c (v : Fin t → ZMod 3) : Fin (t + 1) → ZMod 3 := Fin.cons (-∑ k, v k) v
  have hc : ∀ v, ∑ k, c v k = 0 := fun v => by simp [c, Fin.sum_univ_succ]
  -- two of these strings differ in at least two coordinates
  have hdist : ∀ v w, v ≠ w → 2 ≤ hammingDist (c v) (c w) := by
    intro v w hvw
    have hne : c v ≠ c w := fun h => hvw (by simpa [c] using congrArg Fin.tail h)
    by_contra! hlt
    have h1 : hammingDist (c v) (c w) = 1 := by
      have := hammingDist_pos.2 hne
      omega
    obtain ⟨k₀, hk₀⟩ := card_eq_one.1 h1
    have h2 : ∑ k, (c v k - c w k) = 0 := by rw [sum_sub_distrib, hc, hc, sub_zero]
    rw [sum_eq_single k₀ (fun k _ hk => sub_eq_zero.2 (by
      by_contra hne
      exact hk (mem_singleton.1 (hk₀ ▸ mem_filter.2 ⟨mem_univ _, hne⟩)))) (by simp)] at h2
    have h3 : k₀ ∈ ({k₀} : Finset (Fin (t + 1))) := mem_singleton_self _
    rw [← hk₀] at h3
    exact (mem_filter.1 h3).2 (sub_eq_zero.1 h2)
  have hcard : Fintype.card (Fin t → ZMod 3) = 3 ^ t := by simp [ZMod.card]
  let e : Fin (3 ^ t) ≃ (Fin t → ZMod 3) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨t + 1, by omega, fun i k => ψ (c (e i) k), fun i k => ψ (c (e i) k + 1), fun i => ?_,
    fun i j hij => ?_⟩
  · refine le_of_eq ?_
    rw [hammingDist, filter_true_of_mem fun k _ => ψ.injective.ne (by simp), card_univ,
      Fintype.card_fin]
  · have h1 := hdist (e i) (e j) (e.injective.ne hij)
    have h2 : ∀ k, (if ψ (c (e i) k) ≠ ψ (c (e j) k + 1) then 1 else 0) +
        (if ψ (c (e j) k) ≠ ψ (c (e i) k + 1) then 1 else 0) +
        (if c (e i) k ≠ c (e j) k then 1 else 0) = 2 := by
      intro k
      simp only [ne_eq, ψ.injective.eq_iff]
      generalize c (e i) k = x
      generalize c (e j) k = y
      revert x y
      decide
    have h3 := sum_congr rfl fun k (_ : k ∈ univ) => h2 k
    simp only [sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at h3
    simp only [hammingDist] at h1 ⊢
    omega

/-- **Theorem 3.3 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275: `3^t ≤ f'(t; X) ≤ 3^{t + 1}` for every `t ≥ 0` and every `X`
with three or four elements. -/
theorem exists_isGreatest_symmetricPairSizes [Fintype X]
    (hX : Fintype.card X = 3 ∨ Fintype.card X = 4) (t : ℕ) :
    ∃ M, IsGreatest (symmetricPairSizes X t 1) M ∧ 3 ^ t ≤ M ∧ M ≤ 3 ^ (t + 1) := by
  have h1 : ∀ m ∈ symmetricPairSizes X t 1, m ≤ 3 ^ (t + 1) := by
    rintro m ⟨n, -, a, b, h, hab⟩
    simpa using card_le_three_pow_of_pairs (by omega) h hab
  have h2 := three_pow_mem_symmetricPairSizes (X := X) (by omega) t
  have h3 := Nat.sSup_mem ⟨_, h2⟩ ⟨_, h1⟩
  exact ⟨_, ⟨h3, fun m hm => le_csSup ⟨_, h1⟩ hm⟩, le_csSup ⟨_, h1⟩ h2, h1 _ h3⟩

/-! ### Pairs of sets -/

variable {α : Type*} [DecidableEq α]

/-- The distance of the indicator functions of two subsets of a finite set `U`. -/
private theorem hammingDist_indicator_add {U A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ U) :
    hammingDist (fun k : Fin #U => decide ((U.equivFin.symm k : α) ∈ A))
      (fun k => decide ((U.equivFin.symm k : α) ∈ B)) + 2 * #(A ∩ B) = #A + #B := by
  have h1 : hammingDist (fun k : Fin #U => decide ((U.equivFin.symm k : α) ∈ A))
      (fun k => decide ((U.equivFin.symm k : α) ∈ B)) = #(A \ B ∪ B \ A) := by
    refine card_bij (fun k _ => (U.equivFin.symm k : α)) (fun k hk => ?_) (fun k _ k' _ h => ?_)
      fun x hx => ?_
    · have := (mem_filter.1 hk).2
      simp only [ne_eq, decide_eq_decide] at this
      simp only [mem_union, mem_sdiff]
      tauto
    · exact U.equivFin.symm.injective (Subtype.ext h)
    · have hxU : x ∈ U := by
        rcases mem_union.1 hx with hx | hx
        · exact hA (mem_sdiff.1 hx).1
        · exact hB (mem_sdiff.1 hx).1
      refine ⟨U.equivFin ⟨x, hxU⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
      simp only [mem_union, mem_sdiff] at hx
      simp only [Equiv.symm_apply_apply, ne_eq, decide_eq_decide]
      tauto
  rw [h1, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 := card_sdiff_add_card_inter A B
  have h3 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h3
  omega

/-- **Theorem 3.4 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275. Let `k ≥ l ≥ 0` and `s > 2 l`, and let `A_i`, `B_i` be finitely
many pairs of finite sets with `|A_i| + |B_i| = s` and `|A_i ∩ B_i| ≤ l` for all `i`, and
`|A_i ∩ B_j| + |A_j ∩ B_i| ≥ 2 (k + 1)` for all `i ≠ j`. Then the number of pairs is at most
`2^{s - 2 l - 1} / ∑_{i ≤ k - l} C(s - 2 l - 1, i)`. For at least two pairs the condition `s > 2 l`
follows from the other conditions. -/
theorem card_mul_sum_choose_le [Fintype ι] {A B : ι → Finset α} {s k l : ℕ} (hlk : l ≤ k)
    (hs : 2 * l < s) (hAB : ∀ i, #(A i) + #(B i) = s) (h : ∀ i, #(A i ∩ B i) ≤ l)
    (h' : ∀ i j, i ≠ j → 2 * (k + 1) ≤ #(A i ∩ B j) + #(A j ∩ B i)) :
    Fintype.card ι * ∑ i ∈ range (k - l + 1), (s - 2 * l - 1).choose i ≤ 2 ^ (s - 2 * l - 1) := by
  classical
  rcases le_or_gt (Fintype.card ι) 1 with h1 | h1
  · set N := s - 2 * l - 1
    calc _ ≤ 1 * ∑ i ∈ range (k - l + 1), N.choose i := Nat.mul_le_mul_right _ h1
      _ ≤ ∑ i ∈ range (N + 1 + (k - l + 1)), N.choose i := by
        rw [one_mul]
        exact sum_le_sum_of_subset (range_mono (by omega))
      _ = ∑ i ∈ range (N + 1), N.choose i := by
        rw [sum_range_add, Nat.add_eq_left]
        exact sum_eq_zero fun i _ => Nat.choose_eq_zero_of_lt (by omega)
      _ = 2 ^ N := Nat.sum_range_choose N
  · obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 h1
    have hsk : 2 * (k + 1) ≤ s := by
      have h2 := h' i j hij
      have h3 := card_le_card (inter_subset_left (s₁ := A i) (s₂ := B j))
      have h4 := card_le_card (inter_subset_right (s₁ := A i) (s₂ := B j))
      have h5 := card_le_card (inter_subset_left (s₁ := A j) (s₂ := B i))
      have h6 := card_le_card (inter_subset_right (s₁ := A j) (s₂ := B i))
      have := hAB i; have := hAB j
      omega
    let U : Finset α := univ.biUnion fun i => A i ∪ B i
    have hA : ∀ i, A i ⊆ U := fun i => subset_union_left.trans
      (subset_biUnion_of_mem (fun i => A i ∪ B i) (mem_univ i))
    have hB : ∀ i, B i ⊆ U := fun i => subset_union_right.trans
      (subset_biUnion_of_mem (fun i => A i ∪ B i) (mem_univ i))
    have h2 := card_mul_diametricVolume_le_of_pairs_bool (t := s - 2 * (k + 1))
      (s := 2 * (k - l) + 2) (by omega)
      (a := fun i (c : Fin #U) => decide ((U.equivFin.symm c : α) ∈ A i))
      (b := fun i c => decide ((U.equivFin.symm c : α) ∈ B i))
      (fun i => by
        have h3 := hammingDist_indicator_add (hA i) (hB i)
        have := h i; have := hAB i
        omega)
      (fun i j hij => by
        have h3 := hammingDist_indicator_add (hA i) (hB j)
        have h4 := hammingDist_indicator_add (hA j) (hB i)
        have := h' i j hij; have := hAB i; have := hAB j
        omega)
    rw [show s - 2 * (k + 1) + (2 * (k - l) + 2) = (s - 2 * l - 1) + 1 by omega,
      diametricVolume_succ_even, diametricVolume_odd, pow_succ] at h2
    refine Nat.le_of_mul_le_mul_right (c := 2) ?_ two_pos
    linarith

end TopComb.HammingBalls
