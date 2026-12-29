module

public import TopComb.Combinatorics.Sunflowers
public import TopComb.Combinatorics.SunflowerFreeWordsPowerSaving
public import TopComb.Piercing.ManyNets

/-!
# The sunflower conjecture of Erdős and Szemerédi

P. Erdős and E. Szemerédi conjectured that for every `k ≥ 3` there is a number `c_k < 2` such that
a family of subsets of `{1, …, n}` without a sunflower of `k` sets has at most `c_kⁿ` members, for
`n ≥ k - 1`. This is a theorem of M. Bucić, F. He and H. Lee.

* `TopComb.card_le_of_sunflowerFree`: a `k`-sunflower-free family of subsets of a set with `n`
  elements has at most `3 (2 - 1 / (16 k³))ⁿ` members;
* `TopComb.exists_card_le_pow_of_sunflowerFree`: **the theorem of Bucić, He and Lee**, the statement
  with `c_kⁿ`;
* `TopComb.card_le_of_forall_wordSunflowerFree`: the transfer of bounds from words to sets;
* `TopComb.exists_isSunflower_of_coloring`: if the subsets of a set with more than
  `32 k³ log (3 c)` elements are colored with `c` colors, then there is a sunflower of `k` sets of
  the same color.

## Implementation notes

For the transfer consider sets of a fixed size `s`. In a set with `n` elements choose `t` disjoint
blocks of `D` elements and a set `R` of `s - t` further elements. The sets that consist of `R` and
one element of every block correspond to words of length `t` over an alphabet with `D` letters, and
sunflowers of words are sunflowers of sets. The bound for the words is used for all images of this
configuration under permutations.

## References

* M. Bucić, F. He, H. Lee, *Proof of the Erdős–Szemerédi sunflower conjecture*, arXiv:2610.26686.
* P. Erdős, E. Szemerédi, *Combinatorial properties of systems of sets*, J. Combinatorial Theory
  Ser. A 24 (1978), 308–313.
-/

@[expose] public section

open Finset

namespace TopComb

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-! ### From words to sets -/

section Transfer

variable {t D u : ℕ}

/-- The set given by a word: one element of each of the `t` blocks, and the `u` further elements. -/
private def blockSet (c : (Fin t × Fin D) ⊕ Fin u ↪ α) (v : Fin t → Fin D) : Finset α :=
  (univ.map ⟨fun i : Fin t ⊕ Fin u => i.map (fun j => (j, v j)) id, fun i i' h => by
    rcases i with i | i <;> rcases i' with i' | i' <;> simp_all⟩).map c

omit [DecidableEq α] in
private theorem mem_blockSet {c : (Fin t × Fin D) ⊕ Fin u ↪ α} {v : Fin t → Fin D} {x : α} :
    x ∈ blockSet c v ↔ (∃ j, c (.inl (j, v j)) = x) ∨ ∃ l, c (.inr l) = x := by
  rw [blockSet, map_map, mem_map]
  simp only [mem_univ, true_and, Sum.exists]
  rfl

omit [DecidableEq α] in
private theorem card_blockSet (c : (Fin t × Fin D) ⊕ Fin u ↪ α) (v : Fin t → Fin D) :
    #(blockSet c v) = t + u := by
  simp [blockSet]

omit [DecidableEq α] in
private theorem blockSet_map (c : (Fin t × Fin D) ⊕ Fin u ↪ α) (v : Fin t → Fin D)
    (σ : Equiv.Perm α) :
    blockSet (c.trans σ.toEmbedding) v = (blockSet c v).map σ.toEmbedding := by
  rw [blockSet, blockSet, map_map _ σ.toEmbedding]

/-- The words that correspond to members of a sunflower-free family form a sunflower-free set. -/
private theorem wordSunflowerFree_blockSet {𝓕 : Finset (Finset α)} (h : SunflowerFree k 𝓕)
    (c : (Fin t × Fin D) ⊕ Fin u ↪ α) :
    WordSunflowerFree k ({v | blockSet c v ∈ 𝓕} : Finset (Fin t → Fin D)) := by
  intro x hx hxA
  by_contra! hcon
  have hinl : ∀ {v : Fin t → Fin D} {j a}, c (.inl (j, a)) ∈ blockSet c v ↔ v j = a := by
    intro v j a
    simp only [mem_blockSet, c.injective.eq_iff, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
      exists_false, or_false]
    exact ⟨fun ⟨j', h1, h2⟩ => h1 ▸ h2, fun h => ⟨j, rfl, h⟩⟩
  have hinj : Function.Injective fun i => blockSet c (x i) := by
    refine fun i i' hii => hx (funext fun j => ?_)
    have h1 : c (.inl (j, x i j)) ∈ blockSet c (x i) := hinl.2 rfl
    rw [show blockSet c (x i) = blockSet c (x i') from hii] at h1
    exact (hinl.1 h1).symm
  refine h (univ.image fun i => blockSet c (x i)) (fun A hA => ?_)
    (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    (isSunflower_iff_exists_kernel.2 ?_)
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    exact (mem_filter.1 (hxA i)).2
  · -- the kernel consists of the common elements of all the sets
    classical
    refine ⟨{y ∈ univ.biUnion fun i => blockSet c (x i) | ∀ i, y ∈ blockSet c (x i)}, ?_⟩
    intro A hA B hB hAB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    obtain ⟨i', -, rfl⟩ := mem_image.1 hB
    ext y
    simp only [mem_inter, mem_filter, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨i, h1⟩, fun l => ?_⟩, fun h => ⟨h.2 i, h.2 i'⟩⟩
    rcases mem_blockSet.1 h1 with ⟨j, rfl⟩ | ⟨r, rfl⟩
    · have h3 : x i' j = x i j := hinl.1 h2
      have h4 : ∀ i i', x i j = x i' j := by
        by_contra h5
        have := hcon j (by simpa using h5) h3
        exact hAB (by rw [this])
      exact hinl.2 (h4 _ _)
    · exact mem_blockSet.2 (.inr ⟨r, rfl⟩)

/-- The members of size `s = t + u` of a sunflower-free family, if there are `t` disjoint blocks of
`D` elements and `u` further elements. -/
private theorem card_filter_card_le [Fintype α] {𝓕 : Finset (Finset α)} (h : SunflowerFree k 𝓕)
    {C : ℝ} (hC : ∀ A : Finset (Fin t → Fin D), WordSunflowerFree k A → (#A : ℝ) ≤ C ^ t)
    (hD : 0 < D) (htu : t * D + u ≤ Fintype.card α) :
    (#{A ∈ 𝓕 | #A = t + u} : ℝ) * D ^ t ≤ (Fintype.card α).choose (t + u) * C ^ t := by
  obtain ⟨c⟩ : Nonempty ((Fin t × Fin D) ⊕ Fin u ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa using htu)
  let v₀ : Fin t → Fin D := fun _ => ⟨0, hD⟩
  set s := t + u
  -- the number of the permutations that map a fixed set of `s` elements to `A`
  let N (M A : Finset α) : ℕ := #{σ : Equiv.Perm α | M.map σ.toEmbedding = A}
  set M := blockSet c v₀
  have hM : #M = s := card_blockSet c v₀
  have hN1 : ∀ M', #M' = s → ∀ A, N M' A = N M A := fun M' hM' A =>
    Piercing.card_perm_map_eq (P := fun B => B = A) (hM'.trans hM.symm)
  have hN2 : ∀ A A', #A = #A' → N M A = N M A' := by
    intro A A' hA
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq _ _ hA
    refine card_bij' (fun σ _ => τ * σ) (fun σ _ => τ⁻¹ * σ) (fun σ hσ => ?_) (fun σ hσ => ?_)
      (fun σ _ => by simp) fun σ _ => by simp
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← hτ, ← (mem_filter.1 hσ).2, map_map]
      rfl
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h1 := (mem_filter.1 hσ).2
      rw [← hτ] at h1
      refine (map_injective τ.toEmbedding) ?_
      rw [← h1, map_map]
      congr 1
      ext x
      simp
  have hsum : ∀ (M' : Finset α), #M' = s → ∀ 𝓖 : Finset (Finset α),
      #{σ : Equiv.Perm α | M'.map σ.toEmbedding ∈ 𝓖} = ∑ A ∈ 𝓖, N M A := by
    intro M' hM' 𝓖
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm α => M'.map σ.toEmbedding) (t := 𝓖)
      fun σ hσ => mem_coe.2 (mem_filter.1 hσ).2]
    refine sum_congr rfl fun A hA => ?_
    rw [← hN1 M' hM' A, filter_filter]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hA, h⟩⟩
  set q := N M M
  have hq : 0 < q := card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, map_refl⟩⟩
  -- all sets with `s` elements are hit equally often
  have h1 : Fintype.card (Equiv.Perm α) = (Fintype.card α).choose s * q := by
    have h2 := hsum M hM (powersetCard s univ)
    rw [sum_congr rfl fun A hA => hN2 A M ((mem_powersetCard.1 hA).2.trans hM.symm), sum_const,
      card_powersetCard, card_univ, smul_eq_mul, filter_true_of_mem fun σ _ =>
        mem_powersetCard.2 ⟨subset_univ _, (card_map _).trans hM⟩, card_univ] at h2
    exact h2
  -- double count of the pairs of a permutation and a word
  set 𝓖 := {A ∈ 𝓕 | #A = s}
  have h2 : ∑ σ : Equiv.Perm α, #{v : Fin t → Fin D | (blockSet c v).map σ.toEmbedding ∈ 𝓖} =
      D ^ t * (#𝓖 * q) := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    rw [sum_congr rfl fun v _ => hsum _ (card_blockSet c v) 𝓖, sum_const, card_univ,
      sum_congr rfl fun A hA => hN2 A M ((mem_filter.1 hA).2.trans hM.symm), sum_const,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have h3 : ((D ^ t * (#𝓖 * q) : ℕ) : ℝ) ≤ Fintype.card (Equiv.Perm α) * C ^ t := by
    rw [← h2, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (C ^ t) fun σ _ => ?_).trans_eq (by rw [nsmul_eq_mul, card_univ])
    simp only [← blockSet_map]
    exact hC _ (wordSunflowerFree_blockSet (h.mono (filter_subset _ _)) _)
  rw [h1] at h3
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine le_of_mul_le_mul_right ?_ hq'
  push_cast at h3
  linarith

/-- **Proposition 7 of M. Bucić, F. He and H. Lee**, *Proof of the Erdős–Szemerédi sunflower
conjecture*, arXiv:2610.26686. Let `D ≥ 2` and `0 < C < D`, and suppose that for all `n` every
`k`-sunflower-free set of words of length `n` over an alphabet with `D` letters has at most `Cⁿ`
elements. Let `ρ = C / D`. Then every `k`-sunflower-free family of subsets of a set with `n`
elements has at most `(1 + ρ⁻¹) (1 + ρ^{1 / (D - 1)})ⁿ` members. -/
theorem card_le_of_forall_wordSunflowerFree [Fintype α] (hD : 2 ≤ D) {C : ℝ} (hC0 : 0 < C)
    (hCD : C < D)
    (hC : ∀ n ≥ 1, ∀ A : Finset (Fin n → Fin D), WordSunflowerFree k A → (#A : ℝ) ≤ C ^ n)
    {𝓕 : Finset (Finset α)} (h : SunflowerFree k 𝓕) :
    (#𝓕 : ℝ) ≤ (1 + (C / D)⁻¹) * (1 + (C / D) ^ (1 / (D - 1) : ℝ)) ^ Fintype.card α := by
  set n := Fintype.card α
  set ρ := C / D
  have hD0 : (0 : ℝ) < D := by positivity
  have hD1 : (0 : ℝ) < D - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hρ0 : 0 < ρ := div_pos hC0 hD0
  have hρ1 : ρ < 1 := (div_lt_one hD0).2 hCD
  have hC' : ∀ t, ∀ A : Finset (Fin t → Fin D), WordSunflowerFree k A → (#A : ℝ) ≤ C ^ t := by
    intro t A hA
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have : #A ≤ 1 := (card_le_univ A).trans (by simp)
      simpa using this
    · exact hC t ht A hA
  set r := ρ ^ (1 / (D - 1) : ℝ)
  have hr0 : 0 < r := by positivity
  -- the members with `s` elements
  have key : ∀ s ∈ range (n + 1), (#{A ∈ 𝓕 | #A = s} : ℝ) ≤
      ρ ^ s * 1 ^ (n - s) * n.choose s + ρ⁻¹ * (1 ^ s * r ^ (n - s) * n.choose s) := by
    intro s hs
    have hsn : s ≤ n := by simpa [Nat.lt_succ_iff] using hs
    set t := min s ((n - s) / (D - 1)) with ht
    have hts : t ≤ s := min_le_left _ _
    have h1 : t * (D - 1) ≤ n - s :=
      (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    have h2 : t * D = t * (D - 1) + t := by
      obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
      simp [mul_add]
    have h3 := card_filter_card_le (u := s - t) h (hC' t) (by omega) (by omega)
    rw [Nat.add_sub_cancel' hts] at h3
    have h4 : (#{A ∈ 𝓕 | #A = s} : ℝ) ≤ n.choose s * ρ ^ t := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact h3
    have h5 : ρ ^ t ≤ ρ ^ s + ρ⁻¹ * r ^ (n - s) := by
      have h6 : 0 ≤ ρ⁻¹ * r ^ (n - s) := by positivity
      rcases min_choice s ((n - s) / (D - 1)) with h7 | h7
      · rw [ht, h7]
        linarith
      · have h8 : ((n - s : ℕ) : ℝ) / (D - 1) - 1 ≤ t := by
          have h9 := (Nat.lt_div_mul_add (a := n - s) (by omega : 0 < D - 1)).le
          have h10 : ((n - s : ℕ) : ℝ) ≤ t * (D - 1) + (D - 1) := by
            rw [ht, h7]
            have : ((D - 1 : ℕ) : ℝ) = D - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [← this]
            exact_mod_cast h9
          rw [tsub_le_iff_right, div_le_iff₀ hD1]
          linarith
        have h9 : ρ ^ t ≤ ρ⁻¹ * r ^ (n - s) := by
          calc ρ ^ t = ρ ^ (t : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ ρ ^ (((n - s : ℕ) : ℝ) / (D - 1) - 1) :=
                Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le h8
            _ = ρ⁻¹ * r ^ (n - s) := by
                rw [Real.rpow_sub_one hρ0.ne', ← Real.rpow_natCast r, ← Real.rpow_mul hρ0.le,
                  one_div_mul_eq_div, div_eq_inv_mul]
        have : 0 ≤ ρ ^ s := by positivity
        linarith
    calc _ ≤ n.choose s * ρ ^ t := h4
      _ ≤ n.choose s * (ρ ^ s + ρ⁻¹ * r ^ (n - s)) := by gcongr
      _ = _ := by rw [one_pow, one_pow]; ring
  have h1 : (#𝓕 : ℝ) = ∑ s ∈ range (n + 1), (#{A ∈ 𝓕 | #A = s} : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := card) (t := range (n + 1)) fun A _ =>
      mem_coe.2 (mem_range.2 (Nat.lt_succ_iff.2 (card_le_univ A)))]
    push_cast
    rfl
  have h2 : ρ ≤ r := by
    calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ r := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le ((div_le_one hD1).2 (by
        have : (2 : ℝ) ≤ D := by exact_mod_cast hD
        linarith))
  calc (#𝓕 : ℝ) ≤ (ρ + 1) ^ n + ρ⁻¹ * (1 + r) ^ n := by
        rw [h1, add_pow, add_pow, mul_sum, ← sum_add_distrib]
        exact sum_le_sum key
    _ ≤ (1 + r) ^ n + ρ⁻¹ * (1 + r) ^ n := by
        gcongr ?_ ^ n + _
        linarith
    _ = _ := by ring

end Transfer

/-! ### The theorem -/

section Main

variable [Fintype α]

/-- **Theorem 1 of M. Bucić, F. He and H. Lee**, *Proof of the Erdős–Szemerédi sunflower
conjecture*, arXiv:2610.26686. Let `k ≥ 3`. A family of subsets of a set with `n` elements that
contains no sunflower of `k` sets has at most `3 (2 - 1 / (16 k³))ⁿ` members. -/
theorem card_le_of_sunflowerFree (hk : 3 ≤ k) {𝓕 : Finset (Finset α)} (h : SunflowerFree k 𝓕) :
    (#𝓕 : ℝ) ≤ 3 * (2 - 1 / (16 * k ^ 3)) ^ Fintype.card α := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  set D := 16 * k ^ 2 with hD
  have hDr : (D : ℝ) = 16 * k ^ 2 := by rw [hD]; push_cast; ring
  have hD0 : (0 : ℝ) < D := by rw [hDr]; positivity
  have hD2 : 2 ≤ D := by nlinarith
  set C : ℝ := (2 * k : ℝ) ^ (2 / (k - 1) : ℝ) * (D : ℝ) ^ (1 - 1 / (k - 1) : ℝ) with hC
  -- the quotient of `C` and `D`
  have hρ : C / D = (1 / 4 : ℝ) ^ (1 / (k - 1) : ℝ) := by
    rw [hC, Real.rpow_sub hD0, Real.rpow_one, show (2 / (k - 1) : ℝ) = 2 * (1 / (k - 1)) by ring,
      Real.rpow_mul (by positivity), Real.rpow_two]
    have h1 : ((2 * k : ℝ) ^ 2) ^ (1 / (k - 1) : ℝ) =
        (1 / 4 : ℝ) ^ (1 / (k - 1) : ℝ) * (D : ℝ) ^ (1 / (k - 1) : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hD0.le, hDr]
      congr 1
      ring
    rw [h1]
    field_simp
  have hC0 : 0 < C := by positivity
  have hρ1 : C / D < 1 := by
    rw [hρ]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hρ2 : 1 / 2 ≤ C / D := by
    rw [hρ]
    calc (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
          exact one_div_le_one_div_of_le two_pos (by linarith)
  have h1 := card_le_of_forall_wordSunflowerFree hD2 hC0 ((div_lt_one hD0).1 hρ1)
    (fun n _ A hA => by
      have := card_le_of_wordSunflowerFree hk hA
      rwa [Fintype.card_fin, Fintype.card_fin] at this) h
  have h2 : (C / D)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by positivity) two_pos]
    simpa using hρ2
  have hD1 : (0 : ℝ) < D - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    linarith
  have h3 : (C / D) ^ (1 / (D - 1) : ℝ) ≤ 1 - 1 / (16 * k ^ 3) := by
    set y : ℝ := 1 / (k * (D - 1)) with hy
    have hy0 : 0 < y := by positivity
    have h4 : (C / D) ^ (1 / (D - 1) : ℝ) ≤ Real.exp (-y) := by
      have h5 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      rw [hρ, ← Real.rpow_mul (by norm_num)]
      calc _ ≤ Real.exp (-1) ^ (1 / (k - 1) * (1 / (D - 1)) : ℝ) :=
            Real.rpow_le_rpow (by norm_num) h5 (by positivity)
        _ = Real.exp (-(1 / (k - 1) * (1 / (D - 1)))) := by rw [← Real.exp_mul]; ring_nf
        _ ≤ Real.exp (-y) := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            rw [hy, one_div_mul_one_div]
            exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
    have h5 : Real.exp (-y) ≤ (1 + y)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp y])
    have h6 : (1 + y)⁻¹ = 1 - 1 / (1 + k * (D - 1)) := by
      rw [hy]
      have : (0 : ℝ) < 1 + k * (D - 1) := by positivity
      field_simp
      ring
    have h7 : 1 / (16 * k ^ 3 : ℝ) ≤ 1 / (1 + k * (D - 1)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [hDr]
      nlinarith
    linarith
  refine h1.trans ?_
  have h4 : 0 ≤ (C / D) ^ (1 / (D - 1) : ℝ) := by positivity
  gcongr
  · linarith
  · linarith

/-- The empty set and `k - 1` sets with one element form a sunflower. Hence for `k ≤ n + 1` a
`k`-sunflower-free family does not contain all subsets of a set with `n` elements. -/
theorem SunflowerFree.card_add_one_le (hk : 1 ≤ k) (hkn : k ≤ Fintype.card α + 1)
    {𝓕 : Finset (Finset α)} (h : SunflowerFree k 𝓕) : #𝓕 + 1 ≤ 2 ^ Fintype.card α := by
  by_contra! hlt
  have huniv : 𝓕 = univ := (card_eq_iff_eq_univ 𝓕).1
    (le_antisymm (card_le_univ 𝓕) (by rw [Fintype.card_finset]; omega))
  obtain ⟨T, hT⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k - 1)
    (by rw [card_univ]; omega)
  let e : α ↪ Finset α := ⟨singleton, singleton_injective⟩
  refine h (insert ∅ (T.map e)) (by simp [huniv]) ?_ (isSunflower_iff_exists_kernel.2 ⟨∅, ?_⟩)
  · rw [card_insert_of_notMem (by simp [e]), card_map, hT.2]
    omega
  · intro A hA B hB hAB
    simp only [mem_insert, mem_map, e, Function.Embedding.coeFn_mk] at hA hB
    rcases hA with rfl | ⟨x, -, rfl⟩
    · exact empty_inter _
    rcases hB with rfl | ⟨y, -, rfl⟩
    · exact inter_empty _
    exact disjoint_iff_inter_eq_empty.1 (disjoint_singleton.2 fun h => hAB (by rw [h]))

/-- **The sunflower conjecture of Erdős and Szemerédi**, proved by M. Bucić, F. He and H. Lee,
*Proof of the Erdős–Szemerédi sunflower conjecture*, arXiv:2610.26686. For every `k ≥ 3` there is a
number `c < 2` such that for all `n ≥ k - 1` every family of subsets of a set with `n` elements that
contains no sunflower of `k` sets has at most `cⁿ` members. -/
theorem exists_card_le_pow_of_sunflowerFree (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ c < 2 ∧ ∀ n, k - 1 ≤ n → ∀ 𝓕 : Finset (Finset (Fin n)),
      SunflowerFree k 𝓕 → (#𝓕 : ℝ) ≤ c ^ n := by
  have hk0 : (0 : ℝ) < k := by positivity
  set δ : ℝ := 1 / (16 * k ^ 3) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  -- for large `n` the factor `3` is absorbed
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 3 by norm_num)
    (show (2 - δ) / (2 - δ / 2) < 1 by rw [div_lt_one (by linarith)]; linarith)
  have hq0 : 0 ≤ (2 - δ) / (2 - δ / 2) := div_nonneg (by linarith) (by linarith)
  have hq1 : (2 - δ) / (2 - δ / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  -- for small `n` not all subsets belong to the family
  set x : ℝ := 1 - (1 / 2) ^ (n₀ + 1) with hx
  have hx1 : x < 1 := by
    have : (0 : ℝ) < (1 / 2) ^ (n₀ + 1) := by positivity
    linarith
  have hx0 : 0 < x := by
    have : ((1 : ℝ) / 2) ^ (n₀ + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  refine ⟨max (2 - δ / 2) (2 * x ^ (1 / (n₀ + 1) : ℝ)), lt_max_of_lt_left (by linarith),
    max_lt (by linarith) ?_, fun n hn 𝓕 h => ?_⟩
  · have : x ^ (1 / (n₀ + 1) : ℝ) < 1 := Real.rpow_lt_one hx0.le hx1 (by positivity)
    linarith
  rcases le_or_gt n₀ n with hnn | hnn
  · refine le_trans ?_ (pow_le_pow_left₀ (by linarith) (le_max_left _ _) n)
    have h1 := card_le_of_sunflowerFree hk h
    rw [Fintype.card_fin, ← hδ] at h1
    refine h1.trans ?_
    have h2 := (pow_le_pow_of_le_one hq0 hq1 hnn).trans hn₀.le
    rw [div_pow, div_le_iff₀ (pow_pos (by linarith) n)] at h2
    linarith
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
    have h1 : (#𝓕 : ℝ) + 1 ≤ 2 ^ n := by
      have := h.card_add_one_le (by omega) (by rw [Fintype.card_fin]; omega)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h2 : x ≤ (x ^ (1 / (n₀ + 1) : ℝ)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      nth_rw 1 [← Real.rpow_one x]
      refine Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le ?_
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      have : (n : ℝ) < n₀ := by exact_mod_cast hnn
      linarith
    have h3 : (2 : ℝ) ^ n * (1 / 2) ^ (n₀ + 1) ≤ 1 := by
      calc (2 : ℝ) ^ n * (1 / 2) ^ (n₀ + 1) ≤ 2 ^ n * (1 / 2) ^ n := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 := by rw [← mul_pow]; norm_num
    calc (#𝓕 : ℝ) ≤ 2 ^ n * x := by rw [hx]; linarith
      _ ≤ 2 ^ n * (x ^ (1 / (n₀ + 1) : ℝ)) ^ n := by gcongr
      _ = _ := (mul_pow _ _ _).symm

/-- **Monochromatic sunflowers** (Section 5.1 of arXiv:2610.26686). If the subsets of a set with
`n > 32 k³ log (3 c)` elements are colored with `c` colors, then there is a sunflower of `k` sets
of the same color. -/
theorem exists_isSunflower_of_coloring (hk : 3 ≤ k) {κ : Type*} [Fintype κ] (γ : Finset α → κ)
    (hn : 32 * k ^ 3 * Real.log (3 * Fintype.card κ) < Fintype.card α) :
    ∃ 𝓢 : Finset (Finset α), #𝓢 = k ∧ IsSunflower 𝓢 ∧ ∀ A ∈ 𝓢, ∀ B ∈ 𝓢, γ A = γ B := by
  classical
  by_contra! hcon
  set n := Fintype.card α
  have hk0 : (0 : ℝ) < k := by positivity
  have hκ : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨γ ∅⟩
  have hκ' : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hκ
  set δ : ℝ := 1 / (16 * k ^ 3) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  -- the color classes are sunflower-free
  have h1 : ∀ i, (#{A | γ A = i} : ℝ) ≤ 3 * (2 - δ) ^ n := fun i =>
    card_le_of_sunflowerFree hk fun 𝓢 hS hc hsun => by
      obtain ⟨A, hA, B, hB, hAB⟩ := hcon 𝓢 hc hsun
      exact hAB ((mem_filter.1 (hS hA)).2.trans (mem_filter.1 (hS hB)).2.symm)
  have h2 : (2 : ℝ) ^ n ≤ Fintype.card κ * (3 * (2 - δ) ^ n) := by
    have h3 : Fintype.card (Finset α) = ∑ i, #{A | γ A = i} :=
      card_eq_sum_card_fiberwise (by simp)
    rw [Fintype.card_finset] at h3
    calc (2 : ℝ) ^ n = ∑ i, (#{A | γ A = i} : ℝ) := by exact_mod_cast h3
      _ ≤ ∑ _i : κ, 3 * (2 - δ) ^ n := sum_le_sum fun i _ => h1 i
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h3 : (2 - δ) ^ n ≤ 2 ^ n * Real.exp (-(n * (δ / 2))) := by
    rw [show -(n * (δ / 2)) = n * (-(δ / 2)) by ring, Real.exp_nat_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by linarith) ?_ n
    linarith [Real.add_one_le_exp (-(δ / 2))]
  have h4 : Real.exp (n * (δ / 2)) ≤ 3 * Fintype.card κ := by
    have h5 : (2 : ℝ) ^ n ≤ 2 ^ n * (3 * Fintype.card κ * Real.exp (-(n * (δ / 2)))) := by
      calc _ ≤ _ := h2
        _ ≤ Fintype.card κ * (3 * (2 ^ n * Real.exp (-(n * (δ / 2))))) := by gcongr
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_left ((mul_one _).le.trans h5) (by positivity)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at h6
    exact h6
  have h5 := (Real.le_log_iff_exp_le (by positivity)).2 h4
  rw [hδ] at h5
  have h6 : (n : ℝ) = 32 * k ^ 3 * (n * (1 / (16 * k ^ 3) / 2)) := by field_simp; ring
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 32 * k ^ 3)
  linarith

end Main

end TopComb
