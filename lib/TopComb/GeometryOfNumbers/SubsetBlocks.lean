module

public import TopComb.GeometryOfNumbers.SubsetWeightSums

/-!
# Blocks of a finite set that are marked by a subset

Let `T ⊆ S` be finite sets of natural numbers with the same largest element. The elements of `T`
divide `S` into blocks, where the block of `t ∈ T` consists of the elements `s ≤ t` of `S` that are
larger than all elements `t' < t` of `T`.

* `markedBlock S T t`, `blockWeight S T`: the blocks and the product of the numbers `1 / b!`, where
  `b` runs over the sizes of the blocks;
* `gapWeight_union_map`: the weight of a set that is cut into two parts;
* `sum_gapWeight_mul_blockWeight`: **the sum of `gapWeight S * blockWeight S T` over all sets `S`**
  with `T ⊆ S` and the largest element of `T` is `1`.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), proof of Proposition 4.2.
-/

@[expose] public section

open Finset

namespace TopComb.GeometryOfNumbers

variable {S T : Finset ℕ} {t p : ℕ}

/-- The block of `t` in `S`: the elements `s ≤ t` of `S` that are larger than all elements `t' < t`
of `T`. -/
def markedBlock (S T : Finset ℕ) (t : ℕ) : Finset ℕ :=
  S.filter fun s => s ≤ t ∧ ∀ t' ∈ T, t' < t → t' < s

/-- The product of the numbers `1 / b!` over the sizes `b` of the blocks of `S` that are marked by
the elements of `T`. -/
noncomputable def blockWeight (S T : Finset ℕ) : ℝ :=
  ∏ t ∈ T, ((markedBlock S T t).card.factorial : ℝ)⁻¹

private theorem sup_union_map (hS : S.sup (· + 1) = p) (U : Finset ℕ) :
    (S ∪ U.map (addLeftEmbedding p)).sup (· + 1) = p + U.sup (· + 1) := by
  rw [sup_union, hS, sup_map]
  refine le_antisymm (sup_le (Nat.le_add_right _ _) (Finset.sup_le fun u hu => ?_)) ?_
  · have := le_sup (f := (· + 1)) hu
    simp only [Function.comp_apply, addLeftEmbedding_apply] at this ⊢
    omega
  · rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨u, hu, h⟩ := exists_mem_eq_sup U hne (· + 1)
      rw [h]
      refine le_trans ?_ le_sup_right
      exact le_trans (by simp [add_assoc]) (le_sup (f := (· + 1) ∘ addLeftEmbedding p) hu)

/-- The weight of a set that is cut into two parts. -/
theorem gapWeight_union_map (hS : S.sup (· + 1) = p) (U : Finset ℕ) :
    gapWeight (S ∪ U.map (addLeftEmbedding p)) = gapWeight S * gapWeight U := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert m U hm ih =>
    have h1 : ∀ s ∈ S ∪ U.map (addLeftEmbedding p), s < p + m := fun s hs => by
      rcases mem_union.1 hs with h | h
      · have := le_sup (f := (· + 1)) h
        rw [hS] at this
        omega
      · obtain ⟨u, hu, rfl⟩ := mem_map.1 h
        have := hm u hu
        simpa using this
    rw [map_insert, union_insert, addLeftEmbedding_apply, gapWeight_insert h1, ih,
      sup_union_map hS, gapWeight_insert hm, mul_assoc]
    push_cast
    congr 3
    ring

/-- **The sum over all sets with a given marked subset.** For a set `T` with the largest element
`m - 1` (and `m = 0` for the empty set) the numbers `gapWeight S * blockWeight S T` of the sets `S`
with `T ⊆ S ⊆ {0, …, m - 1}` have the sum `1`. -/
theorem sum_gapWeight_mul_blockWeight (T : Finset ℕ) :
    ∑ S ∈ (range (T.sup (· + 1))).powerset with T ⊆ S, gapWeight S * blockWeight S T = 1 := by
  induction T using Finset.induction_on_max with
  | empty => simp [blockWeight]
  | insert t T ht ih =>
    set p := T.sup (· + 1)
    have hp : p ≤ t := Finset.sup_le fun s hs => ht s hs
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hp
    have hsup : (insert (p + b) T).sup (· + 1) = p + b + 1 := by
      rw [sup_insert]; exact sup_eq_left.2 (hp.trans (Nat.le_succ _))
    rw [hsup]
    have hlt : ∀ s ∈ T, s < p := fun s hs => le_sup (f := (· + 1)) hs
    have hsupS (S : Finset ℕ) (h1 : S ⊆ range p) (h2 : T ⊆ S) : S.sup (· + 1) = p :=
      le_antisymm (Finset.sup_le fun s hs => mem_range.1 (h1 hs)) (sup_mono h2)
    rw [← mul_one (1 : ℝ)]
    nth_rw 1 [← ih]
    rw [← sum_powerset_gapWeight_eq_one b, sum_mul_sum, ← sum_product']
    symm
    refine sum_nbij' (fun q => q.1 ∪ q.2.map (addLeftEmbedding p))
      (fun S => (S.filter (· < p), (range (b + 1)).filter fun u => p + u ∈ S)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨S, U⟩ h
      simp only [mem_product, mem_filter, mem_powerset] at h ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      refine ⟨union_subset (fun s hs => ?_) fun s hs => ?_, insert_subset ?_ ?_⟩
      · have := mem_range.1 (h1 hs); exact mem_range.2 (by omega)
      · obtain ⟨u, hu, rfl⟩ := mem_map.1 hs
        have := mem_range.1 (h3 hu)
        exact mem_range.2 (by rw [addLeftEmbedding_apply]; omega)
      · exact mem_union_right _ (mem_map.2 ⟨b, h4, rfl⟩)
      · exact h2.trans subset_union_left
    · intro S h
      simp only [mem_product, mem_filter, mem_powerset] at h ⊢
      refine ⟨⟨fun s hs => mem_range.2 (mem_filter.1 hs).2, fun s hs =>
        mem_filter.2 ⟨h.2 (mem_insert_of_mem hs), hlt s hs⟩⟩, filter_subset _ _, by simp,
        h.2 (mem_insert_self _ _)⟩
    · rintro ⟨S, U⟩ h
      simp only [mem_product, mem_filter, mem_powerset] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      refine Prod.ext (Finset.ext fun s => ?_) (Finset.ext fun u => ?_)
      · simp only [mem_filter, mem_union, mem_map, addLeftEmbedding_apply]
        refine ⟨?_, fun hs => ⟨Or.inl hs, mem_range.1 (h1 hs)⟩⟩
        rintro ⟨hs | ⟨u, _, rfl⟩, h5⟩
        · exact hs
        · omega
      · simp only [mem_filter, mem_union, mem_map, addLeftEmbedding_apply, Nat.add_left_cancel_iff,
          exists_eq_right]
        refine ⟨?_, fun hu => ⟨h3 hu, Or.inr hu⟩⟩
        rintro ⟨_, hu | hu⟩
        · have := mem_range.1 (h1 hu); omega
        · exact hu
    · intro S h
      simp only [mem_filter, mem_powerset] at h
      ext s
      simp only [mem_filter, mem_union, mem_map, addLeftEmbedding_apply, mem_range]
      constructor
      · rintro (hs | ⟨u, hu, rfl⟩)
        · exact hs.1
        · exact hu.2
      · intro hs
        have h1 := mem_range.1 (h.1 hs)
        rcases lt_or_ge s p with h2 | h2
        · exact Or.inl ⟨hs, h2⟩
        · exact Or.inr ⟨s - p, ⟨by omega, by rwa [Nat.add_sub_cancel' h2]⟩, by omega⟩
    · rintro ⟨S, U⟩ h
      simp only [mem_product, mem_filter, mem_powerset] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      have h5 : p + b ∉ T := fun h => by have := hlt _ h; omega
      have h6 : ∀ t ∈ T, markedBlock (S ∪ U.map (addLeftEmbedding p)) (insert (p + b) T) t =
          markedBlock S T t := fun t ht => by
        have h7 := hlt t ht
        ext s
        simp only [markedBlock, mem_filter, mem_union, mem_map, addLeftEmbedding_apply,
          mem_insert, forall_eq_or_imp]
        constructor
        · rintro ⟨hs | ⟨u, _, rfl⟩, h8, _, h9⟩
          · exact ⟨hs, h8, h9⟩
          · omega
        · rintro ⟨hs, h8, h9⟩
          exact ⟨Or.inl hs, h8, fun h => by omega, h9⟩
      have h7 : markedBlock (S ∪ U.map (addLeftEmbedding p)) (insert (p + b) T) (p + b) =
          U.map (addLeftEmbedding p) := by
        ext s
        simp only [markedBlock, mem_filter, mem_union, mem_insert, forall_eq_or_imp]
        constructor
        · rintro ⟨hs | hs, _, _, h9⟩
          · exfalso
            have h10 := mem_range.1 (h1 hs)
            have hne : T.Nonempty := by
              by_contra h
              have : p = 0 := by simp only [p]; rw [not_nonempty_iff_eq_empty.1 h]; rfl
              omega
            obtain ⟨t, ht, h11⟩ := exists_mem_eq_sup T hne (· + 1)
            have h12 : p = t + 1 := h11
            have := h9 t ht (by omega)
            omega
          · exact hs
        · intro hs
          refine ⟨Or.inr hs, ?_, fun h => absurd h (lt_irrefl _), fun t ht _ => ?_⟩ <;>
            obtain ⟨u, hu, rfl⟩ := mem_map.1 hs <;> rw [addLeftEmbedding_apply]
          · have := mem_range.1 (h3 hu); omega
          · have := hlt t ht; omega
      have h8 : blockWeight (S ∪ U.map (addLeftEmbedding p)) (insert (p + b) T) =
          (U.card.factorial : ℝ)⁻¹ * blockWeight S T := by
        rw [blockWeight, prod_insert h5, h7, card_map, blockWeight]
        congr 1
        exact prod_congr rfl fun t ht => by rw [h6 t ht]
      change gapWeight S * blockWeight S T * (gapWeight U / U.card.factorial) = _
      rw [gapWeight_union_map (hsupS S h1 h2), h8]
      ring

/-- The same sum over subsets of a larger interval. -/
theorem sum_gapWeight_mul_blockWeight_range {n : ℕ} (hT : T ⊆ range n) :
    ∑ S ∈ (range n).powerset with T ⊆ S ∧ ∀ s ∈ S, ∃ t ∈ T, s ≤ t,
      gapWeight S * blockWeight S T = 1 := by
  rw [← sum_gapWeight_mul_blockWeight T]
  refine sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨_, h2, h3⟩
    refine ⟨fun s hs => ?_, h2⟩
    obtain ⟨t, ht, hst⟩ := h3 s hs
    exact mem_range.2 ((Nat.lt_succ_of_le hst).trans_le (le_sup (f := (· + 1)) ht))
  · rintro ⟨h1, h2⟩
    have h3 : ∀ s ∈ S, ∃ t ∈ T, s ≤ t := fun s hs => by
      have h4 := mem_range.1 (h1 hs)
      obtain ⟨t, ht, h5⟩ := (Finset.lt_sup_iff).1 h4
      exact ⟨t, ht, Nat.lt_succ_iff.1 h5⟩
    refine ⟨fun s hs => ?_, h2, h3⟩
    obtain ⟨t, ht, h4⟩ := h3 s hs
    exact mem_range.2 (h4.trans_lt (mem_range.1 (hT ht)))

end TopComb.GeometryOfNumbers
