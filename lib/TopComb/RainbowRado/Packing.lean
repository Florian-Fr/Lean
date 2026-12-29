module

public import TopComb.RainbowRado.Basic

/-! # Equinumerous colorings from a partition with many singleton parts -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset

variable {α : Type*} [DecidableEq α] {k n L : ℕ}

/-- Assign each fiber of `f` to one color, with capacity `n`. Reserve the singleton
fibers in `R` for the end. -/
theorem pack (hk : 0 < k) (hL : L ≤ n) (f : ℕ → α) (R s : Finset ℕ)
    (hs : #s ≤ k * n) (hr : #(s \ R) ≤ k * (n - L))
    (hb : ∀ x ∈ s, #{y ∈ s | f y = f x} ≤ L)
    (hu : ∀ x ∈ s, x ∈ R → ∀ y ∈ s, f y = f x → y = x) :
    ∃ c : ℕ → Fin k, (∀ i, #{x ∈ s | c x = i} ≤ n) ∧
      ∀ x ∈ s, ∀ y ∈ s, f x = f y → c x = c y := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    obtain ⟨x, hx, hxs⟩ : ∃ x ∈ s, #s ≤ k * (n - L) ∨ x ∈ R := by
      by_cases h : #s ≤ k * (n - L)
      · exact ⟨_, hne.choose_spec, .inl h⟩
      by_contra! h'
      exact h ((card_le_card (show s ⊆ s \ R from fun i hi =>
        mem_sdiff.mpr ⟨hi, (h' _ hi).2⟩)).trans hr)
    let b := {y ∈ s | f y = f x}
    let t := s \ b
    have hxb : x ∈ b := mem_filter.mpr ⟨hx, rfl⟩
    have ht : t ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 hxb⟩
    obtain ⟨c, hc, hcc⟩ := ih t ht ((card_le_card ht.1).trans hs)
      ((card_le_card (sdiff_subset_sdiff ht.1 (Subset.refl _))).trans hr)
      (fun y hy => (card_le_card (filter_subset_filter _ ht.1)).trans (hb y (ht.1 hy)))
      (fun y hy hyR z hz => hu y (ht.1 hy) hyR z (ht.1 hz))
    have htlt : #t < #(univ : Finset (Fin k)) * (n - #b + 1) := by
      rw [card_univ, Fintype.card_fin]
      have hlt := card_lt_card ht
      rcases hxs with h | h
      · exact lt_of_lt_of_le (hlt.trans_le h)
          (Nat.mul_le_mul_left _ (by have : #b ≤ L := hb x hx; omega))
      · have hb1 : #b ≤ 1 := card_le_one.mpr fun y hy z hz =>
          (hu x hx h _ (mem_filter.mp hy).1 (mem_filter.mp hy).2).trans
            (hu x hx h _ (mem_filter.mp hz).1 (mem_filter.mp hz).2).symm
        exact (hlt.trans_le hs).trans_le (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨j, -, hj⟩ := exists_card_fiber_lt_of_card_lt_mul (f := c) htlt
    let g := fun y => if f y = f x then j else c y
    have hg (i) : {y ∈ s | g y = i} ⊆ {y ∈ t | c y = i} ∪ (if i = j then b else ∅) := by
      intro y hy
      obtain ⟨hy, he⟩ := mem_filter.mp hy
      by_cases he' : f y = f x
      · have : i = j := by simpa [g, he'] using he.symm
        exact mem_union_right _ (by simpa [this, b] using And.intro hy he')
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
          ⟨hy, fun h => he' (mem_filter.mp h).2⟩, by simpa [g, he'] using he⟩)
    refine ⟨g, fun i => (card_le_card (hg i)).trans ((card_union_le _ _).trans ?_), ?_⟩
    · split
      · subst i
        have : #b ≤ L := hb x hx
        omega
      · simpa using hc i
    · intro y hy z hz h
      simp only [g, h]
      split
      · rfl
      · rename_i hn
        exact hcc _ (mem_sdiff.mpr ⟨hy, fun hb' => hn (h.symm.trans (mem_filter.mp hb').2)⟩)
          _ (mem_sdiff.mpr ⟨hz, fun hb' => hn (mem_filter.mp hb').2⟩) h

/-- If all `k` classes have size at most `n` on `[kn]`, they have equal size. -/
theorem equitable_of_le {c : ℕ → Fin k} (h : ∀ i, #(part (k * n) c i) ≤ n) :
    Equitable n c := by
  have he : ∑ i, #(part (k * n) c i) = ∑ _i : Fin k, n := by
    unfold part
    rw [← card_eq_sum_card_fiberwise (f := c) (fun _ _ => mem_univ _)]
    simp [Nat.card_Icc]
  exact fun i => (sum_eq_sum_iff_of_le (fun j _ => h j)).mp he i (mem_univ i)

end TopComb.RainbowRado
