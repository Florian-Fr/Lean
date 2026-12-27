module

public import TopComb.Pseudolines.WiringDiagrams

/-!
# Exchanges of neighbours in a wiring diagram

In a simple arrangement of pseudolines every crossing belongs to one pair. In the wiring diagram of
such an arrangement two neighbouring wires are exchanged at each crossing, and nothing else changes.
So a simple arrangement of `n` pseudolines is described by a sequence of `n (n - 1) / 2` adjacent
transpositions, one for each pair of pseudolines.

## Main results

* `Pseudolines.exchange_of_isSimple`: **the exchange at a crossing**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

public section

open Set

namespace TopComb.Pseudolines

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {i j : ι} {ε : ℝ}

/-- **A simple arrangement as a sequence of exchanges of neighbours.** In a wiring diagram as in
`exists_wiringDiagram` that is simple, for `i < j`, the pseudolines `i` and `j` have the heights `m`
and `m + 1` immediately before the neighbourhood of their crossing, and `m + 1` and `m` after it.
The order of any other pair of pseudolines is the same before and after it. -/
theorem exchange_of_isSimple {g : ι → ℝ → ℝ} (hg : IsPseudolineArrangement g) (hs : IsSimple g)
    (hε : 0 < ε)
    (hheight : ∀ i x, (∀ j, j ≠ i → ε ≤ |x - crossing g i j|) → g i x = {j | g j x < g i x}.ncard)
    (hsame : ∀ i j k l, i ≠ j → k ≠ l → crossing g i j = crossing g k l →
      g i (crossing g i j) = g k (crossing g k l))
    (hgap : ∀ i j k l, i ≠ j → k ≠ l → crossing g i j ≠ crossing g k l →
      2 * ε ≤ |crossing g i j - crossing g k l|) (hij : i < j) :
    (∃ m : ℕ, g i (crossing g i j - ε) = m ∧ g j (crossing g i j - ε) = m + 1 ∧
      g i (crossing g i j + ε) = m + 1 ∧ g j (crossing g i j + ε) = m) ∧
    ∀ k l, k < l → (k, l) ≠ (i, j) →
      (g k (crossing g i j - ε) < g l (crossing g i j - ε) ↔
        g k (crossing g i j + ε) < g l (crossing g i j + ε)) := by
  set c := crossing g i j with hc
  -- the crossings of other pairs are far away
  have hne : ∀ k l, k < l → (k, l) ≠ (i, j) → crossing g k l ≠ c := by
    intro k l hkl hp h
    have h1 := hsame k l i j hkl.ne hij.ne h
    have h2 : ∀ m, m ≠ i → g m c = g i c → m = j := fun m hm h3 => by
      by_contra hmj
      exact hs.crossing_ne hg hm.symm hij.ne hmj ((hg.eq_iff hm.symm).1 h3.symm).symm
    have h3 : g k c = g i c := by rw [← h, h1, h]
    have h4 : g l c = g i c := by
      rw [← h3, ← h]
      exact (hg.apply_crossing hkl).symm
    rcases eq_or_ne k i with rfl | hk
    · exact hp (by rw [h2 l hkl.ne' h4])
    · have h5 := h2 k hk h3
      rcases eq_or_ne l i with rfl | hl
      · exact absurd (h5 ▸ hkl) hij.not_gt
      · exact hkl.ne (h5.trans (h2 l hl h4).symm)
  have hfar : ∀ k l, k < l → (k, l) ≠ (i, j) → 2 * ε ≤ |crossing g k l - c| := fun k l hkl hp =>
    hgap k l i j hkl.ne hij.ne (hne k l hkl hp)
  have hord : ∀ k l, k < l → (k, l) ≠ (i, j) → (g k (c - ε) < g l (c - ε) ↔
      g k (c + ε) < g l (c + ε)) := by
    intro k l hkl hp
    rw [hg.lt_iff hkl, hg.lt_iff hkl]
    rcases le_abs.1 (hfar k l hkl hp) with h | h
    · exact iff_of_true (by linarith) (by linarith)
    · exact iff_of_false (by linarith) (by linarith)
  have hfar' : ∀ k l, k ≠ l → ({k, l} : Set ι) ≠ {i, j} → 2 * ε ≤ |crossing g k l - c| := by
    intro k l hkl hp
    rcases hkl.lt_or_gt with h | h
    · exact hfar k l h fun h1 => hp (by rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2])
    · rw [crossing_comm]
      exact hfar l k h fun h1 => hp (by rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, pair_comm])
  have hclear : ∀ k ∈ ({i, j} : Set ι), ∀ x ∈ ({c - ε, c + ε} : Set ℝ), ∀ l, l ≠ k →
      ε ≤ |x - crossing g k l| := by
    intro k hk x hx l hl
    by_cases hp : ({k, l} : Set ι) = {i, j}
    · have h1 : crossing g k l = c := by
        rcases pair_eq_pair_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact crossing_comm _ _ _
      rcases hx with rfl | rfl <;> rw [h1] <;> simp [abs_of_pos hε]
    · have h1 := hfar' k l hl.symm hp
      rcases hx with rfl | rfl <;> rcases le_abs.1 h1 with h2 | h2 <;> refine le_abs.2 ?_
      · exact .inr (by linarith)
      · exact .inl (by linarith)
      · exact .inr (by linarith)
      · exact .inl (by linarith)
  -- a third pseudoline is on the same side of `i` and `j`, before and after the crossing
  have hside : ∀ l, l ≠ i → l ≠ j → ∀ x ∈ Icc (c - ε) (c + ε), (g l x < g i x ↔ g l x < g j x) ∧
      (g l x < g i x ↔ g l c < g i c) := by
    intro l hli hlj x hx
    have key : ∀ k ∈ ({i, j} : Set ι), (g l x < g k x ↔ g l c < g k c) := by
      intro k hk
      have hlk : l ≠ k := by rcases hk with rfl | rfl <;> assumption
      have h1 := hfar' l k hlk fun h => by
        have h2 : l ∈ ({i, j} : Set ι) := h ▸ mem_insert _ _
        rcases h2 with h2 | h2
        · exact hli h2
        · exact hlj h2
      rcases hlk.lt_or_gt with h2 | h2
      · rw [hg.lt_iff h2, hg.lt_iff h2]
        rcases le_abs.1 h1 with h | h
        · exact iff_of_true (by linarith [hx.2]) (by linarith)
        · exact iff_of_false (by linarith [hx.1]) (by linarith)
      · rw [crossing_comm] at h1
        rw [hg.gt_iff h2, hg.gt_iff h2]
        rcases le_abs.1 h1 with h | h
        · exact iff_of_false (by linarith [hx.2]) (by linarith)
        · exact iff_of_true (by linarith [hx.1]) (by linarith)
    refine ⟨?_, key i (.inl rfl)⟩
    rw [key i (.inl rfl), key j (.inr rfl), hc, ← hg.apply_crossing hij]
  have hset : ∀ x ∈ Icc (c - ε) (c + ε), ∀ k ∈ ({i, j} : Set ι), {l | g l x < g k x} \ {i, j} =
      {l | g l c < g i c} \ {i, j} := by
    intro x hx k hk
    ext l
    simp only [mem_sdiff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or]
    refine and_congr_left fun hl => ?_
    obtain ⟨h1, h2⟩ := hside l hl.1 hl.2 x hx
    rcases hk with rfl | rfl
    · exact h2
    · exact h1.symm.trans h2
  have hlow : ∀ x ∈ ({c - ε, c + ε} : Set ℝ), ∀ k ∈ ({i, j} : Set ι), ∀ l ∈ ({i, j} : Set ι),
      g k x < g l x → g k x = ({l | g l c < g i c} \ {i, j} : Set ι).ncard ∧
        g l x = ({l | g l c < g i c} \ {i, j} : Set ι).ncard + 1 := by
    intro x hx k hk l hl hkl
    have hx' : x ∈ Icc (c - ε) (c + ε) := by
      rcases hx with rfl | rfl <;> constructor <;> linarith
    have hkl' : k ≠ l := fun h => hkl.ne (by rw [h])
    have hp : ({i, j} : Set ι) = {k, l} := by
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
      · exact absurd rfl hkl'
      · rfl
      · exact pair_comm _ _
      · exact absurd rfl hkl'
    have h1 : {m | g m x < g k x} = {l | g l c < g i c} \ {i, j} := by
      rw [← hset x hx' k hk, eq_comm, sdiff_eq_left]
      refine disjoint_left.2 fun m hm hm' => ?_
      rw [hp] at hm'
      rcases hm' with rfl | rfl
      · exact lt_irrefl (g m x) hm
      · exact hkl.asymm hm
    have h2 : {m | g m x < g l x} = insert k ({l | g l c < g i c} \ {i, j}) := by
      rw [← hset x hx' l hl]
      ext m
      simp only [mem_ofPred_eq, mem_insert_iff, mem_sdiff, hp, mem_singleton_iff, not_or]
      constructor
      · intro hm
        exact or_iff_not_imp_left.2 fun h3 => ⟨hm, h3, fun h4 => lt_irrefl _ (h4 ▸ hm)⟩
      · rintro (rfl | h3)
        · exact hkl
        · exact h3.1
    refine ⟨by rw [hheight k x (hclear k hk x hx), h1], ?_⟩
    rw [hheight l x (hclear l hl x hx), h2,
      ncard_insert_of_notMem (notMem_sdiff_of_mem hk) (toFinite _)]
    push_cast
    rfl
  refine ⟨⟨({l | g l c < g i c} \ {i, j} : Set ι).ncard, ?_⟩, hord⟩
  obtain ⟨h1, h2⟩ := hlow (c - ε) (.inl rfl) i (.inl rfl) j (.inr rfl)
    (hg.lt_of_lt hij (by linarith))
  obtain ⟨h3, h4⟩ := hlow (c + ε) (.inr rfl) j (.inr rfl) i (.inl rfl)
    (hg.lt_of_gt hij (by linarith))
  exact ⟨h1, h2, h4, h3⟩

end TopComb.Pseudolines
