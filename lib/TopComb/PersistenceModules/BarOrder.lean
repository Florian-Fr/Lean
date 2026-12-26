module

public import TopComb.PersistenceModules.BarMatching
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.Bounds

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# An order on the intervals of the real line

For `δ ≥ 0`, `Shifts δ S T` says that the interval `T` begins at most `δ` after `S` begins and ends
at most `δ` after `S` ends. If there is a nonzero morphism from the interval module of `S` to the
interval module of `T` shifted by `δ`, then `Shifts δ S T` holds.

`barKey S` is an element of a linearly ordered set that measures the sum of the two end points of
`S`, with a tie-break for the kind of the end points and a convention for unbounded intervals. It
has two properties (after H. B. Bjerkevik, *On the stability of interval decomposable persistence
modules*, arXiv:1609.02086), for intervals `S`, `T`, `U` with `Shifts δ S T`, `Shifts δ T U` and
`barKey S ≤ barKey U`:

* `isClose_or_isClose`: `T` is `δ`-close to `S` or to `U`;
* `exists_mem_add_mem`: if `S` and `U` are not `δ`-short, then there is a `t ∈ S` with
  `t + 2δ ∈ U`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical Pointwise

namespace TopComb.PersistenceModules

section OrderedGroup

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {a b c d x y z : G}

private theorem neg_le_neg_add (h : a ≤ b + d) : -b ≤ -a + d := by
  rw [neg_add_eq_sub, le_sub_iff_add_le', ← sub_eq_add_neg, sub_le_iff_le_add']
  exact h

private theorem neg_add_lt_neg (h : a + d < b) : -b + d < -a := by
  rw [neg_add_eq_sub, sub_lt_iff_lt_add', ← sub_eq_add_neg, lt_sub_iff_add_lt']
  exact h


private theorem lt_of_le_add (h : b ≤ a + d) (h' : c + d < b) : c < a :=
  lt_of_add_lt_add_right (h'.trans_le h)

/-- Two decreases by more than `d` of one end point outweigh two increases by at most `d` of the
other. -/
private theorem add_lt_add_of_shift (h : b + d < a) (h' : c + d < b) (h₁ : y ≤ x + d)
    (h₂ : z ≤ y + d) : c + z < a + x := by
  have h3 : c + d + d < a := (add_lt_add_left h' d).trans h
  have h4 : z ≤ x + d + d := h₂.trans (add_le_add_left h₁ d)
  have h5 : c + d + d + z < a + (x + d + d) := add_lt_add_of_lt_of_le h3 h4
  rw [show c + d + d + z = c + z + (d + d) by abel,
    show a + (x + d + d) = a + x + (d + d) by abel] at h5
  exact lt_of_add_lt_add_right h5

private theorem lt_of_shift_shift (hd : 0 ≤ d) (h : b + d < a) (h' : c + d < b) : c < a :=
  ((le_add_of_nonneg_right hd).trans_lt h').trans ((le_add_of_nonneg_right hd).trans_lt h)

end OrderedGroup

variable {δ ε : ℝ} {S T U : Set ℝ}

/-- The set `T` begins at most `δ` after `S` begins and ends at most `δ` after `S` ends. -/
def Shifts (δ : ℝ) (S T : Set ℝ) : Prop :=
  (∀ s ∈ S, ∃ t ∈ T, t ≤ s + δ) ∧ ∀ t ∈ T, ∃ s ∈ S, t ≤ s + δ

theorem Shifts.trans (h : Shifts δ S T) (h' : Shifts ε T U) : Shifts (δ + ε) S U := by
  constructor
  · intro s hs
    obtain ⟨t, ht, hst⟩ := h.1 s hs
    obtain ⟨u, hu, htu⟩ := h'.1 t ht
    exact ⟨u, hu, by linarith⟩
  · intro u hu
    obtain ⟨t, ht, htu⟩ := h'.2 u hu
    obtain ⟨s, hs, hst⟩ := h.2 t ht
    exact ⟨s, hs, by linarith⟩

/-- Two intervals are `δ`-close if each begins and ends at most `δ` after the other. -/
theorem isClose_of_shifts (hδ : 0 ≤ δ) (hS : S.OrdConnected) (hT : T.OrdConnected)
    (h : Shifts δ S T) (h' : Shifts δ T S) : IsClose δ S T := by
  have aux {S T : Set ℝ} (hT : T.OrdConnected) (h : Shifts δ S T) (h' : Shifts δ T S) :
      ∀ s ∈ S, ∃ t ∈ T, |s - t| ≤ δ := by
    intro s hs
    obtain ⟨t, ht, h1⟩ := h.1 s hs
    obtain ⟨u, hu, h2⟩ := h'.2 s hs
    by_cases h3 : s - δ ≤ t
    · exact ⟨t, ht, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨s - δ, hT.out ht hu ⟨by linarith, by linarith⟩, by simp [abs_of_nonneg hδ]⟩
  exact ⟨aux hT h h', fun t ht ↦ (aux hS h' h t ht).imp fun s hs ↦
    ⟨hs.1, abs_sub_comm s t ▸ hs.2⟩⟩

/-- The lower end point of a set that is bounded below, with a second entry that tells whether it
belongs to the set. -/
def lowerEnd (S : Set ℝ) : ℝ ×ₗ ℤ := toLex (sInf S, if sInf S ∈ S then 0 else 1)

/-- The upper end point of a set that is bounded above, with a second entry that tells whether it
belongs to the set. -/
def upperEnd (S : Set ℝ) : ℝ ×ₗ ℤ := -lowerEnd (-S)

/-- The number `δ` as a translation of end points. -/
def shiftEnd (δ : ℝ) : ℝ ×ₗ ℤ := toLex (δ, 0)

theorem shiftEnd_nonneg (hδ : 0 ≤ δ) : 0 ≤ shiftEnd δ := by
  rw [show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, shiftEnd, Prod.Lex.toLex_le_toLex]
  exact hδ.lt_or_eq.imp id fun h ↦ ⟨h, le_rfl⟩

theorem lowerEnd_le (hT : BddBelow T) (hS : S.Nonempty)
    (h : ∀ s ∈ S, ∃ t ∈ T, t ≤ s + δ) : lowerEnd T ≤ lowerEnd S + shiftEnd δ := by
  rw [lowerEnd, lowerEnd, shiftEnd, ← toLex_add, Prod.mk_add_mk, Prod.Lex.toLex_le_toLex]
  have hle : sInf T ≤ sInf S + δ := by
    rw [← sub_le_iff_le_add]
    refine le_csInf hS fun s hs ↦ ?_
    obtain ⟨t, ht, hts⟩ := h s hs
    linarith [csInf_le hT ht]
  refine hle.lt_or_eq.imp id fun heq ↦ ⟨heq, ?_⟩
  by_cases hmem : sInf S ∈ S
  · obtain ⟨t, ht, hts⟩ := h _ hmem
    have : t = sInf T := le_antisymm (hts.trans heq.ge) (csInf_le hT ht)
    simp [hmem, this ▸ ht]
  · dsimp only
    rw [ite_eq_right hmem]
    split_ifs <;> simp

theorem lowerEnd_add_lt (hT : BddBelow T) (hS : S.Nonempty)
    (h : ∃ t ∈ T, ∀ s ∈ S, t + δ < s) : lowerEnd T + shiftEnd δ < lowerEnd S := by
  rw [lowerEnd, lowerEnd, shiftEnd, ← toLex_add, Prod.mk_add_mk, Prod.Lex.toLex_lt_toLex]
  obtain ⟨t, ht, hts⟩ := h
  have h1 : t + δ ≤ sInf S := le_csInf hS fun s hs ↦ (hts s hs).le
  have h2 : sInf T ≤ t := csInf_le hT ht
  have hle : sInf T + δ ≤ sInf S := by linarith
  refine hle.lt_or_eq.imp id fun heq ↦ ⟨heq, ?_⟩
  have h3 : t = sInf T := by linarith
  have h4 : sInf S ∉ S := fun h ↦ absurd (hts _ h) (by linarith)
  simp [← h3, ht, h4]

theorem upperEnd_le (hT : T.Nonempty) (hS' : BddAbove S)
    (h : ∀ t ∈ T, ∃ s ∈ S, t ≤ s + δ) : upperEnd T ≤ upperEnd S + shiftEnd δ := by
  have := lowerEnd_le (T := -S) (S := -T) (δ := δ) (bddBelow_neg.2 hS') hT.neg
    fun t ht ↦ by
      obtain ⟨s, hs, hts⟩ := h (-t) ht
      exact ⟨-s, by simpa using hs, by linarith⟩
  exact neg_le_neg_add this

theorem upperEnd_add_lt (hT : T.Nonempty) (hS' : BddAbove S)
    (h : ∃ s ∈ S, ∀ t ∈ T, t + δ < s) : upperEnd T + shiftEnd δ < upperEnd S := by
  have := lowerEnd_add_lt (T := -S) (S := -T) (δ := δ) (bddBelow_neg.2 hS') hT.neg
    (by
      obtain ⟨s, hs, hst⟩ := h
      exact ⟨-s, by simpa using hs, fun t ht ↦ by linarith [hst (-t) ht]⟩)
  exact neg_add_lt_neg this

/-- The number of the infinite ends of an interval, where the lower end counts negatively. -/
def barType (S : Set ℝ) : ℕ := (if BddBelow S then 1 else 0) + if BddAbove S then 0 else 1

/-- The key of an interval of the real line: its type, and the sum of its finite end points. -/
def barKey (S : Set ℝ) : ℕ ×ₗ (ℝ ×ₗ ℤ) :=
  toLex (barType S, (if BddBelow S then lowerEnd S else 0) + if BddAbove S then upperEnd S else 0)

theorem Shifts.bddBelow (h : Shifts δ S T) (hT : BddBelow T) : BddBelow S := by
  obtain ⟨c, hc⟩ := hT
  refine ⟨c - δ, fun s hs ↦ ?_⟩
  obtain ⟨t, ht, hts⟩ := h.1 s hs
  linarith [hc ht]

theorem Shifts.bddAbove (h : Shifts δ S T) (hS : BddAbove S) : BddAbove T := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c + δ, fun t ht ↦ ?_⟩
  obtain ⟨s, hs, hts⟩ := h.2 t ht
  linarith [hc hs]

/-- If `barKey S ≤ barKey U` and `U` is a shift of `S`, then `S` and `U` are bounded on the same
sides, and the sum of the finite end points of `U` is at least that of `S`. -/
theorem Shifts.of_barKey_le (h : Shifts δ S U) (hle : barKey S ≤ barKey U) :
    (BddBelow S ↔ BddBelow U) ∧ (BddAbove S ↔ BddAbove U) ∧
      (if BddBelow S then lowerEnd S else 0) + (if BddAbove S then upperEnd S else 0) ≤
        (if BddBelow U then lowerEnd U else 0) + if BddAbove U then upperEnd U else 0 := by
  rw [barKey, barKey, Prod.Lex.toLex_le_toLex] at hle
  have h1 := h.bddBelow
  have h2 := h.bddAbove
  have h3 : (BddBelow S ↔ BddBelow U) ∧ (BddAbove S ↔ BddAbove U) := by
    have h4 : barType S ≤ barType U := hle.elim le_of_lt fun h ↦ h.1.le
    simp only [barType] at h4
    by_cases hS : BddBelow S <;> by_cases hU : BddBelow U <;> by_cases hS' : BddAbove S <;>
      by_cases hU' : BddAbove U <;> simp_all
  refine ⟨h3.1, h3.2, hle.elim (fun h ↦ absurd h ?_) fun h ↦ h.2⟩
  simp [barType, h3.1, h3.2]

/-- An interval between `S` and `U` is close to one of them if the key of `S` is at most that of
`U`. -/
theorem isClose_or_isClose (hδ : 0 ≤ δ) (hS : S.OrdConnected) (hT : T.OrdConnected)
    (hU : U.OrdConnected) (hSne : S.Nonempty) (hTne : T.Nonempty) (hUne : U.Nonempty)
    (h : Shifts δ S T) (h' : Shifts δ T U) (hle : barKey S ≤ barKey U) :
    IsClose δ S T ∨ IsClose δ T U := by
  by_contra hcon
  push Not at hcon
  have h1 : ¬ Shifts δ T S := fun h1 ↦ hcon.1 (isClose_of_shifts hδ hS hT h h1)
  have h2 : ¬ Shifts δ U T := fun h2 ↦ hcon.2 (isClose_of_shifts hδ hT hU h' h2)
  obtain ⟨hb, ha, hsum⟩ := (h.trans h').of_barKey_le hle
  have hbT : BddBelow S ↔ BddBelow T := ⟨fun hx ↦ h'.bddBelow (hb.1 hx), h.bddBelow⟩
  have haT : BddAbove S ↔ BddAbove T := ⟨h.bddAbove, fun hx ↦ ha.2 (h'.bddAbove hx)⟩
  have hd := shiftEnd_nonneg hδ
  simp only [Shifts, not_and_or] at h1 h2
  push Not at h1 h2
  -- the strict inequalities, in terms of end points
  have hl (hSb : BddBelow S) : lowerEnd T ≤ lowerEnd S + shiftEnd δ ∧
      lowerEnd U ≤ lowerEnd T + shiftEnd δ :=
    ⟨lowerEnd_le (hbT.1 hSb) hSne h.1, lowerEnd_le (hb.1 hSb) hTne h'.1⟩
  have hr (hSa : BddAbove S) : upperEnd T ≤ upperEnd S + shiftEnd δ ∧
      upperEnd U ≤ upperEnd T + shiftEnd δ :=
    ⟨upperEnd_le hTne hSa h.2, upperEnd_le hUne (haT.1 hSa) h'.2⟩
  have h1' : (BddBelow S ∧ lowerEnd T + shiftEnd δ < lowerEnd S) ∨
      (BddAbove S ∧ upperEnd T + shiftEnd δ < upperEnd S) := by
    rcases h1 with ⟨t, ht, h1⟩ | ⟨s, hs, h1⟩
    · have hSb : BddBelow S := ⟨t + δ, fun s hs ↦ (h1 s hs).le⟩
      exact Or.inl ⟨hSb, lowerEnd_add_lt (hbT.1 hSb) hSne ⟨t, ht, h1⟩⟩
    · have hTa : BddAbove T := ⟨s - δ, fun t ht ↦ by linarith [h1 t ht]⟩
      exact Or.inr ⟨haT.2 hTa, upperEnd_add_lt hTne (haT.2 hTa) ⟨s, hs, h1⟩⟩
  have h2' : (BddBelow S ∧ lowerEnd U + shiftEnd δ < lowerEnd T) ∨
      (BddAbove S ∧ upperEnd U + shiftEnd δ < upperEnd T) := by
    rcases h2 with ⟨t, ht, h1⟩ | ⟨s, hs, h1⟩
    · have hTb : BddBelow T := ⟨t + δ, fun s hs ↦ (h1 s hs).le⟩
      exact Or.inl ⟨hbT.2 hTb,
        lowerEnd_add_lt (hb.1 (hbT.2 hTb)) hTne ⟨t, ht, h1⟩⟩
    · have hUa : BddAbove U := ⟨s - δ, fun t ht ↦ by linarith [h1 t ht]⟩
      exact Or.inr ⟨ha.2 hUa, upperEnd_add_lt hUne (haT.1 (ha.2 hUa)) ⟨s, hs, h1⟩⟩
  refine absurd hsum (not_le.2 ?_)
  simp only [← hb, ← ha]
  rcases h1' with ⟨hSb, h1⟩ | ⟨hSa, h1⟩ <;> rcases h2' with ⟨hSb', h2⟩ | ⟨hSa', h2⟩
  · by_cases hSa : BddAbove S
    · simp only [hSb, hSa, ite_true]
      exact add_lt_add_of_shift h1 h2 (hr hSa).1 (hr hSa).2
    · simpa only [hSb, hSa, ite_true, ite_false, add_zero] using lt_of_shift_shift hd h1 h2
  · simp only [hSb, hSa', ite_true]
    exact add_lt_add ((hl hSb).2.trans_lt h1) (lt_of_le_add (hr hSa').1 h2)
  · simp only [hSb', hSa, ite_true]
    exact add_lt_add (lt_of_le_add (hl hSb').1 h2) ((hr hSa).2.trans_lt h1)
  · by_cases hSb : BddBelow S
    · simp only [hSb, hSa, ite_true]
      rw [add_comm (lowerEnd U), add_comm (lowerEnd S)]
      exact add_lt_add_of_shift h1 h2 (hl hSb).1 (hl hSb).2
    · simpa only [hSb, hSa, ite_true, ite_false, zero_add] using lt_of_shift_shift hd h1 h2

/-- If `S` and `U` are not `δ`-short and the key of `S` is at most that of its shift `U`, then the
canonical morphism from the interval module of `S` to the interval module of `U`, shifted by `2δ`,
is not zero: there is a `t ∈ S` with `t + 2δ ∈ U`. -/
theorem exists_mem_add_mem (hU : U.OrdConnected) (hS : ¬ IsShort δ S)
    (hU' : ¬ IsShort δ U) (h : Shifts (δ + δ) S U) (hle : barKey S ≤ barKey U) :
    ∃ t ∈ S, t + δ + δ ∈ U := by
  by_contra hcon
  push Not at hcon
  simp only [IsShort] at hS hU'
  push Not at hS hU'
  obtain ⟨v, hv, hv'⟩ := hS
  obtain ⟨u, hu, hu'⟩ := hU'
  have hlt : ∀ s ∈ S, ∀ x ∈ U, x < s + δ + δ := by
    intro s hs x hx
    by_contra hxs
    obtain ⟨y, hy, hys⟩ := h.1 s hs
    exact hcon s hs (hU.out hy hx ⟨by linarith, not_lt.1 hxs⟩)
  obtain ⟨hb, ha, hsum⟩ := h.of_barKey_le hle
  have h1 : ∀ s ∈ S, u + 0 < s := fun s hs ↦ by linarith [hlt s hs _ hu']
  have h2 : ∀ x ∈ U, x + 0 < v + δ + δ := fun x hx ↦ by linarith [hlt v hv x hx]
  have hSb : BddBelow S := ⟨u, fun s hs ↦ by linarith [h1 s hs]⟩
  have hUa : BddAbove U := ⟨v + δ + δ, fun x hx ↦ by linarith [h2 x hx]⟩
  have h3 := lowerEnd_add_lt (hb.1 hSb) ⟨v, hv⟩ ⟨u, hu, h1⟩
  have h4 := upperEnd_add_lt ⟨u, hu⟩ (ha.2 hUa) ⟨_, hv', h2⟩
  have h0 := shiftEnd_nonneg (le_refl (0 : ℝ))
  simp only [hSb, hb.1 hSb, hUa, ha.2 hUa, ite_true] at hsum
  exact hsum.not_gt (add_lt_add ((le_add_of_nonneg_right h0).trans_lt h3)
    ((le_add_of_nonneg_right h0).trans_lt h4))

end TopComb.PersistenceModules
