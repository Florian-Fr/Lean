module

public import TopComb.FairDivision.EnvyFreeUpToOne
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.SuccPred.Nat

/-!
# Flipping sequences of bisections

Let `a 0, …, a (m - 1)` and `b 0, …, b (m - 1)` be `2 m` different elements (`IsFlipMatching`).
The flipping sequence consists of the bisections of the set of these elements into the sets
`flipSet m a b i`, which contains `b j` for `j < i` and `a j` for `i ≤ j < m`, and the
complementary sets `flipSet m b a i`. From one bisection to the next one the elements `a i` and `b
i` change sides, and the last bisection is the first one with the two sets exchanged.

* `IsFlipMatching.exists_isEF1`: some bisection of a flipping sequence is envy-free up to one
  element.
* `IsFlipMatching.exists_mem_Icc`: **discrete Darboux property**: if in one bisection of a flipping
  sequence both sets have at most the value `q` after the removal of the most valuable element, and
  in one bisection both sets have at least the value `q`, then both properties hold for one
  bisection.

## References

* N. Alon, Z. Grabarz, J. Grytczuk, M. Więcławska, *Fair splitting of necklaces with valued beads*,
  arXiv:2612.09956, Lemmas 4.1 and 4.4.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.FairDivision

variable {X : Type*} [DecidableEq X] {v : X → ℝ}

/-! ### Flipping sequences -/

/-- The elements `a 0, …, a (m - 1)`, `b 0, …, b (m - 1)` are different. -/
structure IsFlipMatching (m : ℕ) (a b : ℕ → X) : Prop where
  /-- The elements `a i` are different. -/
  left : Set.InjOn a (Set.Iio m)
  /-- The elements `b i` are different. -/
  right : Set.InjOn b (Set.Iio m)
  /-- No element `a i` is an element `b j`. -/
  ne : ∀ i < m, ∀ j < m, a i ≠ b j

omit [DecidableEq X] in
theorem IsFlipMatching.symm {m : ℕ} {a b : ℕ → X} (h : IsFlipMatching m a b) :
    IsFlipMatching m b a :=
  ⟨h.right, h.left, fun i hi j hj => (h.ne j hj i hi).symm⟩

/-- **The flipping sequence** of `a` and `b`: the set that contains `b j` for `j < i` and `a j` for
`i ≤ j < m`. The complementary set of the bisection is `flipSet m b a i`. -/
def flipSet (m : ℕ) (a b : ℕ → X) (i : ℕ) : Finset X := (range i).image b ∪ (Ico i m).image a

variable {m i j : ℕ} {a b : ℕ → X}

theorem mem_flipSet {x : X} :
    x ∈ flipSet m a b i ↔ (∃ j < i, b j = x) ∨ ∃ j, i ≤ j ∧ j < m ∧ a j = x := by
  simp [flipSet, and_assoc]

@[simp] theorem flipSet_zero : flipSet m a b 0 = (range m).image a := by
  rw [flipSet, range_zero, image_empty, empty_union, ← range_eq_Ico]

@[simp] theorem flipSet_self : flipSet m a b m = (range m).image b := by simp [flipSet]

theorem IsFlipMatching.left_mem_iff (h : IsFlipMatching m a b) (hi : i ≤ m) (hj : j < m) :
    a j ∈ flipSet m a b i ↔ i ≤ j := by
  rw [mem_flipSet]
  constructor
  · rintro (⟨l, hl, hlj⟩ | ⟨l, hl, hlm, hlj⟩)
    · exact absurd hlj.symm (h.ne j hj l (hl.trans_le hi))
    · exact h.left hlm hj hlj ▸ hl
  · exact fun hij => Or.inr ⟨j, hij, hj, rfl⟩

theorem IsFlipMatching.right_mem_iff (h : IsFlipMatching m a b) (hi : i ≤ m) (hj : j < m) :
    b j ∈ flipSet m a b i ↔ j < i := by
  rw [mem_flipSet]
  constructor
  · rintro (⟨l, hl, hlj⟩ | ⟨l, hl, hlm, hlj⟩)
    · exact h.right (hl.trans_le hi) hj hlj ▸ hl
    · exact absurd hlj (h.ne l hlm j hj)
  · exact fun hij => Or.inl ⟨j, hij, rfl⟩

/-- The elements on both sides of a step. -/
theorem IsFlipMatching.disjoint (h : IsFlipMatching m a b) (hi : i ≤ m) :
    Disjoint (flipSet m a b i) (flipSet m b a i) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases mem_flipSet.1 hx with ⟨j, hj, rfl⟩ | ⟨j, hj, hjm, rfl⟩
  · exact absurd ((h.symm.left_mem_iff hi (hj.trans_le hi)).1 hx') (not_le.2 hj)
  · exact absurd ((h.symm.right_mem_iff hi hjm).1 hx') (not_lt.2 hj)

theorem IsFlipMatching.exists_step (h : IsFlipMatching m a b) (hi : i < m) :
    ∃ D : Finset X, a i ∉ D ∧ b i ∉ D ∧ flipSet m a b i = insert (a i) D ∧
      flipSet m a b (i + 1) = insert (b i) D := by
  refine ⟨(range i).image b ∪ (Ico (i + 1) m).image a, fun hx => ?_, fun hx => ?_, ?_, ?_⟩
  · rcases mem_union.1 hx with hx | hx <;> obtain ⟨j, hj, hj'⟩ := mem_image.1 hx
    · exact h.ne i hi j ((mem_range.1 hj).trans hi) hj'.symm
    · obtain ⟨h1, h2⟩ := mem_Ico.1 hj
      exact absurd (h.left h2 hi hj') (by omega)
  · rcases mem_union.1 hx with hx | hx <;> obtain ⟨j, hj, hj'⟩ := mem_image.1 hx
    · have h1 := mem_range.1 hj
      exact absurd (h.right (h1.trans hi) hi hj') (by omega)
    · exact h.ne j (mem_Ico.1 hj).2 i hi hj'
  · rw [flipSet, ← insert_Ico_add_one_left_eq_Ico hi, image_insert, union_insert]
  · rw [flipSet, range_add_one, image_insert, insert_union]

theorem IsFlipMatching.isFlip (h : IsFlipMatching m a b) (hi : i < m) :
    IsFlip (flipSet m a b i) (flipSet m b a i) (flipSet m a b (i + 1)) (flipSet m b a (i + 1)) := by
  obtain ⟨P, h1, h2, h3, h4⟩ := h.exists_step hi
  obtain ⟨Q, h5, h6, h7, h8⟩ := h.symm.exists_step hi
  exact ⟨P, Q, a i, b i, h1, h2, h6, h5, h3, h7, h4, h8⟩

/-- Some bisection of a flipping sequence is envy-free up to one element. -/
theorem IsFlipMatching.exists_isEF1 (h : IsFlipMatching m a b) (hv : 0 ≤ v) :
    ∃ i ≤ m, IsEF1 v ![flipSet m a b i, flipSet m b a i] :=
  exists_isEF1_of_walk hv (fun _ hi => h.isFlip hi) (by simp) (by simp)

theorem mem_flipSet_or (hi : i ≤ m) {x : X} :
    x ∈ flipSet m a b i ∨ x ∈ flipSet m b a i ↔ (∃ j < m, a j = x) ∨ ∃ j < m, b j = x := by
  simp only [mem_flipSet]
  constructor
  · rintro ((⟨j, hj, h⟩ | ⟨j, -, hj, h⟩) | ⟨j, hj, h⟩ | ⟨j, -, hj, h⟩)
    exacts [Or.inr ⟨j, hj.trans_le hi, h⟩, Or.inl ⟨j, hj, h⟩, Or.inl ⟨j, hj.trans_le hi, h⟩,
      Or.inr ⟨j, hj, h⟩]
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩) <;> rcases lt_or_ge j i with hij | hij
    exacts [Or.inr (Or.inl ⟨j, hij, h⟩), Or.inl (Or.inr ⟨j, hij, hj, h⟩),
      Or.inl (Or.inl ⟨j, hij, h⟩), Or.inr (Or.inr ⟨j, hij, hj, h⟩)]

/-- The sum of the values of the two sets is the same in all bisections. -/
theorem IsFlipMatching.sum_add_sum (h : IsFlipMatching m a b) (hi : i ≤ m) :
    ∑ x ∈ flipSet m a b i, v x + ∑ x ∈ flipSet m b a i, v x =
      ∑ x ∈ flipSet m a b 0, v x + ∑ x ∈ flipSet m b a 0, v x := by
  rw [← sum_union (h.disjoint hi), ← sum_union (h.disjoint (Nat.zero_le m))]
  congr 1
  ext x
  rw [mem_union, mem_union, mem_flipSet_or hi, mem_flipSet_or (Nat.zero_le m)]

/-! ### The discrete Darboux property -/

/-- The set `S` lies strictly below the set `S'` with respect to the level `q`: either the value of
`S` is smaller than `q` and the value of `S'` is not, or the value of `S'` without the most valuable
element is larger than `q` and the one of `S` is not. -/
def IsBelow (v : X → ℝ) (q : ℝ) (S S' : Finset X) : Prop :=
  (∑ x ∈ S, v x < q ∧ q ≤ ∑ x ∈ S', v x) ∨ (lowValue v S ≤ q ∧ q < lowValue v S')

omit [DecidableEq X] in
theorem IsBelow.not_isBelow {q : ℝ} {S S' : Finset X} (hv : 0 ≤ v) (h : IsBelow v q S S') :
    ¬ IsBelow v q S' S := by
  have h1 := lowValue_le hv S
  have h2 := lowValue_le hv S'
  rintro (h' | h') <;> rcases h with h | h <;> linarith

omit [DecidableEq X] in
/-- If the two sets of a bisection do not both have the level `q`, are not both of smaller value and
not both of larger value, then one of them lies below the other one. -/
theorem isBelow_or_isBelow {q : ℝ} {S S' : Finset X}
    (hhit : ¬ (q ∈ Set.Icc (lowValue v S) (∑ x ∈ S, v x) ∧
      q ∈ Set.Icc (lowValue v S') (∑ x ∈ S', v x)))
    (hpoor : q ≤ ∑ x ∈ S, v x ∨ q ≤ ∑ x ∈ S', v x)
    (hrich : lowValue v S ≤ q ∨ lowValue v S' ≤ q) : IsBelow v q S S' ∨ IsBelow v q S' S := by
  unfold IsBelow
  simp only [Set.mem_Icc] at hhit
  by_contra! h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine hhit ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rcases hrich with h | h
    exacts [h, h4 h]
  · by_contra! h
    rcases hpoor with h' | h' <;> linarith [h1 h]
  · rcases hrich with h | h
    exacts [h2 h, h]
  · by_contra! h
    rcases hpoor with h' | h' <;> linarith [h3 h]

omit [DecidableEq X] in
/-- If no set of a bisection has a value smaller than `q`, then a set whose value without the most
valuable element is larger than `q` contains only elements of value less than `r - 2 q`, where `r`
is the value of both sets together. -/
theorem lt_of_mem_of_lt_lowValue {q : ℝ} {S S' : Finset X} (hS : q < lowValue v S)
    (hS' : q ≤ ∑ x ∈ S', v x) {x : X} (hx : x ∈ S) :
    v x < ∑ x ∈ S, v x + ∑ x ∈ S', v x - 2 * q := by
  rw [lowValue] at hS
  linarith [le_maxValue (v := v) hx]

/-- A change of the order of the two sets at the step `i`, from `flipSet m a b i` below to
`flipSet m a b (i + 1)` above, is caused by an element `b i` of value larger than `r - 2 q`, if
there are elements of such a value. -/
theorem IsFlipMatching.lt_of_isBelow (h : IsFlipMatching m a b) (hv : 0 ≤ v) (hi : i < m) {q r : ℝ}
    (hr : ∑ x ∈ flipSet m a b 0, v x + ∑ x ∈ flipSet m b a 0, v x = r) {w : X}
    (hw : w ∈ flipSet m a b i ∨ w ∈ flipSet m b a i) (hwr : r - 2 * q < v w)
    (h1 : IsBelow v q (flipSet m a b i) (flipSet m b a i))
    (h2 : IsBelow v q (flipSet m b a (i + 1)) (flipSet m a b (i + 1))) : r - 2 * q < v (b i) := by
  have hsum := (h.sum_add_sum (v := v) hi.le).trans hr
  have hsum' := (h.sum_add_sum (v := v) (Nat.succ_le_of_lt hi)).trans hr
  obtain ⟨D, haD, hbD, hA, hA'⟩ := h.exists_step hi
  obtain ⟨E, hbE, haE, hB, hB'⟩ := h.symm.exists_step hi
  have hD1 := sum_mem_Icc_insert hv haD
  have hD2 := sum_mem_Icc_insert hv hbD
  have hE1 := sum_mem_Icc_insert hv hbE
  have hE2 := sum_mem_Icc_insert hv haE
  rw [← hA] at hD1
  rw [← hA'] at hD2
  rw [← hB] at hE1
  rw [← hB'] at hE2
  have hlowA := lowValue_le hv (flipSet m a b i)
  have hlowB' := lowValue_le hv (flipSet m b a (i + 1))
  by_cases hpoor : ∑ x ∈ flipSet m a b i, v x < q ∧ ∑ x ∈ flipSet m b a (i + 1), v x < q
  · have e1 : ∑ x ∈ flipSet m a b i, v x = v (a i) + ∑ x ∈ D, v x := by rw [hA, sum_insert haD]
    have e2 : ∑ x ∈ flipSet m a b (i + 1), v x = v (b i) + ∑ x ∈ D, v x := by
      rw [hA', sum_insert hbD]
    have := hv (a i)
    simp only [Pi.zero_apply] at this
    linarith [hpoor.1, hpoor.2]
  · -- otherwise all sets have at least the value `q`
    have hrich : q < lowValue v (flipSet m b a i) ∧ q < lowValue v (flipSet m a b (i + 1)) ∧
        lowValue v (flipSet m a b i) ≤ q ∧ q ≤ ∑ x ∈ flipSet m a b i, v x ∧
        q ≤ ∑ x ∈ flipSet m b a (i + 1), v x := by
      have hD1' := hD1.1
      have hD2' := hD2.1
      have hE1' := hE1.1
      have hE2' := hE2.1
      have hD1'' := hD1.2
      have hD2'' := hD2.2
      have hE1'' := hE1.2
      have hE2'' := hE2.2
      by_cases hAq : ∑ x ∈ flipSet m a b i, v x < q
      · have hBq : q ≤ ∑ x ∈ flipSet m b a (i + 1), v x := by
          by_contra! h'
          exact hpoor ⟨hAq, h'⟩
        rcases h2 with h2 | h2 <;> exfalso <;> linarith [h2.1, h2.2]
      · rcases h1 with h1 | h1
        · exact absurd h1.1 hAq
        · have hBq : q ≤ ∑ x ∈ flipSet m b a (i + 1), v x := by linarith [h1.2]
          rcases h2 with h2 | h2
          · exact absurd h2.1 (not_lt.2 hBq)
          · exact ⟨h1.2, h2.2, h1.1, not_lt.1 hAq, hBq⟩
    obtain ⟨hB1, hA1, hA2, hAq, hBq⟩ := hrich
    exfalso
    have hwB : w ∉ flipSet m b a i := fun hx => by
      have := lt_of_mem_of_lt_lowValue hB1 hAq hx
      linarith
    have hwA : w ∉ flipSet m a b (i + 1) := fun hx => by
      have := lt_of_mem_of_lt_lowValue hA1 hBq hx
      linarith
    have hwa : w = a i := by
      have hw' := hw.resolve_right hwB
      rw [hA] at hw'
      rw [hA'] at hwA
      exact (mem_insert.1 hw').resolve_right fun hx => hwA (mem_insert_of_mem hx)
    have hab : v (a i) < v (b i) := by
      by_contra! hle
      have := lowValue_insert_le_lowValue_insert hbD haD hv hle
      rw [← hA, ← hA'] at this
      linarith
    have := lt_of_mem_of_lt_lowValue hA1 hBq
      (hA' ▸ mem_insert_self (b i) D : b i ∈ flipSet m a b (i + 1))
    rw [hwa] at hwr
    linarith

/-- The conclusion of the argument: a bisection in which all elements of large value are in the
lower set contradicts the symmetry of the flipping sequence. -/
theorem IsFlipMatching.false_of_isBelow (h : IsFlipMatching m a b) (hv : 0 ≤ v) {q r : ℝ}
    (hr : ∑ x ∈ flipSet m a b 0, v x + ∑ x ∈ flipSet m b a 0, v x = r) {w : X}
    (hw : w ∈ flipSet m a b 0 ∨ w ∈ flipSet m b a 0) (hwr : r - 2 * q < v w)
    (hdich : ∀ i ≤ m, IsBelow v q (flipSet m a b i) (flipSet m b a i) ∨
      IsBelow v q (flipSet m b a i) (flipSet m a b i)) (hi : i ≤ m)
    (hbelow : IsBelow v q (flipSet m a b i) (flipSet m b a i))
    (hlarge : ∀ x, x ∈ flipSet m b a i → v x ≤ r - 2 * q) : False := by
  have hw' : ∀ j ≤ m, w ∈ flipSet m a b j ∨ w ∈ flipSet m b a j := fun j hj => by
    rw [mem_flipSet_or hj, ← mem_flipSet_or (Nat.zero_le m)]
    exact hw
  have hup : ∀ j, i ≤ j → j ≤ m → IsBelow v q (flipSet m a b j) (flipSet m b a j) := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => hbelow
    | succ j hij ih =>
      intro hj
      refine (hdich _ hj).resolve_right fun h' => ?_
      have h1 := h.lt_of_isBelow hv hj hr (hw' j (by omega)) hwr (ih (by omega)) h'
      exact absurd (hlarge (b j) ((h.symm.left_mem_iff hi hj).2 hij)) (not_le.2 h1)
  have hdown : ∀ j, j ≤ i → IsBelow v q (flipSet m a b j) (flipSet m b a j) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact hbelow
    | of_succ j hj ih =>
      refine (hdich j (by omega)).resolve_right fun h' => ?_
      have h1 := h.symm.lt_of_isBelow hv (by omega) ((add_comm _ _).trans hr)
        (hw' j (by omega)).symm hwr h' ih
      exact absurd (hlarge (a j) ((h.symm.right_mem_iff hi (by omega)).2 hj)) (not_le.2 h1)
  have h0 := hdown 0 (Nat.zero_le i)
  have hm := hup m hi le_rfl
  rw [flipSet_self, flipSet_self] at hm
  rw [flipSet_zero, flipSet_zero] at h0
  exact h0.not_isBelow hv hm

/-- **Discrete Darboux property.** If both sets of a bisection of a flipping sequence have at most
the value `q` after the removal of the most valuable element, and both sets of a bisection have at
least the value `q`, then some bisection has both properties. -/
theorem IsFlipMatching.exists_mem_Icc (h : IsFlipMatching m a b) (hv : 0 ≤ v) {q : ℝ}
    (h0 : ∃ i ≤ m, lowValue v (flipSet m a b i) ≤ q ∧ lowValue v (flipSet m b a i) ≤ q)
    (h1 : ∃ i ≤ m, q ≤ ∑ x ∈ flipSet m a b i, v x ∧ q ≤ ∑ x ∈ flipSet m b a i, v x) :
    ∃ i ≤ m, q ∈ Set.Icc (lowValue v (flipSet m a b i)) (∑ x ∈ flipSet m a b i, v x) ∧
      q ∈ Set.Icc (lowValue v (flipSet m b a i)) (∑ x ∈ flipSet m b a i, v x) := by
  obtain ⟨i₀, hi₀, h0a, h0b⟩ := h0
  obtain ⟨i₁, hi₁, h1a, h1b⟩ := h1
  obtain ⟨r, hr⟩ : ∃ r, ∑ x ∈ flipSet m a b 0, v x + ∑ x ∈ flipSet m b a 0, v x = r := ⟨_, rfl⟩
  have hsum := fun i (hi : i ≤ m) => (h.sum_add_sum (v := v) hi).trans hr
  by_contra! hno
  have hnot : ∀ i ≤ m,
      ¬ (q ∈ Set.Icc (lowValue v (flipSet m a b i)) (∑ x ∈ flipSet m a b i, v x) ∧
        q ∈ Set.Icc (lowValue v (flipSet m b a i)) (∑ x ∈ flipSet m b a i, v x)) :=
    fun i hi h' => hno i hi h'.1 h'.2
  rcases le_or_gt r (2 * q) with hr2 | hr2
  · have h2 := hsum i₁ hi₁
    have h3 := lowValue_le hv (flipSet m a b i₁)
    have h4 := lowValue_le hv (flipSet m b a i₁)
    exact hnot i₁ hi₁ ⟨⟨by linarith, h1a⟩, by linarith, h1b⟩
  · -- there is an element of large value
    have hex : ∀ S S' : Finset X, ∑ x ∈ S, v x + ∑ x ∈ S', v x = r → lowValue v S' ≤ q →
        ∑ x ∈ S, v x < q → ∃ w ∈ S', r - 2 * q < v w := by
      intro S S' hSS hS' hS
      have hne : S'.Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty.1 hne, sum_empty] at hSS
        linarith [sum_nonneg fun x (_ : x ∈ S) => hv x]
      obtain ⟨w, hw, hw'⟩ := exists_maxValue_eq (v := v) hne
      refine ⟨w, hw, ?_⟩
      rw [lowValue, hw'] at hS'
      linarith
    obtain ⟨w, hw, hwr⟩ : ∃ w, (w ∈ flipSet m a b 0 ∨ w ∈ flipSet m b a 0) ∧ r - 2 * q < v w := by
      have h2 := hsum i₀ hi₀
      have h3 : ∑ x ∈ flipSet m a b i₀, v x < q ∨ ∑ x ∈ flipSet m b a i₀, v x < q := by
        by_contra! h'
        exact hnot i₀ hi₀ ⟨⟨h0a, h'.1⟩, h0b, h'.2⟩
      have h4 : ∃ w, (w ∈ flipSet m a b i₀ ∨ w ∈ flipSet m b a i₀) ∧ r - 2 * q < v w := by
        rcases h3 with h3 | h3
        · obtain ⟨w, hw, hw'⟩ := hex _ _ h2 h0b h3
          exact ⟨w, Or.inr hw, hw'⟩
        · obtain ⟨w, hw, hw'⟩ := hex _ _ ((add_comm _ _).trans h2) h0a h3
          exact ⟨w, Or.inl hw, hw'⟩
      obtain ⟨w, hw, hw'⟩ := h4
      exact ⟨w, by rwa [mem_flipSet_or (Nat.zero_le m), ← mem_flipSet_or hi₀], hw'⟩
    have hw' : ∀ i ≤ m, w ∈ flipSet m a b i ∨ w ∈ flipSet m b a i := fun i hi => by
      rwa [mem_flipSet_or hi, ← mem_flipSet_or (Nat.zero_le m)]
    have hdich : ∀ i ≤ m, IsBelow v q (flipSet m a b i) (flipSet m b a i) ∨
        IsBelow v q (flipSet m b a i) (flipSet m a b i) := by
      intro i hi
      have h2 := hsum i hi
      have h3 := lowValue_le hv (flipSet m a b i)
      have h4 := lowValue_le hv (flipSet m b a i)
      refine isBelow_or_isBelow (hnot i hi) ?_ ?_ <;> by_contra! h'
      · linarith [h'.1, h'.2]
      · rcases hw' i hi with hx | hx
        · have := lt_of_mem_of_lt_lowValue h'.1 (by linarith [h'.2] :
            q ≤ ∑ x ∈ flipSet m b a i, v x) hx
          linarith
        · have := lt_of_mem_of_lt_lowValue h'.2 (by linarith [h'.1] :
            q ≤ ∑ x ∈ flipSet m a b i, v x) hx
          linarith
    have hsum₁ := hsum i₁ hi₁
    rcases hdich i₁ hi₁ with h2 | h2
    · refine h.false_of_isBelow hv hr hw hwr hdich hi₁ h2 fun x hx => ?_
      rcases h2 with h2 | h2
      · exact absurd h2.1 (not_lt.2 h1a)
      · linarith [lt_of_mem_of_lt_lowValue h2.2 h1a hx]
    · refine h.symm.false_of_isBelow hv ((add_comm _ _).trans hr) hw.symm hwr
        (fun i hi => (hdich i hi).symm) hi₁ h2 fun x hx => ?_
      rcases h2 with h2 | h2
      · exact absurd h2.1 (not_lt.2 h1b)
      · linarith [lt_of_mem_of_lt_lowValue h2.2 h1b hx]

end TopComb.FairDivision
