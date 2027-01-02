module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Sets that are envy-free up to one element

Let `v` be a function with nonnegative values on a set; the value of a finite set `B` is
`∑ x ∈ B, v x`, and `maxValue v B` is the largest value of an element, or `0` if `B` is empty.
A family `B` of sets is *envy-free up to one element* (`IsEF1 v B`) if the value of `B j` without
its most valuable element is at most the value of `B i`, for all `i` and `j`.

* `isEF1_iff_exists_mem`: this holds if and only if the intervals from `lowValue v (B i)`, the value
  without the most valuable element, to the value of `B i` have a common point.
* `isEF1_or_isEF1_of_exchange`: if an exchange of two elements changes the order of the values of
  two sets, then one of the two pairs is envy-free up to one element.
* `exists_isEF1_of_walk`: a sequence of pairs of sets in which consecutive pairs differ by the
  exchange of two elements and which ends with the exchange of the two sets contains a pair that is
  envy-free up to one element.
* `exists_isEF1_of_dvd`: if the number of elements of each color is divisible by `t`, then there is
  a division into `t` sets that are envy-free up to one element and contain the same number of
  elements of each color.

## References

* N. Alon, Z. Grabarz, J. Grytczuk, M. Więcławska, *Fair splitting of necklaces with valued beads*,
  arXiv:2612.09956, Sections 1 and 3 and Proposition 4.12.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.FairDivision

variable {X ι κ : Type*} {v : X → ℝ}

/-- The largest value of an element of a finite set, or `0` for the empty set. -/
def maxValue (v : X → ℝ) (B : Finset X) : ℝ := if h : B.Nonempty then B.sup' h v else 0

theorem le_maxValue {B : Finset X} {x : X} (hx : x ∈ B) : v x ≤ maxValue v B := by
  rw [maxValue, dite_eq_left ⟨x, hx⟩]
  exact le_sup' v hx

theorem exists_maxValue_eq {B : Finset X} (hB : B.Nonempty) : ∃ x ∈ B, maxValue v B = v x := by
  rw [maxValue, dite_eq_left hB]
  exact exists_mem_eq_sup' hB v

@[simp] theorem maxValue_empty : maxValue v ∅ = 0 := by simp [maxValue]

theorem maxValue_nonneg (hv : 0 ≤ v) (B : Finset X) : 0 ≤ maxValue v B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · obtain ⟨x, -, hx⟩ := exists_maxValue_eq (v := v) hB
    exact hx ▸ hv x

theorem maxValue_le {B : Finset X} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ B, v x ≤ a) :
    maxValue v B ≤ a := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simpa
  · obtain ⟨x, hx, hx'⟩ := exists_maxValue_eq (v := v) hB
    exact hx' ▸ h x hx

/-- The value of a finite set without its most valuable element. -/
def lowValue (v : X → ℝ) (B : Finset X) : ℝ := ∑ x ∈ B, v x - maxValue v B

/-- **Envy-freeness up to one element**: the value of `B j` without its most valuable element is at
most the value of `B i`, for all `i` and `j`. -/
def IsEF1 (v : X → ℝ) (B : ι → Finset X) : Prop := ∀ i j, lowValue v (B j) ≤ ∑ x ∈ B i, v x

theorem lowValue_le (hv : 0 ≤ v) (B : Finset X) : lowValue v B ≤ ∑ x ∈ B, v x :=
  sub_le_self _ (maxValue_nonneg hv B)

theorem lowValue_nonneg (hv : 0 ≤ v) (B : Finset X) : 0 ≤ lowValue v B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [lowValue]
  · obtain ⟨x, hx, hx'⟩ := exists_maxValue_eq (v := v) hB
    rw [lowValue, hx', sub_nonneg]
    exact single_le_sum (fun y _ => hv y) hx

theorem lowValue_le_of_insert [DecidableEq X] {D : Finset X} {x : X} (hx : x ∉ D) :
    lowValue v (insert x D) ≤ ∑ y ∈ D, v y := by
  rw [lowValue, sum_insert hx]
  linarith [le_maxValue (v := v) (mem_insert_self x D)]

/-- Sets are envy-free up to one element if and only if the intervals from the value without the
most valuable element to the value have a common point. -/
theorem isEF1_iff_exists_mem [Finite ι] [Nonempty ι] (B : ι → Finset X) :
    IsEF1 v B ↔ ∃ q, ∀ i, q ∈ Set.Icc (lowValue v (B i)) (∑ x ∈ B i, v x) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => ∑ x ∈ B i, v x
    exact ⟨_, fun j => ⟨h i j, hi j⟩⟩
  · rintro ⟨q, hq⟩ i j
    exact (hq j).1.trans (hq i).2

theorem sum_mem_Icc_insert [DecidableEq X] (hv : 0 ≤ v) {D : Finset X} {x : X} (hx : x ∉ D) :
    ∑ y ∈ D, v y ∈ Set.Icc (lowValue v (insert x D)) (∑ y ∈ insert x D, v y) :=
  ⟨lowValue_le_of_insert hx, by rw [sum_insert hx]; exact le_add_of_nonneg_left (hv x)⟩

theorem lowValue_insert_le_lowValue_insert [DecidableEq X] {D : Finset X} {x y : X} (hx : x ∉ D)
    (hy : y ∉ D) (hv : 0 ≤ v) (hxy : v x ≤ v y) :
    lowValue v (insert x D) ≤ lowValue v (insert y D) := by
  rw [lowValue, lowValue, sum_insert hx, sum_insert hy]
  suffices maxValue v (insert y D) ≤ maxValue v (insert x D) + (v y - v x) by linarith
  refine maxValue_le (add_nonneg (maxValue_nonneg hv _) (sub_nonneg.2 hxy)) fun z hz => ?_
  rcases mem_insert.1 hz with rfl | hz
  · linarith [le_maxValue (v := v) (mem_insert_self x D)]
  · linarith [le_maxValue (v := v) (mem_insert_of_mem hz : z ∈ insert x D)]

/-- **Flip Lemma.** Let two pairs of sets differ by the exchange of `a` and `b`. If the first set
has at most the value of the second one before the exchange and at least its value after it, then
one of the two pairs is envy-free up to one element. -/
theorem isEF1_or_isEF1_of_exchange [DecidableEq X] (hv : 0 ≤ v) {P Q : Finset X} {a b : X}
    (haP : a ∉ P) (hbP : b ∉ P) (haQ : a ∉ Q) (hbQ : b ∉ Q)
    (h : ∑ x ∈ insert a P, v x ≤ ∑ x ∈ insert b Q, v x)
    (h' : ∑ x ∈ insert a Q, v x ≤ ∑ x ∈ insert b P, v x) :
    IsEF1 v ![insert a P, insert b Q] ∨ IsEF1 v ![insert b P, insert a Q] := by
  have hlow := fun B : Finset X => lowValue_le hv B
  rcases le_total (∑ x ∈ P, v x) (∑ x ∈ Q, v x) with hPQ | hPQ
  · right
    have h1 := lowValue_le_of_insert (v := v) hbP
    have h2 := (sum_mem_Icc_insert hv haQ).2
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · exact hlow _
    · exact (hlow _).trans h'
    · exact h1.trans (hPQ.trans h2)
    · exact hlow _
  · left
    have h1 := lowValue_le_of_insert (v := v) hbQ
    have h2 := (sum_mem_Icc_insert hv haP).2
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · exact hlow _
    · exact h1.trans (hPQ.trans h2)
    · exact (hlow _).trans h
    · exact hlow _

/-- One round: if `B` is envy-free up to one element and a set `R` of `t` further elements is given,
then the elements of `R` can be distributed, one to each set, such that the sets remain envy-free up
to one element. -/
theorem IsEF1.exists_insert [DecidableEq X] (hv : 0 ≤ v) {t : ℕ} {B : Fin t → Finset X}
    (hB : IsEF1 v B) {R : Finset X} (hR : #R = t) (hd : ∀ i, Disjoint (B i) R) :
    ∃ e : Fin t ≃ R, IsEF1 v fun i => insert (e i : X) (B i) := by
  let e₀ : Fin t ≃ R := (R.equivFinOfCardEq hR).symm
  let σ := Tuple.sort fun i => ∑ x ∈ B i, v x
  have hσ : Monotone ((fun i => ∑ x ∈ B i, v x) ∘ σ) := Tuple.monotone_sort _
  let τ := Tuple.sort fun i => -v (e₀ i)
  have hτ : Monotone ((fun i => -v (e₀ i)) ∘ τ) := Tuple.monotone_sort _
  refine ⟨(σ.symm.trans τ).trans e₀, fun i j => ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective i
  obtain ⟨j, rfl⟩ := σ.surjective j
  have hnot : ∀ i, ((σ.symm.trans τ).trans e₀ i : X) ∉ B i := fun i hi =>
    disjoint_left.1 (hd i) hi ((σ.symm.trans τ).trans e₀ i).2
  have hval : ∀ i, ((σ.symm.trans τ).trans e₀ (σ i) : X) = e₀ (τ i) := fun i => by simp
  have hi := sum_insert (f := v) (hnot (σ i))
  have hj := sum_insert (f := v) (hnot (σ j))
  rw [hval] at hi hj
  simp only [hval]
  rcases le_total j i with hji | hij
  · have h1 := lowValue_le_of_insert (v := v) (hval j ▸ hnot (σ j))
    have h2 := hσ hji
    have h3 := hv (e₀ (τ i))
    simp only [Function.comp_apply, Pi.zero_apply] at h2 h3
    linarith
  · have h1 := hB (σ i) (σ j)
    have h2 := hτ hij
    have h3 : maxValue v (B (σ j)) ≤ maxValue v (insert (e₀ (τ j) : X) (B (σ j))) :=
      maxValue_le (maxValue_nonneg hv _) fun x hx => le_maxValue (mem_insert_of_mem hx)
    rw [lowValue] at h1 ⊢
    simp only [Function.comp_apply] at h2
    linarith

/-- **Divisions that are fair for the colors and envy-free up to one element**: if the number of the
elements of each color is divisible by `t ≥ 1`, then there is a division `p` into `t` sets that
contain the same number of elements of each color and are envy-free up to one element. -/
theorem exists_isEF1_of_dvd [Fintype X] [DecidableEq X] [DecidableEq κ] (hv : 0 ≤ v) {t : ℕ}
    (ht : 0 < t) (b : X → κ) (hb : ∀ c, t ∣ #{x | b x = c}) :
    ∃ p : X → Fin t, (∀ c i j, #{x | p x = i ∧ b x = c} = #{x | p x = j ∧ b x = c}) ∧
      IsEF1 v fun i => ({x | p x = i} : Finset X) := by
  suffices ∀ (N : ℕ) (S : Finset X), #S = N → (∀ c, t ∣ #{x ∈ S | b x = c}) →
      ∃ p : X → Fin t,
        (∀ c i j, #{x ∈ S | p x = i ∧ b x = c} = #{x ∈ S | p x = j ∧ b x = c}) ∧
        IsEF1 v fun i => S.filter fun x => p x = i from this _ univ rfl hb
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hS hdvd
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨fun _ => ⟨0, ht⟩, by simp, fun i j => by simp [lowValue]⟩
    have hle : t ≤ #{x ∈ S | b x = b x₀} :=
      Nat.le_of_dvd (card_pos.2 ⟨x₀, mem_filter.2 ⟨hx₀, rfl⟩⟩) (hdvd _)
    obtain ⟨R, hRS, hR⟩ := exists_subset_card_eq hle
    have hRS' : R ⊆ S := hRS.trans (filter_subset _ _)
    have hRb : ∀ x ∈ R, b x = b x₀ := fun x hx => (mem_filter.1 (hRS hx)).2
    have hcount : ∀ c, #{x ∈ S | b x = c} = #{x ∈ S \ R | b x = c} + if b x₀ = c then t else 0 := by
      intro c
      have : ({x ∈ S | b x = c} : Finset X) = {x ∈ S \ R | b x = c} ∪ {x ∈ R | b x = c} := by
        rw [← filter_union, sdiff_union_of_subset hRS']
      rw [this, card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint)]
      congr 1
      split_ifs with hc
      · rw [filter_eq_self.2 fun x hx => (hRb x hx).trans hc, hR]
      · rw [filter_eq_empty_iff.2 fun x hx hx' => hc ((hRb x hx).symm.trans hx'), card_empty]
    obtain ⟨p, hp, hEF⟩ := ih #(S \ R) (by
      rw [card_sdiff_of_subset hRS', ← hS, hR]
      exact Nat.sub_lt (card_pos.2 ⟨x₀, hx₀⟩) ht) (S \ R) rfl fun c => by
        have h1 := hcount c ▸ hdvd c
        refine (Nat.dvd_add_left ?_).1 h1
        split_ifs <;> simp
    obtain ⟨e, he⟩ := hEF.exists_insert hv hR fun i =>
      disjoint_of_subset_left (filter_subset _ _) sdiff_disjoint
    let p' : X → Fin t := fun x => if hx : x ∈ R then e.symm ⟨x, hx⟩ else p x
    have hp'R : ∀ i, p' (e i) = i := fun i => by simp [p']
    have hpart : ∀ i, (S.filter fun x => p' x = i) =
        insert (e i : X) ((S \ R).filter fun x => p x = i) := by
      intro i
      ext x
      by_cases hx : x ∈ R
      · simp only [mem_filter, mem_insert, mem_sdiff, hx, not_true_eq_false, and_false,
          false_and, or_false, p', dite_eq_left, hRS' hx, true_and]
        rw [Equiv.symm_apply_eq, Subtype.ext_iff]
      · have : x ≠ e i := fun h => hx (h ▸ (e i).2)
        simp only [mem_filter, mem_insert, mem_sdiff, hx, not_false_eq_true, and_true, this,
          false_or, p', dite_false]
    refine ⟨p', fun c i j => ?_, by simpa only [hpart] using he⟩
    have hnew : ∀ i, #{x ∈ S | p' x = i ∧ b x = c} =
        #{x ∈ S \ R | p x = i ∧ b x = c} + if b x₀ = c then 1 else 0 := by
      intro i
      rw [← filter_filter, hpart, filter_insert, ← filter_filter, hRb _ (e i).2]
      split_ifs with hc
      · rw [card_insert_of_notMem]
        exact fun h => (mem_sdiff.1 (mem_filter.1 (mem_filter.1 h).1).1).2 (e i).2
      · rfl
    rw [hnew, hnew, hp c i j]

variable [DecidableEq X]

/-! ### Walks of bisections -/

/-- Two pairs `(A, B)` and `(A', B')` of sets **differ by a flip** if `A'` and `B'` arise from `A`
and `B` by the exchange of an element `a` of `A` and an element `b` of `B`. -/
def IsFlip (A B A' B' : Finset X) : Prop :=
  ∃ (P Q : Finset X) (a b : X), a ∉ P ∧ b ∉ P ∧ a ∉ Q ∧ b ∉ Q ∧
    A = insert a P ∧ B = insert b Q ∧ A' = insert b P ∧ B' = insert a Q

theorem IsFlip.swap {A B A' B' : Finset X} (h : IsFlip A B A' B') : IsFlip B A B' A' := by
  obtain ⟨P, Q, a, b, h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨Q, P, b, a, h4, h3, h2, h1, rfl, rfl, rfl, rfl⟩

/-- The exchange of an element of `A` and an element of `B`, for disjoint sets `A` and `B`. -/
theorem isFlip_of_mem {A B : Finset X} (hAB : Disjoint A B) {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    IsFlip A B (insert b (A.erase a)) (insert a (B.erase b)) :=
  ⟨A.erase a, B.erase b, a, b, notMem_erase _ _,
    fun h => disjoint_left.1 hAB (mem_of_mem_erase h) hb,
    fun h => disjoint_left.1 hAB ha (mem_of_mem_erase h), notMem_erase _ _,
    (insert_erase ha).symm, (insert_erase hb).symm, rfl, rfl⟩

omit [DecidableEq X] in
theorem isEF1_pair_iff (hv : 0 ≤ v) {A B : Finset X} : IsEF1 v ![A, B] ↔
    lowValue v A ≤ ∑ x ∈ B, v x ∧ lowValue v B ≤ ∑ x ∈ A, v x := by
  refine ⟨fun h => ⟨h 1 0, h 0 1⟩, fun h i j => ?_⟩
  fin_cases i <;> fin_cases j
  exacts [lowValue_le hv _, h.2, h.1, lowValue_le hv _]

omit [DecidableEq X] in
theorem isEF1_pair_comm (hv : 0 ≤ v) {A B : Finset X} : IsEF1 v ![A, B] ↔ IsEF1 v ![B, A] := by
  rw [isEF1_pair_iff hv, isEF1_pair_iff hv, and_comm]

theorem IsFlip.isEF1_or_isEF1 (hv : 0 ≤ v) {A B A' B' : Finset X} (hf : IsFlip A B A' B')
    (h : ∑ x ∈ A, v x ≤ ∑ x ∈ B, v x) (h' : ∑ x ∈ B', v x ≤ ∑ x ∈ A', v x) :
    IsEF1 v ![A, B] ∨ IsEF1 v ![A', B'] := by
  obtain ⟨P, Q, a, b, h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩ := hf
  exact isEF1_or_isEF1_of_exchange hv h1 h2 h3 h4 h h'

/-- **Walks of bisections**: if consecutive pairs differ by a flip and the last pair is the first
one in the opposite order, then some pair is envy-free up to one element. -/
theorem exists_isEF1_of_walk (hv : 0 ≤ v) {m : ℕ} {A B : ℕ → Finset X}
    (hf : ∀ i < m, IsFlip (A i) (B i) (A (i + 1)) (B (i + 1))) (hA : A m = B 0) (hB : B m = A 0) :
    ∃ i ≤ m, IsEF1 v ![A i, B i] := by
  wlog h0 : ∑ x ∈ A 0, v x ≤ ∑ x ∈ B 0, v x generalizing A B
  · obtain ⟨i, hi, h⟩ := this (fun i hi => (hf i hi).swap) hB hA (le_of_not_ge h0)
    exact ⟨i, hi, (isEF1_pair_comm hv).1 h⟩
  by_contra! hno
  have key : ∀ i ≤ m, ∑ x ∈ A i, v x < ∑ x ∈ B i, v x := by
    intro i
    induction i with
    | zero =>
      intro h
      refine lt_of_le_of_ne h0 fun he => hno 0 h ((isEF1_pair_iff hv).2 ?_)
      exact ⟨(lowValue_le hv _).trans he.le, (lowValue_le hv _).trans he.ge⟩
    | succ i ih =>
      intro hi
      by_contra hlt
      rcases (hf i hi).isEF1_or_isEF1 hv (ih (by omega)).le (not_lt.1 hlt) with h | h
      exacts [hno i (by omega) h, hno _ hi h]
  have h1 := key m le_rfl
  rw [hA, hB] at h1
  exact absurd h0 (not_le.2 h1)

end TopComb.FairDivision
