module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Words of column sizes

A map `l : Fin N → Fin 2` describes a division of `N + 1` points in a row into columns: the points
`k` and `k + 1` are in the same column if and only if `l k = 1`.

* `col l i`: the number of the column of the point `i`;
* `columnWord l`: the list of the sizes of the columns; `getD_columnWord` compares it with `col`;
* `columnWord_injective`, `exists_columnWord_eq`: `l ↦ columnWord l` is a bijection onto the words
  of positive integers with sum `N + 1`;
* `exists_columnWord_update`, `exists_col_eq`: a change of a value of `l` from `0` to `1` replaces
  two neighbouring letters by their sum, and every pair of neighbours occurs.
-/

namespace TopComb.ConfigurationCells

variable {N : ℕ}

theorem ne_zero_iff_eq_one : ∀ {x : Fin 2}, x ≠ 0 ↔ x = 1 := by decide

/-- The number of the column that contains the point `i`. -/
def col (l : Fin N → Fin 2) (i : Fin (N + 1)) : ℕ :=
  ∑ k : Fin N, if k.1 < i.1 ∧ l k = 0 then 1 else 0

variable (l l' : Fin N → Fin 2)

@[simp] theorem col_zero : col l 0 = 0 := by simp [col]

theorem col_succ_eq (l : Fin (N + 1) → Fin 2) (i : Fin (N + 1)) :
    col l i.succ = (if l 0 = 0 then 1 else 0) + col (Fin.tail l) i := by
  simp only [col, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.succ_pos, true_and,
    Nat.add_lt_add_iff_right]
  rfl

theorem col_mono {i j : Fin (N + 1)} (h : i.1 ≤ j.1) : col l i ≤ col l j := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs <;> omega

/-- The numbers of the columns differ if there is a gap with value `0`. -/
theorem col_lt_of_gap {i j : Fin (N + 1)} {k : Fin N} (h₁ : i.1 ≤ k.1) (h₂ : k.1 < j.1)
    (hk : l k = 0) : col l i < col l j := by
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · split_ifs <;> omega
  · simp only [h₂, hk, and_self, ite_true, not_lt.mpr h₁, false_and, ite_false, Nat.zero_lt_one]

theorem lt_of_col_lt {i j : Fin (N + 1)} (h : col l i < col l j) : i.1 < j.1 :=
  not_le.mp fun h' ↦ absurd (col_mono l h') (not_le.mpr h)

theorem exists_gap_of_col_lt {i j : Fin (N + 1)} (h : col l i < col l j) :
    ∃ k : Fin N, i.1 ≤ k.1 ∧ k.1 < j.1 ∧ l k = 0 := by
  by_contra! hk
  refine absurd h (not_lt.mpr (Finset.sum_le_sum fun k _ ↦ ?_))
  by_cases h₁ : k.1 < j.1 ∧ l k = 0
  · have : k.1 < i.1 := not_le.mp fun h₂ ↦ hk k h₂ h₁.1 h₁.2
    simp [h₁, this]
  · simp [h₁]

theorem col_castSucc_lt {k : Fin N} (hk : l k = 0) : col l k.castSucc < col l k.succ :=
  col_lt_of_gap l le_rfl (Nat.lt_succ_self _) hk

theorem col_castSucc_eq_iff {k : Fin N} : col l k.castSucc = col l k.succ ↔ l k = 1 := by
  refine ⟨fun h ↦ ne_zero_iff_eq_one.mp fun hk ↦ (col_castSucc_lt l hk).ne h, fun h ↦
    (col_mono l (Nat.le_succ _)).antisymm (not_lt.mp fun hlt ↦ ?_)⟩
  obtain ⟨k', h₁, h₂, h₃⟩ := exists_gap_of_col_lt l hlt
  obtain rfl : k' = k := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂; omega)
  exact absurd (h₃.symm.trans h) (by decide)

/-- The numbers of the columns after a value `0` is changed to `1`. -/
theorem col_eq_update {l : Fin N → Fin 2} {q : Fin N} (hq : l q = 0) (i : Fin (N + 1)) :
    col l i = col (Function.update l q 1) i + if q.1 < i.1 then 1 else 0 := by
  have h : (if q.1 < i.1 then 1 else 0) =
      ∑ k : Fin N, if k = q then (if q.1 < i.1 then 1 else 0) else 0 := by simp
  rw [h, col, col, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = q
  · subst hk
    simp [hq]
  · simp [hk]

/-! ### Words -/

/-- The sizes of the columns. -/
def columnWord : {N : ℕ} → (Fin N → Fin 2) → List ℕ
  | 0, _ => [1]
  | _ + 1, l => if l 0 = 0 then 1 :: columnWord (Fin.tail l)
      else (columnWord (Fin.tail l)).modifyHead (· + 1)

theorem columnWord_of_zero {l : Fin (N + 1) → Fin 2} (h : l 0 = 0) :
    columnWord l = 1 :: columnWord (Fin.tail l) := by simp [columnWord, h]

theorem columnWord_of_one {l : Fin (N + 1) → Fin 2} (h : l 0 = 1) :
    columnWord l = (columnWord (Fin.tail l)).modifyHead (· + 1) := by simp [columnWord, h]

theorem eq_zero_or_eq_one : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide

theorem exists_columnWord_eq_cons (l : Fin N → Fin 2) : ∃ k w, 0 < k ∧ columnWord l = k :: w := by
  induction N with
  | zero => exact ⟨1, [], one_pos, rfl⟩
  | succ N ih =>
    rcases eq_zero_or_eq_one (l 0) with h | h
    · exact ⟨1, _, one_pos, columnWord_of_zero h⟩
    · obtain ⟨k, w, -, hw⟩ := ih (Fin.tail l)
      exact ⟨k + 1, w, k.succ_pos, by rw [columnWord_of_one h, hw]; rfl⟩

theorem pos_of_mem_columnWord (l : Fin N → Fin 2) : ∀ k ∈ columnWord l, 0 < k := by
  induction N with
  | zero => simp [columnWord]
  | succ N ih =>
    have := ih (Fin.tail l)
    rcases eq_zero_or_eq_one (l 0) with h | h
    · simpa [columnWord_of_zero h] using this
    · obtain ⟨k, w, -, hw⟩ := exists_columnWord_eq_cons (Fin.tail l)
      rw [columnWord_of_one h, hw]
      simp_all

theorem sum_columnWord (l : Fin N → Fin 2) : (columnWord l).sum = N + 1 := by
  induction N with
  | zero => simp [columnWord]
  | succ N ih =>
    have := ih (Fin.tail l)
    rcases eq_zero_or_eq_one (l 0) with h | h
    · rw [columnWord_of_zero h, List.sum_cons, this, add_comm]
    · obtain ⟨k, w, -, hw⟩ := exists_columnWord_eq_cons (Fin.tail l)
      rw [hw, List.sum_cons] at this
      rw [columnWord_of_one h, hw, List.modifyHead_cons, List.sum_cons]
      omega

/-- The number of columns and the number of values `1` have the sum `N + 1`. -/
theorem sum_add_length_columnWord (l : Fin N → Fin 2) :
    ∑ k, (l k : ℕ) + (columnWord l).length = N + 1 := by
  induction N with
  | zero => simp [columnWord]
  | succ N ih =>
    have := ih (Fin.tail l)
    rw [Fin.sum_univ_succ]
    change (l 0 : ℕ) + ∑ k, (Fin.tail l k : ℕ) + _ = _
    rcases eq_zero_or_eq_one (l 0) with h | h
    · rw [columnWord_of_zero h, h, List.length_cons, Fin.val_zero]
      omega
    · rw [columnWord_of_one h, h, List.length_modifyHead, Fin.val_one]
      omega

theorem columnWord_injective : Function.Injective (columnWord (N := N)) := by
  induction N with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim _ _
  | succ N ih =>
    intro l l' h
    have key : l 0 = l' 0 ∧ Fin.tail l = Fin.tail l' := by
      obtain ⟨k, w, hk, hw⟩ := exists_columnWord_eq_cons (Fin.tail l)
      obtain ⟨k', w', hk', hw'⟩ := exists_columnWord_eq_cons (Fin.tail l')
      rcases eq_zero_or_eq_one (l 0) with h₁ | h₁ <;>
        rcases eq_zero_or_eq_one (l' 0) with h₂ | h₂
      · rw [columnWord_of_zero h₁, columnWord_of_zero h₂] at h
        exact ⟨h₁.trans h₂.symm, ih (List.cons_eq_cons.mp h).2⟩
      · rw [columnWord_of_zero h₁, columnWord_of_one h₂, hw', List.modifyHead_cons] at h
        have := (List.cons_eq_cons.mp h).1
        omega
      · rw [columnWord_of_one h₁, columnWord_of_zero h₂, hw, List.modifyHead_cons] at h
        have := (List.cons_eq_cons.mp h).1
        omega
      · rw [columnWord_of_one h₁, columnWord_of_one h₂, hw, hw', List.modifyHead_cons,
          List.modifyHead_cons] at h
        obtain ⟨h₃, rfl⟩ := List.cons_eq_cons.mp h
        exact ⟨h₁.trans h₂.symm, ih (by rw [hw, hw', Nat.succ_injective h₃])⟩
    rw [← Fin.cons_self_tail l, ← Fin.cons_self_tail l', key.1, key.2]

/-- Every word of positive integers with sum `N + 1` is a word of column sizes. -/
theorem exists_columnWord_eq {w : List ℕ} (hw : ∀ k ∈ w, 0 < k) (hs : w.sum = N + 1) :
    ∃ l : Fin N → Fin 2, columnWord l = w := by
  induction N generalizing w with
  | zero =>
    cases w with
    | nil => simp at hs
    | cons k w =>
      have hk := hw k (by simp)
      rw [List.sum_cons] at hs
      cases w with
      | nil => 
        obtain rfl : k = 1 := by simpa using hs
        exact ⟨Fin.elim0, rfl⟩
      | cons k' w =>
        have := hw k' (by simp)
        rw [List.sum_cons] at hs
        omega
  | succ N ih =>
    cases w with
    | nil => simp at hs
    | cons k w =>
      have hk := hw k (by simp)
      rw [List.sum_cons] at hs
      by_cases h1 : k = 1
      · subst h1
        obtain ⟨l, hl⟩ := ih (w := w) (fun k hk ↦ hw k (by simp [hk])) (by omega)
        exact ⟨Fin.cons 0 l, by rw [columnWord_of_zero (Fin.cons_zero _ _), Fin.tail_cons, hl]⟩
      · obtain ⟨l, hl⟩ := ih (w := (k - 1) :: w)
          (by
            intro k' hk'
            rcases List.mem_cons.mp hk' with rfl | hk'
            · omega
            · exact hw k' (by simp [hk'])) (by rw [List.sum_cons]; omega)
        refine ⟨Fin.cons 1 l, ?_⟩
        rw [columnWord_of_one (Fin.cons_zero _ _), Fin.tail_cons, hl, List.modifyHead_cons,
          Nat.sub_add_cancel hk]

/-- The letter `c` of the word is the number of points in the column `c`. -/
theorem getD_columnWord (l : Fin N → Fin 2) (c : ℕ) :
    (columnWord l).getD c 0 = (Finset.univ.filter fun i ↦ col l i = c).card := by
  induction N generalizing c with
  | zero => cases c <;> simp [columnWord, col]
  | succ N ih =>
    have := ih (Fin.tail l)
    simp only [Finset.card_filter] at this ⊢
    rw [Fin.sum_univ_succ, col_zero]
    simp only [col_succ_eq]
    rcases eq_zero_or_eq_one (l 0) with h | h
    · rw [columnWord_of_zero h]
      cases c with
      | zero => simp [h]
      | succ c =>
        rw [List.getD_cons_succ, this]
        simp [h, add_comm 1]
    · obtain ⟨k, w, -, hw⟩ := exists_columnWord_eq_cons (Fin.tail l)
      rw [columnWord_of_one h, hw, List.modifyHead_cons]
      rw [hw] at this
      cases c with
      | zero =>
        have h₀ := this 0
        rw [List.getD_cons_zero] at h₀ ⊢
        rw [add_comm k, h₀]
        simp [h]
      | succ c =>
        have h₀ := this (c + 1)
        rw [List.getD_cons_succ] at h₀ ⊢
        rw [h₀]
        simp [h]

/-- If a value `0` is changed to `1`, two neighbouring letters are replaced by their sum. -/
theorem exists_columnWord_update {l : Fin N → Fin 2} {q : Fin N} (hq : l q = 0) :
    ∃ p k k' s, p.length = col l q.castSucc ∧ columnWord l = p ++ k :: k' :: s ∧
      columnWord (Function.update l q 1) = p ++ (k + k') :: s := by
  induction N with
  | zero => exact q.elim0
  | succ N ih =>
    cases q using Fin.cases with
    | zero =>
      obtain ⟨k, w, -, hw⟩ := exists_columnWord_eq_cons (Fin.tail l)
      refine ⟨[], 1, k, w, by simp, by rw [columnWord_of_zero hq, hw]; rfl, ?_⟩
      rw [columnWord_of_one (Function.update_self _ _ _), Fin.tail_update_zero, hw,
        List.modifyHead_cons, add_comm k]
      rfl
    | succ q =>
      obtain ⟨p, k, k', s, h₁, h₂, h₃⟩ := ih (l := Fin.tail l) hq
      have h0 : Function.update l q.succ 1 0 = l 0 :=
        Function.update_of_ne (Fin.succ_ne_zero q).symm _ _
      have hc : col l q.castSucc.succ = (if l 0 = 0 then 1 else 0) + p.length := by
        rw [col_succ_eq, h₁]
      rcases eq_zero_or_eq_one (l 0) with h | h
      · refine ⟨1 :: p, k, k', s, by simp [hc, h, add_comm], ?_, ?_⟩
        · rw [columnWord_of_zero h, h₂]
          rfl
        · rw [columnWord_of_zero (h0.trans h), Fin.tail_update_succ, h₃]
          rfl
      · rw [columnWord_of_one h, columnWord_of_one (h0.trans h), Fin.tail_update_succ, h₂, h₃]
        cases p with
        | nil => exact ⟨[], k + 1, k', s, by simp [hc, h], rfl, by simp; omega⟩
        | cons x p => exact ⟨(x + 1) :: p, k, k', s, by simp [hc, h], rfl, rfl⟩

/-- Every letter except the last one is the size of a column that ends at a gap with value `0`. -/
theorem exists_col_eq (l : Fin N → Fin 2) {c : ℕ} (hc : c + 1 < (columnWord l).length) :
    ∃ q, l q = 0 ∧ col l q.castSucc = c := by
  induction N generalizing c with
  | zero => simp [columnWord] at hc
  | succ N ih =>
    rcases eq_zero_or_eq_one (l 0) with h | h
    · cases c with
      | zero => exact ⟨0, h, col_zero l⟩
      | succ c =>
        rw [columnWord_of_zero h, List.length_cons] at hc
        obtain ⟨q, hq, hqc⟩ := ih (Fin.tail l) (Nat.lt_of_succ_lt_succ hc)
        exact ⟨q.succ, hq, by rw [← Fin.succ_castSucc, col_succ_eq, hqc, h]; simp [add_comm]⟩
    · rw [columnWord_of_one h, List.length_modifyHead] at hc
      obtain ⟨q, hq, hqc⟩ := ih (Fin.tail l) hc
      exact ⟨q.succ, hq, by rw [← Fin.succ_castSucc, col_succ_eq, hqc, h]; simp⟩

end TopComb.ConfigurationCells
