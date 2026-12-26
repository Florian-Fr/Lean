module

public import TauCeti.GroupTheory.Perm.Coxeter
public import TopComb.SubwordComplexes.Words
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fin.Rev

/-!
# Demazure products of words of diagonals

Let `k` and `r` be natural numbers. A pair `(a, b)` with `a + k < b ≤ a + k + r + 1` is a letter for
the symmetric group of `r + 2` elements: it stands for the transposition of `b - a - k - 1` and
`b - a - k`. A finite set `T` of such pairs, in lexicographic order, gives a word. This file
describes the Demazure product `w` of this word by chains of pairs that do not belong to `T`: the
numbers `|{i < p | w i < j}|` satisfy the recursion of the lengths of the longest increasing chains.

* `TopComb.Multitriangulation.low_demazureProd_concat`: the effect of one letter on these numbers.
* `TopComb.Multitriangulation.demazure_eq_revPerm_iff`: **the Demazure product is the permutation
  `i ↦ r + 1 - i`, the longest element, if and only if there is no chain**
  `(a₀, b₀), …, (a_k, b_k)` of `k + 1` pairs outside of `T` with
  `a₀ < … < a_k < b₀ < … < b_k < 2 k + r + 2`.

This is used for the multitriangulations of a convex polygon.

## References

* C. Stump, *A new perspective on k-triangulations*, arXiv:1009.4101.
* A. Knutson and E. Miller, *Subword complexes in Coxeter groups*, arXiv:math/0309259.
-/

@[expose] public section

open Finset TauCeti TauCeti.BraidGroup

namespace TopComb.Multitriangulation

open SubwordComplex

/-! ### Chains of pairs outside of a set -/

/-- `HasChain T c t a b`: there are pairs `(x₁, y₁), …, (x_t, y_t)` outside of `T` with
`x₁ < … < x_t < a` and `c ≤ y₁ < … < y_t < b`. -/
def HasChain (T : Finset (ℕ ×ₗ ℕ)) (c : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | t + 1, a, b => ∃ x y, x < a ∧ y < b ∧ c ≤ y ∧ toLex (x, y) ∉ T ∧ HasChain T c t x y

variable {T T' : Finset (ℕ ×ₗ ℕ)} {c t a b a' b' j p k r : ℕ}

theorem HasChain.mono (h : HasChain T c t a b) (ha : a ≤ a') (hb : b ≤ b') :
    HasChain T c t a' b' := by
  cases t with
  | zero => trivial
  | succ t =>
    obtain ⟨x, y, h₁, h₂, h₃⟩ := h
    exact ⟨x, y, h₁.trans_le ha, h₂.trans_le hb, h₃⟩

theorem HasChain.of_forall (h : HasChain T c t a b)
    (hT : ∀ x < a, ∀ y < b, toLex (x, y) ∈ T' → toLex (x, y) ∈ T) : HasChain T' c t a b := by
  induction t generalizing a b with
  | zero => trivial
  | succ t ih =>
    obtain ⟨x, y, h₁, h₂, h₃, h₄, h₅⟩ := h
    exact ⟨x, y, h₁, h₂, h₃, fun h => h₄ (hT x h₁ y h₂ h), ih h₅ fun x' hx' y' hy' =>
      hT x' (hx'.trans h₁) y' (hy'.trans h₂)⟩

theorem HasChain.le (h : HasChain T c t a b) (ht : 0 < t) : t ≤ a ∧ t + c ≤ b := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    obtain ⟨x, y, h₁, h₂, h₃, -, h₅⟩ := h
    rcases t.eq_zero_or_pos with rfl | ht
    · omega
    · have := ih h₅ ht
      omega

theorem hasChain_empty (h₁ : t ≤ a) (h₂ : 0 < t → t + c ≤ b) : HasChain ∅ c t a b := by
  induction t generalizing a b with
  | zero => trivial
  | succ t ih =>
    have := h₂ t.succ_pos
    exact ⟨a - 1, b - 1, by omega, by omega, by omega, notMem_empty _,
      ih (by omega) fun _ => by omega⟩

theorem HasChain.succ (h : HasChain T c t a b) (hc : c ≤ b) (hT : toLex (a, b) ∉ T) :
    HasChain T c (t + 1) (a + 1) (b + 1) :=
  ⟨a, b, Nat.lt_succ_self a, Nat.lt_succ_self b, hc, hT, h⟩

theorem HasChain.pred (h : HasChain T c (t + 1) (a + 1) (b + 1)) : HasChain T c t a b := by
  obtain ⟨x, y, h₁, h₂, -, -, h₃⟩ := h
  exact h₃.mono (Nat.le_of_lt_succ h₁) (Nat.le_of_lt_succ h₂)

/-! ### The rank function of a permutation -/

/-- The number of the `i < p` with `w i < j`. -/
def low (w : Equiv.Perm (Fin (r + 2))) (j p : ℕ) : ℕ :=
  (univ.filter fun i : Fin (r + 2) => (i : ℕ) < p ∧ (w i : ℕ) < j).card

variable {w : Equiv.Perm (Fin (r + 2))}

theorem low_le (w : Equiv.Perm (Fin (r + 2))) (j p : ℕ) : low w j p ≤ p := by
  refine (card_le_card_of_injOn (fun i : Fin (r + 2) => (i : ℕ)) (t := range p) (fun i hi => ?_)
    fun i _ i' _ h => Fin.ext h).trans_eq (card_range p)
  exact mem_coe.2 (mem_range.2 (mem_filter.1 hi).2.1)

theorem low_mono (w : Equiv.Perm (Fin (r + 2))) (h : a ≤ b) (p : ℕ) : low w a p ≤ low w b p :=
  card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega

theorem low_succ (w : Equiv.Perm (Fin (r + 2))) (j : ℕ) (i : Fin (r + 2)) :
    low w j (i + 1) = low w j i + if (w i : ℕ) < j then 1 else 0 := by
  have h : (univ.filter fun x : Fin (r + 2) => (x : ℕ) < i + 1 ∧ (w x : ℕ) < j) =
      (univ.filter fun x : Fin (r + 2) => (x : ℕ) < i ∧ (w x : ℕ) < j) ∪
        if (w i : ℕ) < j then {i} else ∅ := by
    ext x
    have hx : x = i ↔ (x : ℕ) = i := Fin.ext_iff
    split_ifs with h
    · simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, hx]
      constructor
      · intro h'
        omega
      · rintro (h' | h')
        · omega
        · rw [← hx] at h'
          subst h'
          omega
    · simp only [mem_filter, mem_univ, true_and, mem_union, notMem_empty, or_false]
      constructor
      · rintro ⟨h₁, h₂⟩
        refine ⟨lt_of_le_of_ne (Nat.le_of_lt_succ h₁) fun h' => ?_, h₂⟩
        rw [← hx] at h'
        subst h'
        exact h h₂
      · rintro ⟨h₁, h₂⟩
        exact ⟨by omega, h₂⟩
  rw [low, h, card_union_of_disjoint, low]
  · split_ifs <;> simp
  · split_ifs
    · rw [disjoint_singleton_right]
      simp
    · exact disjoint_empty_right _

theorem low_one (hp : p ≤ r + 2) : low (1 : Equiv.Perm (Fin (r + 2))) j p = min p j := by
  induction p with
  | zero => exact Nat.le_zero.1 ((low_le _ j 0).trans (Nat.zero_min j).ge) |>.trans (by simp)
  | succ p ih =>
    have h : low (1 : Equiv.Perm (Fin (r + 2))) j (p + 1) = _ + if p < j then 1 else 0 :=
      low_succ 1 j ⟨p, by omega⟩
    rw [h, ih (by omega)]
    split_ifs <;> omega

private theorem strand_eq (i : Fin (r + 1)) : strand (n := r + 2) i = i.castSucc :=
  Fin.ext (val_strand (n := r + 2) i)

private theorem strandSucc_eq (i : Fin (r + 1)) : strandSucc (n := r + 2) i = i.succ :=
  Fin.ext (val_strandSucc (n := r + 2) i)

private theorem isRightDescent_iff {i : Fin (r + 1)} :
    (permCoxeterSystem (r + 2)).IsRightDescent w i ↔ w i.succ < w i.castSucc := by
  rw [← strand_eq, ← strandSucc_eq]
  exact isRightDescent_permCoxeterSystem_iff

/-- The product with an adjacent transposition changes only one of the numbers. -/
theorem low_mul_simple_of_ne (w : Equiv.Perm (Fin (r + 2))) (i : Fin (r + 1))
    (hp : p ≠ i + 1) : low (w * (permCoxeterSystem (r + 2)).simple i) j p = low w j p := by
  rw [permCoxeterSystem_simple, transposition_eq_swap, low, low]
  refine card_equiv (Equiv.swap (strand i) (strandSucc i)) fun x => ?_
  rw [mem_filter, mem_filter]
  refine and_congr (iff_of_true (mem_univ _) (mem_univ _)) (and_congr ?_ Iff.rfl)
  have h₁ : ((strand i : Fin (r + 2)) : ℕ) = i := val_strand (n := r + 2) i
  have h₂ : ((strandSucc i : Fin (r + 2)) : ℕ) = i + 1 := val_strandSucc (n := r + 2) i
  by_cases hx : x = strand i
  · rw [hx, Equiv.swap_apply_left, h₁, h₂]
    omega
  by_cases hx' : x = strandSucc i
  · rw [hx', Equiv.swap_apply_right, h₁, h₂]
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne hx hx']

/-- The numbers for a permutation that maps `i + 1` to a smaller number than `i`. -/
theorem low_eq_of_lt {i : Fin (r + 1)} (h : w i.succ < w i.castSucc) :
    low w j (i + 1) = max (low w j i) (low w j (i + 2) - 1) := by
  have h₁ : low w j (i + 1) = low w j i + _ := low_succ w j i.castSucc
  have h₂ : low w j (i + 2) = low w j (i + 1) + _ := low_succ w j i.succ
  have h₃ : (w i.succ : ℕ) < w i.castSucc := h
  split_ifs at h₁ h₂ <;> omega

/-- The numbers for a permutation that maps `i` to a smaller number than `i + 1`. -/
theorem low_mul_simple {i : Fin (r + 1)} (h : w i.castSucc < w i.succ) :
    low (w * (permCoxeterSystem (r + 2)).simple i) j (i + 1) =
      max (low w j i) (low w j (i + 2) - 1) := by
  have h₁ : (w * (permCoxeterSystem (r + 2)).simple i) i.succ = w i.castSucc := by
    rw [permCoxeterSystem_simple, transposition_eq_swap, Equiv.Perm.mul_apply,
      strand_eq, strandSucc_eq, Equiv.swap_apply_right]
  have h₂ : (w * (permCoxeterSystem (r + 2)).simple i) i.castSucc = w i.succ := by
    rw [permCoxeterSystem_simple, transposition_eq_swap, Equiv.Perm.mul_apply,
      strand_eq, strandSucc_eq, Equiv.swap_apply_left]
  rw [low_eq_of_lt (by rw [h₁, h₂]; exact h), low_mul_simple_of_ne w i (by omega),
    low_mul_simple_of_ne w i (by omega)]

/-- **The Demazure product and the rank function.** If a letter `i` is added at the end of a word,
only the number for `p = i + 1` changes. -/
theorem low_demazureProd_concat (ω : List (Fin (r + 1))) (i : Fin (r + 1)) (j p : ℕ) :
    low ((permCoxeterSystem (r + 2)).demazureProd (ω ++ [i])) j p =
      if p = i + 1 then max (low ((permCoxeterSystem (r + 2)).demazureProd ω) j i)
        (low ((permCoxeterSystem (r + 2)).demazureProd ω) j (i + 2) - 1)
      else low ((permCoxeterSystem (r + 2)).demazureProd ω) j p := by
  set w := (permCoxeterSystem (r + 2)).demazureProd ω with hw
  by_cases hd : (permCoxeterSystem (r + 2)).IsRightDescent w i
  · rw [CoxeterSystem.demazureProd_append_singleton_of_isRightDescent _ hd, ← hw]
    split_ifs with hp
    · rw [hp]
      exact low_eq_of_lt (isRightDescent_iff.1 hd)
    · rfl
  · rw [CoxeterSystem.demazureProd_append_singleton_of_not_isRightDescent _ hd, ← hw]
    split_ifs with hp
    · rw [hp]
      refine low_mul_simple (lt_of_le_of_ne (not_lt.1 fun h =>
        hd (isRightDescent_iff.2 h)) fun h => ?_)
      exact absurd (w.injective h) i.castSucc_lt_succ.ne
    · exact low_mul_simple_of_ne w i hp

/-! ### The word of a set of pairs -/

variable (k r) in
/-- The letter of a pair `(a, b)`: the transposition of `b - a - k - 1` and `b - a - k`. -/
def letter (x : ℕ ×ₗ ℕ) : Fin (r + 1) := Fin.ofNat (r + 1) ((ofLex x).2 - (ofLex x).1 - k - 1)

variable (k r) in
/-- The Demazure product of the word of a set of pairs in lexicographic order. -/
noncomputable def demazure (T : Finset (ℕ ×ₗ ℕ)) : Equiv.Perm (Fin (r + 2)) :=
  (permCoxeterSystem (r + 2)).demazureProd (subword (letter k r) T)

/-- The pairs `(a, b)` that give letters: `a + k < b ≤ a + k + r + 1`. -/
def IsAdmissible (k r : ℕ) (x : ℕ ×ₗ ℕ) : Prop :=
  (ofLex x).1 + k < (ofLex x).2 ∧ (ofLex x).2 ≤ (ofLex x).1 + k + r + 1

theorem letter_val (h : IsAdmissible k r (toLex (a, b))) : (letter k r (toLex (a, b)) : ℕ) =
    b - a - k - 1 := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [ofLex_toLex] at h₁ h₂
  rw [letter, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by simp only [ofLex_toLex]; omega)

/-- The upper bound for the rank function by chains. -/
private def HasUpper (T : Finset (ℕ ×ₗ ℕ)) (k r p a : ℕ) : Prop :=
  ∀ j, 1 ≤ low (demazure k r T) j p →
    HasChain T (j + k) (low (demazure k r T) j p + a - j) a (a + p + k)

/-- The lower bound for the rank function by chains. -/
private def HasLower (T : Finset (ℕ ×ₗ ℕ)) (k r p a : ℕ) : Prop :=
  ∀ j t, HasChain T (j + k) t a (a + p + k) → j + t ≤ a + p →
    j + t ≤ low (demazure k r T) j p + a

private theorem HasUpper.succ (h : HasUpper T k r p a) (hT : toLex (a, a + p + k) ∉ T) :
    HasUpper T k r p (a + 1) := by
  intro j hj
  have h₁ := h j hj
  have h₂ := low_le (demazure k r T) j p
  by_cases h₃ : j ≤ low (demazure k r T) j p + a
  · have := h₁.succ (by omega) hT
    rwa [show low (demazure k r T) j p + a - j + 1 =
      low (demazure k r T) j p + (a + 1) - j by omega,
      show a + p + k + 1 = a + 1 + p + k by omega] at this
  · rw [show low (demazure k r T) j p + (a + 1) - j = 0 by omega]
    trivial

private theorem HasUpper.of_le (h : HasUpper T k r p a) (hab : a ≤ b)
    (hT : ∀ x, a ≤ x → toLex (x, x + p + k) ∉ T) : HasUpper T k r p b := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hb ih => exact ih.succ (hT b hb)

private theorem HasLower.succ (h : HasLower T k r p a) : HasLower T k r p (a + 1) := by
  intro j t ht htp
  cases t with
  | succ t =>
    rw [show a + 1 + p + k = a + p + k + 1 by omega] at ht
    have := h j t ht.pred (by omega)
    omega
  | zero =>
    rcases Nat.lt_or_ge (a + p) j with h' | h'
    · have h₁ := h (a + p) 0 trivial (by omega)
      have h₂ := low_mono (demazure k r T) (show a + p ≤ j by omega) p
      omega
    · have := h j 0 trivial (by omega)
      omega

private theorem HasLower.of_le (h : HasLower T k r p a) (hab : a ≤ b) : HasLower T k r p b := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hb ih => exact ih.succ

/-- **The rank function of the Demazure product and chains.** -/
private theorem hasUpper_and_hasLower (hT : ∀ x ∈ T, IsAdmissible k r x) (hp : p ≤ r + 2)
    (ha : ∀ x, toLex (x, x + p + k) ∈ T → x < a) :
    HasUpper T k r p a ∧ HasLower T k r p a := by
  induction T using Finset.induction_on_max generalizing p a with
  | empty =>
    have h (j : ℕ) : low (demazure k r ∅) j p = min p j := by
      rw [demazure, subword_empty, CoxeterSystem.demazureProd_nil, low_one hp]
    refine ⟨fun j _ => ?_, fun j t ht _ => ?_⟩
    · rw [h]
      exact hasChain_empty (by omega) fun _ => by omega
    · rw [h]
      rcases t.eq_zero_or_pos with rfl | h'
      · omega
      · have := ht.le h'
        omega
  | insert z T hz ih =>
    obtain ⟨⟨a₀, b₀⟩, rfl⟩ := toLex.surjective z
    have hT' : ∀ x ∈ T, IsAdmissible k r x := fun x hx => hT x (mem_insert_of_mem hx)
    have hz' := hT _ (mem_insert_self _ _)
    have hl := letter_val hz'
    obtain ⟨h₁, h₂⟩ := hz'
    simp only [ofLex_toLex] at h₁ h₂
    have hzT : ∀ {x y}, toLex (x, y) ∈ T → x < a₀ ∨ x = a₀ ∧ y < b₀ := fun h =>
      Prod.Lex.toLex_lt_toLex.1 (hz _ h)
    obtain ⟨i, hi⟩ : ∃ i, i = letter k r (toLex (a₀, b₀)) := ⟨_, rfl⟩
    rw [← hi] at hl
    have hlow (j p : ℕ) : low (demazure k r (insert (toLex (a₀, b₀)) T)) j p =
        if p = i + 1 then max (low (demazure k r T) j i) (low (demazure k r T) j (i + 2) - 1)
          else low (demazure k r T) j p := by
      rw [demazure, subword_insert_max hz, ← hi]
      exact low_demazureProd_concat _ i j p
    have hmem : ∀ {x y}, toLex (x, y) ∈ insert (toLex (a₀, b₀)) T →
        x = a₀ ∧ y = b₀ ∨ toLex (x, y) ∈ T := fun h =>
      (mem_insert.1 h).imp_left fun h => by simpa using h
    by_cases hpi : p = i + 1
    · -- the site of the new letter
      have hb₀ : b₀ = a₀ + p + k := by omega
      have haa₀ : a₀ < a := ha a₀ (by rw [← hb₀]; exact mem_insert_self _ _)
      have hU₁ := (ih hT' (p := i) (a := a₀ + 1) (by omega) fun x hx => by
        have := hzT hx; omega)
      have hU₂ := (ih hT' (p := i + 2) (a := a₀) (by omega) fun x hx => by
        have := hzT hx; omega)
      have hlow' (j : ℕ) := (hlow j p).trans (ite_eq_left hpi)
      constructor
      · refine HasUpper.of_le (a := a₀ + 1) (fun j hj => ?_) haa₀ fun x hx hx' => ?_
        · rw [hlow'] at hj ⊢
          rcases le_total (low (demazure k r T) j (i + 2) - 1) (low (demazure k r T) j i) with h | h
          · rw [max_eq_left h] at hj ⊢
            refine ((hU₁.1 j hj).of_forall fun x hx y hy hxy => ?_).mono le_rfl (by omega)
            exact (hmem hxy).resolve_left fun h => by omega
          · rw [max_eq_right h] at hj ⊢
            rw [show low (demazure k r T) j (i + 2) - 1 + (a₀ + 1) - j =
              low (demazure k r T) j (i + 2) + a₀ - j by omega]
            refine ((hU₂.1 j (by omega)).of_forall fun x hx y hy hxy => ?_).mono
              (Nat.le_succ a₀) (by omega)
            exact (hmem hxy).resolve_left fun h => by omega
        · rcases hmem hx' with h | h
          · omega
          · have := hzT h
            omega
      · refine HasLower.of_le (a := a₀ + 1) (fun j t ht htp => ?_) haa₀
        rw [hlow']
        cases t with
        | zero =>
          rcases Nat.lt_or_ge (a₀ + 1 + i) j with h | h
          · have := hU₂.2 j 0 trivial (by omega)
            omega
          · have := hU₁.2 j 0 trivial (by omega)
            omega
        | succ t =>
          obtain ⟨x, y, hx, hy, hc, hxy, h⟩ := ht
          have hxy' : toLex (x, y) ∉ T := fun h => hxy (mem_insert_of_mem h)
          have h' : HasChain T (j + k) t x y := h.of_forall fun x _ y _ h => mem_insert_of_mem h
          rcases Nat.lt_or_ge x a₀ with hxa | hxa
          · have h₃ : HasChain T (j + k) (t + 1) a₀ (a₀ + (i + 2) + k) :=
              ⟨x, y, hxa, by omega, hc, hxy', h'⟩
            have h₄ := h₃.le t.succ_pos
            have := hU₂.2 j (t + 1) h₃ (by omega)
            omega
          · have hyb : y ≠ b₀ := by
              rintro rfl
              exact hxy (by rw [show x = a₀ by omega]; exact mem_insert_self _ _)
            have h₃ : HasChain T (j + k) (t + 1) (a₀ + 1) (a₀ + 1 + i + k) :=
              ⟨x, y, hx, by omega, hc, hxy', h'⟩
            have h₄ := h₃.le t.succ_pos
            have := hU₁.2 j (t + 1) h₃ (by omega)
            omega
    · -- the other sites
      have hlow' (j : ℕ) := (hlow j p).trans (ite_eq_right hpi)
      have ha' : ∀ x, toLex (x, x + p + k) ∈ T → x < a := fun x hx => ha x (mem_insert_of_mem hx)
      constructor
      · obtain ⟨c, hca, hc, hc'⟩ : ∃ c ≤ a, (c = a ∨ c = a₀ + 1 ∧ p < i + 1 ∨ c = a₀ ∧ i + 1 < p) ∧
            (p < i + 1 ∧ c ≤ a₀ + 1 ∨ i + 1 < p ∧ c ≤ a₀) := by
          rcases Nat.lt_or_gt_of_ne hpi with h | h
          · rcases le_total a (a₀ + 1) with h' | h'
            · exact ⟨a, le_rfl, by omega, by omega⟩
            · exact ⟨a₀ + 1, h', by omega, by omega⟩
          · rcases le_total a a₀ with h' | h'
            · exact ⟨a, le_rfl, by omega, by omega⟩
            · exact ⟨a₀, h', by omega, by omega⟩
        have hU := (ih hT' (p := p) (a := c) hp fun x hx => by
          have h₃ := hzT hx
          have h₄ := ha' x hx
          omega).1
        refine HasUpper.of_le (a := c) (fun j hj => ?_) hca fun x hx hx' => ?_
        · rw [hlow'] at hj ⊢
          refine (hU j hj).of_forall fun x hx y hy hxy => (hmem hxy).resolve_left fun h => ?_
          omega
        · have h₅ := ha x hx'
          rcases hmem hx' with h | h
          · omega
          · have := hzT h
            omega
      · intro j t ht htp
        rw [hlow']
        exact (ih hT' hp ha').2 j t (ht.of_forall fun x _ y _ h => mem_insert_of_mem h) htp

/-! ### The longest element -/

theorem HasChain.of_le (h : HasChain T c t a b) {t' : ℕ} (ht : t' ≤ t) : HasChain T c t' a b := by
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ih (h.mono (Nat.le_succ a) (Nat.le_succ b)).pred

/-- A permutation that is above the reversing permutation at every place is equal to it. -/
theorem eq_revPerm_of_le {m : ℕ} {w : Equiv.Perm (Fin m)} (h : ∀ i, Fin.rev i ≤ w i) :
    w = Fin.revPerm := by
  have h₁ : ∑ i, (Fin.rev i : ℕ) = ∑ i, (w i : ℕ) :=
    (Equiv.sum_comp Fin.revPerm fun i : Fin m => (i : ℕ)).trans
      (Equiv.sum_comp w fun i : Fin m => (i : ℕ)).symm
  have h₂ := (Finset.sum_eq_sum_iff_of_le fun i _ => Fin.val_fin_le.2 (h i)).1 h₁
  exact Equiv.ext fun i => (Fin.ext (h₂ i (mem_univ i))).symm

/-- **The Demazure product and chains.** Let `T` be a set of pairs `(a, b)` with
`a + k < b ≤ a + k + r + 1` and `b < 2 k + r + 2`. The Demazure product of the word of `T` is the
longest element `i ↦ r + 1 - i` if and only if there are no pairs `(a₀, b₀), …, (a_k, b_k)` outside
of `T` with `a₀ < … < a_k < c ≤ b₀ < … < b_k < 2 k + r + 2` for some `c`. -/
theorem demazure_eq_revPerm_iff
    (hT : ∀ x ∈ T, IsAdmissible k r x ∧ (ofLex x).2 < 2 * k + r + 2) :
    demazure k r T = Fin.revPerm ↔ ∀ c, ¬HasChain T c (k + 1) c (2 * k + r + 2) := by
  have key (p : ℕ) (hp : p ≤ r + 2) := hasUpper_and_hasLower (a := r + 2 - p + k)
    (fun x hx => (hT x hx).1) hp fun x hx => by
      have := (hT _ hx).2
      simp only [ofLex_toLex] at this
      omega
  constructor
  · intro h c hc
    have h₁ := hc.le k.succ_pos
    have h₂ := (key (r + 2 - (c - k)) (by omega)).2 (c - k) (k + 1) (by
      convert hc using 1 <;> omega) (by omega)
    have h₃ : 0 < low (demazure k r T) (c - k) (r + 2 - (c - k)) := by omega
    obtain ⟨i, hi⟩ := card_pos.1 h₃
    obtain ⟨-, hi₁, hi₂⟩ := mem_filter.1 hi
    rw [h, Fin.revPerm_apply, Fin.val_rev] at hi₂
    omega
  · intro h
    refine eq_revPerm_of_le fun i => ?_
    by_contra hi
    have hi' : ((demazure k r T) i : ℕ) < Fin.rev i := not_le.1 hi
    rw [Fin.val_rev] at hi'
    have hpos : 1 ≤ low (demazure k r T) (r + 1 - i) (i + 1) :=
      card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, Nat.lt_succ_self _, by omega⟩⟩
    have h₁ := (key (i + 1) (by omega)).1 (r + 1 - i) hpos
    refine h (r + 1 - i + k) (HasChain.of_le (t' := k + 1) ?_ le_rfl)
    refine (h₁.of_le (t' := k + 1) (by omega)).mono (by omega) (by omega)

end TopComb.Multitriangulation
