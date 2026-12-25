module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

/-!
# Pairs of words of positive integers

The words `(k₁, …, k_s)` of positive integers that are not weakly decreasing words of powers of `2`
are arranged in pairs `(w, u)`, where `u` arises from `w` by adding two neighbouring letters `k`,
`k'` for which `(k + k').choose k` is odd.

* `IsGood b w`: the letters of `w` are powers of `2` with weakly decreasing exponents at most `b`;
* `WordPair b w u`: the pairs. If the word `w` begins with a good word with the last letter `2 ^ e`
  and the next letter `k` is divisible by `2 ^ (e + 1)`, then `u` has the letter `2 ^ e + k` instead
  of these two;
* `isGood_or_wordPair`: every word is good or belongs to a pair;
* `WordPair.left_unique`, `WordPair.right_unique`, `WordPair.not_wordPair`: it belongs to at most
  one pair;
* `OddMerge w u`: `u` arises from `w` by adding neighbours with an odd binomial coefficient;
* `WordPair.le_of_oddMerge`: if `(w, a)` and `(w', u)` are pairs and `OddMerge w u`, then `w' ≤ w`
  in the lexicographic order.
-/

namespace TopComb.ConfigurationCells

/-- The letters of the word are powers of `2` whose exponents are at most `b` and weakly
decreasing. -/
inductive IsGood : ℕ → List ℕ → Prop
  | nil (b : ℕ) : IsGood b []
  | cons {b e : ℕ} {w : List ℕ} : e ≤ b → IsGood e w → IsGood b (2 ^ e :: w)

/-- The pairs of words. -/
inductive WordPair : ℕ → List ℕ → List ℕ → Prop
  | merge {b e k : ℕ} (w : List ℕ) : e ≤ b → 0 < k → 2 ^ (e + 1) ∣ k →
      WordPair b (2 ^ e :: k :: w) ((2 ^ e + k) :: w)
  | cons {b e : ℕ} {w u : List ℕ} : e ≤ b → WordPair e w u → WordPair b (2 ^ e :: w) (2 ^ e :: u)

/-- The second word arises from the first one by adding two neighbouring letters `k` and `k'` such
that `(k + k').choose k` is odd. -/
inductive OddMerge : List ℕ → List ℕ → Prop
  | here {k k' : ℕ} (w : List ℕ) : Odd ((k + k').choose k) → OddMerge (k :: k' :: w) ((k + k') :: w)
  | cons (k : ℕ) {w u : List ℕ} : OddMerge w u → OddMerge (k :: w) (k :: u)

/-! ### Lowest binary digits -/

theorem le_of_two_pow_add_eq {e e' k k' : ℕ} (hk : 2 ^ (e + 1) ∣ k) (h : 2 ^ e + k = 2 ^ e' + k')
    (hk' : 2 ^ (e' + 1) ∣ k') : e' ≤ e := by
  by_contra! hlt
  have h₁ : 2 ^ (e + 1) ∣ 2 ^ e' + k' :=
    (pow_dvd_pow 2 hlt).add ((pow_dvd_pow 2 (by omega)).trans hk')
  rw [← h] at h₁
  have := Nat.le_of_dvd (by positivity) ((Nat.dvd_add_left hk).mp h₁)
  exact absurd ((Nat.pow_le_pow_iff_right (by norm_num)).mp this) (by omega)

/-- The lowest binary digit of a number is unique. -/
theorem eq_of_two_pow_add_eq {e e' k k' : ℕ} (hk : 2 ^ (e + 1) ∣ k) (hk' : 2 ^ (e' + 1) ∣ k')
    (h : 2 ^ e + k = 2 ^ e' + k') : e = e' ∧ k = k' := by
  obtain rfl : e = e' :=
    le_antisymm (le_of_two_pow_add_eq hk' h.symm hk) (le_of_two_pow_add_eq hk h hk')
  exact ⟨rfl, by omega⟩

theorem not_dvd_two_pow_add {e e' k : ℕ} (hk : 2 ^ (e + 1) ∣ k) (he : e ≤ e') :
    ¬ 2 ^ (e' + 1) ∣ 2 ^ e + k := fun h ↦ by
  have := (Nat.dvd_add_left hk).mp ((pow_dvd_pow 2 (by omega)).trans h)
  exact absurd ((Nat.pow_le_pow_iff_right (by norm_num)).mp
    (Nat.le_of_dvd (by positivity) this)) (by omega)

theorem not_dvd_two_pow {e e' : ℕ} (he : e ≤ e') : ¬ 2 ^ (e' + 1) ∣ 2 ^ e :=
  not_dvd_two_pow_add (k := 0) (dvd_zero _) he

/-- Every positive number has a lowest binary digit. -/
theorem exists_two_pow_add {k : ℕ} (hk : 0 < k) : ∃ e r, 2 ^ (e + 1) ∣ r ∧ k = 2 ^ e + r := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  obtain ⟨t, rfl⟩ := hm
  exact ⟨e, 2 ^ (e + 1) * t, dvd_mul_right _ _, by ring⟩

/-- The binomial coefficient of `2 ^ e + k` and `2 ^ e` is odd if `k` is divisible by
`2 ^ (e + 1)`. -/
theorem odd_choose_two_pow {e k : ℕ} (hk : 2 ^ (e + 1) ∣ k) : Odd ((2 ^ e + k).choose (2 ^ e)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, rfl⟩ := hk
  induction e with
  | zero =>
    simp only [zero_add, pow_zero, pow_one, Nat.choose_one_right]
    exact ⟨t, by ring⟩
  | succ e ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 * (2 ^ e + 2 ^ (e + 1) * t)) (k := 2 * 2 ^ e) (p := 2)
    rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_div_cancel_left _ two_pos, Nat.choose_self, one_mul] at h
    have h₁ : (2 ^ (e + 1) + 2 ^ (e + 1 + 1) * t).choose (2 ^ (e + 1)) =
        (2 * (2 ^ e + 2 ^ (e + 1) * t)).choose (2 * 2 ^ e) := by congr 1 <;> ring
    rw [h₁]
    exact Nat.odd_iff.mpr (Eq.trans h (Nat.odd_iff.mp ih))

/-- The binomial coefficient of two equal positive letters is even. -/
theorem not_odd_choose_self {k : ℕ} (hk : 0 < k) : ¬ Odd ((k + k).choose k) := by
  rw [Nat.not_odd_iff_even, ← two_mul]
  exact even_iff_two_dvd.mpr (Nat.two_dvd_centralBinom_of_one_le hk)

/-! ### Properties of the pairs -/

namespace WordPair

variable {b b' : ℕ} {w w' u u' a : List ℕ}

theorem not_dvd_left {k : ℕ} (h : WordPair b (k :: w) u) : ¬ 2 ^ (b + 1) ∣ k := by
  cases h with
  | merge _ he _ _ => exact not_dvd_two_pow he
  | cons he _ => exact not_dvd_two_pow he

theorem not_dvd_right {k : ℕ} (h : WordPair b w (k :: u)) : ¬ 2 ^ (b + 1) ∣ k := by
  cases h with
  | merge _ he _ hk => exact not_dvd_two_pow_add hk he
  | cons he _ => exact not_dvd_two_pow he

/-- The first letter of the first word of a pair is a power of `2`. -/
theorem exists_eq_cons (h : WordPair b w u) : ∃ e ≤ b, ∃ v, w = 2 ^ e :: v := by
  cases h with
  | merge _ he _ _ => exact ⟨_, he, _, rfl⟩
  | cons he _ => exact ⟨_, he, _, rfl⟩

/-- The second word of a pair determines the first one. -/
theorem left_unique (h : WordPair b w u) (h' : WordPair b' w' u) : w = w' := by
  induction h generalizing b' w' with
  | @merge b e k v he hk hd =>
    generalize hu : (2 ^ e + k) :: v = u at h'
    cases h' with
    | merge v' _ _ hd' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
      obtain ⟨rfl, rfl⟩ := eq_of_two_pow_add_eq hd hd' h₁
      rfl
    | cons _ _ =>
      have := (eq_of_two_pow_add_eq hd (dvd_zero _) (List.cons_eq_cons.mp hu).1).2
      omega
  | @cons b e v v' he hv ih =>
    generalize hu : 2 ^ e :: v' = u at h'
    cases h' with
    | merge _ _ _ hd' =>
      have := (eq_of_two_pow_add_eq (dvd_zero _) hd' (List.cons_eq_cons.mp hu).1).2
      omega
    | cons _ hv' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
      obtain ⟨rfl, -⟩ := eq_of_two_pow_add_eq (dvd_zero _) (dvd_zero _) h₁
      rw [ih hv']

/-- The first word of a pair determines the second one. -/
theorem right_unique (h : WordPair b w u) (h' : WordPair b' w u') : u = u' := by
  induction h generalizing b' u' with
  | @merge b e k v he hk hd =>
    generalize hw : 2 ^ e :: k :: v = w at h'
    cases h' with
    | merge v' _ _ hd' =>
      obtain ⟨h₁, h₂⟩ := List.cons_eq_cons.mp hw
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp h₂
      rw [h₁]
    | cons _ hv' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hw
      obtain ⟨rfl, -⟩ := eq_of_two_pow_add_eq (dvd_zero _) (dvd_zero _) h₁
      exact absurd hd hv'.not_dvd_left
  | @cons b e v v' he hv ih =>
    generalize hw : 2 ^ e :: v = w at h'
    cases h' with
    | merge _ _ _ hd' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hw
      obtain ⟨rfl, -⟩ := eq_of_two_pow_add_eq (dvd_zero _) (dvd_zero _) h₁
      exact absurd hd' hv.not_dvd_left
    | cons _ hv' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hw
      obtain ⟨rfl, -⟩ := eq_of_two_pow_add_eq (dvd_zero _) (dvd_zero _) h₁
      rw [ih hv']

/-- The second word of a pair is not the first word of a pair. -/
theorem not_wordPair (h : WordPair b w u) : ¬ WordPair b' u u' := by
  intro h'
  induction h generalizing b' u' with
  | @merge b e k v he hk hd =>
    obtain ⟨e', -, v', hv'⟩ := h'.exists_eq_cons
    have := (eq_of_two_pow_add_eq hd (dvd_zero _) (List.cons_eq_cons.mp hv').1).2
    omega
  | @cons b e v v' he hv ih =>
    generalize hu : 2 ^ e :: v' = u at h'
    cases h' with
    | merge _ _ _ hd' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
      obtain ⟨rfl, -⟩ := eq_of_two_pow_add_eq (dvd_zero _) (dvd_zero _) h₁
      exact hv.not_dvd_right hd'
    | cons _ hv' =>
      obtain ⟨-, rfl⟩ := List.cons_eq_cons.mp hu
      exact ih hv'

/-- The second word of a pair arises from the first one by adding neighbours with an odd binomial
coefficient. -/
theorem oddMerge (h : WordPair b w u) : OddMerge w u := by
  induction h with
  | merge v _ _ hd => exact .here v (odd_choose_two_pow hd)
  | cons _ _ ih => exact .cons _ ih

theorem sum_eq (h : WordPair b w u) : w.sum = u.sum := by
  induction h with
  | merge v _ _ _ => simp [add_assoc]
  | cons _ _ ih => simp [ih]

theorem pos (h : WordPair b w u) (hu : ∀ k ∈ u, 0 < k) : ∀ k ∈ w, 0 < k := by
  induction h with
  | merge v _ hk _ => simp_all
  | cons _ _ ih => simp_all

theorem pos_right (h : WordPair b w u) (hw : ∀ k ∈ w, 0 < k) : ∀ k ∈ u, 0 < k := by
  induction h with
  | merge v _ hk _ => simp_all
  | cons _ _ ih => simp_all

theorem length_eq (h : WordPair b w u) : w.length = u.length + 1 := by
  induction h with
  | merge v _ _ _ => simp
  | cons _ _ ih => simp [ih]

/-- The first word of a pair has a letter that is larger than one, so its length is smaller than its
sum. -/
theorem length_lt_sum (h : WordPair b w u) (hw : ∀ k ∈ w, 0 < k) : w.length < w.sum := by
  have hle (v : List ℕ) (hv : ∀ k ∈ v, 0 < k) : v.length ≤ v.sum := by
    induction v with
    | nil => simp
    | cons k v ih =>
      have := hv k (by simp)
      have := ih fun k hk ↦ hv k (by simp [hk])
      simp only [List.length_cons, List.sum_cons]
      omega
  induction h with
  | @merge b e k v _ hk hd =>
    have h₁ := hle v fun k hk ↦ hw k (by simp [hk])
    have h₂ : 2 ^ (e + 1) ≤ k := Nat.le_of_dvd hk hd
    have h₃ : 0 < 2 ^ e := by positivity
    rw [pow_succ] at h₂
    simp only [List.length_cons, List.sum_cons]
    omega
  | @cons b e v _ _ _ ih =>
    have h₁ := ih fun k hk ↦ hw k (by simp [hk])
    have h₃ : 0 < 2 ^ e := by positivity
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Let `(w, a)` and `(w', u)` be pairs such that `u` arises from `w` by adding neighbours with an
odd binomial coefficient. Then `w'` is at most `w` in the lexicographic order. -/
theorem le_of_oddMerge (h : WordPair b w a) (hm : OddMerge w u) (h' : WordPair b w' u) :
    w' ≤ w := by
  have hlt {e e' : ℕ} (h : e < e') : 2 ^ e < 2 ^ e' := Nat.pow_lt_pow_right (by norm_num) h
  induction h generalizing w' u with
  | @merge b e k v he hk hd =>
    cases hm with
    | here _ _ => exact (h'.left_unique (.merge v he hk hd)).le
    | @cons _ _ u hm =>
      -- the first letter `k` of the rest is larger than the first letter of the rest of `w'`
      generalize hu : 2 ^ e :: u = u' at h'
      cases h' with
      | merge _ _ _ hd' =>
        have := (eq_of_two_pow_add_eq (dvd_zero _) hd' (List.cons_eq_cons.mp hu).1).2
        omega
      | cons _ hv' =>
        obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
        obtain ⟨rfl, -⟩ := eq_of_two_pow_add_eq (dvd_zero _) (dvd_zero _) h₁
        obtain ⟨e', he', v', rfl⟩ := hv'.exists_eq_cons
        have h₂ := Nat.le_of_dvd hk hd
        have h₃ := hlt (Nat.lt_succ_of_le he')
        exact (List.cons_lt_cons_iff.mpr (.inr ⟨rfl, List.cons_lt_cons_iff.mpr
          (.inl (h₃.trans_le h₂))⟩)).le
  | @cons b e v a he hv ih =>
    cases hm with
    | @here _ k' v₂ ho =>
      obtain ⟨e', he', v', hv'⟩ := hv.exists_eq_cons
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hv'
      have hlt' : e' < e := lt_of_le_of_ne he' (by
        rintro rfl
        exact not_odd_choose_self (by positivity) ho)
      obtain ⟨e'', -, v'', rfl⟩ := h'.exists_eq_cons
      refine (List.cons_lt_cons_iff.mpr (.inl (hlt ?_))).le
      generalize hu : (2 ^ e + 2 ^ e') :: v₂ = u at h'
      have hd : 2 ^ (e' + 1) ∣ 2 ^ e := pow_dvd_pow 2 hlt'
      generalize hw : 2 ^ e'' :: v'' = w' at h'
      cases h' with
      | merge _ _ _ hd' =>
        have h₁ := (List.cons_eq_cons.mp hu).1
        have h₂ := (eq_of_two_pow_add_eq (dvd_zero _) (dvd_zero _) (List.cons_eq_cons.mp hw).1).1
        rw [add_comm] at h₁
        rw [h₂, ← (eq_of_two_pow_add_eq hd hd' h₁).1]
        exact hlt'
      | cons _ _ =>
        have h₁ := (List.cons_eq_cons.mp hu).1
        rw [add_comm] at h₁
        have := (eq_of_two_pow_add_eq hd (dvd_zero _) h₁).2
        have : 0 < 2 ^ e := by positivity
        omega
    | @cons _ _ u hm =>
      generalize hu : 2 ^ e :: u = u' at h'
      cases h' with
      | merge _ _ _ hd' =>
        have := (eq_of_two_pow_add_eq (dvd_zero _) hd' (List.cons_eq_cons.mp hu).1).2
        omega
      | cons _ hv' =>
        obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
        obtain ⟨rfl, -⟩ := eq_of_two_pow_add_eq (dvd_zero _) (dvd_zero _) h₁
        rcases (ih hm hv').eq_or_lt with h | h
        · rw [h]
        · exact (List.cons_lt_cons_iff.mpr (.inr ⟨rfl, h⟩)).le

end WordPair

/-! ### Words that belong to no pair -/

theorem isGood_or_wordPair_or_dvd (w : List ℕ) (hw : ∀ k ∈ w, 0 < k) (b : ℕ) :
    IsGood b w ∨ (∃ u, WordPair b w u) ∨ (∃ u, WordPair b u w) ∨
      ∃ k v, w = k :: v ∧ 2 ^ (b + 1) ∣ k := by
  induction w generalizing b with
  | nil => exact .inl (.nil b)
  | cons k v ih =>
    have hv (k) (hk : k ∈ v) : 0 < k := hw k (List.mem_cons_of_mem _ hk)
    obtain ⟨e, r, hr, rfl⟩ := exists_two_pow_add (hw k List.mem_cons_self)
    by_cases he : e ≤ b
    · rcases Nat.eq_zero_or_pos r with rfl | hr₀
      · rcases ih hv e with h | ⟨u, h⟩ | ⟨u, h⟩ | ⟨k, v, rfl, hk⟩
        · exact .inl (.cons he h)
        · exact .inr (.inl ⟨_, .cons he h⟩)
        · exact .inr (.inr (.inl ⟨_, .cons he h⟩))
        · exact .inr (.inl ⟨_, .merge v he (hv k List.mem_cons_self) hk⟩)
      · exact .inr (.inr (.inl ⟨_, .merge v he hr₀ hr⟩))
    · exact .inr (.inr (.inr ⟨_, v, rfl, (pow_dvd_pow 2 (by omega)).add
        ((pow_dvd_pow 2 (by omega)).trans hr)⟩))

/-- A word of positive integers is good or belongs to a pair. -/
theorem isGood_or_wordPair {w : List ℕ} (hw : ∀ k ∈ w, 0 < k) :
    IsGood w.sum w ∨ (∃ u, WordPair w.sum w u) ∨ ∃ u, WordPair w.sum u w := by
  rcases isGood_or_wordPair_or_dvd w hw w.sum with h | h | h | ⟨k, v, hkv, hk⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · have hkw : k ∈ w := hkv ▸ List.mem_cons_self
    have h₁ := Nat.le_of_dvd (hw k hkw) hk
    have h₂ := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) k hkw
    have h₃ := (Nat.lt_succ_self w.sum).trans (Nat.lt_two_pow_self (n := w.sum + 1))
    omega

namespace IsGood

variable {b : ℕ} {w w' : List ℕ}

theorem le_two_pow (h : IsGood b w) : ∀ k ∈ w, k ≤ 2 ^ b := by
  induction h with
  | nil => simp
  | @cons b e w he _ ih =>
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) he
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨this, fun k hk ↦ (ih k hk).trans this⟩

theorem pairwise (h : IsGood b w) : w.Pairwise (· ≥ ·) := by
  induction h with
  | nil => exact .nil
  | cons _ h ih => exact .cons (fun k hk ↦ h.le_two_pow k hk) ih

/-- A good word is determined by the exponents of its letters. -/
theorem map_log (h : IsGood b w) : (w.map (Nat.log 2)).map (2 ^ ·) = w := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa [Nat.log_pow] using ih

/-- A good word is determined by the multiset of the exponents of its letters. -/
theorem eq_of_log_eq (h : IsGood b w) (h' : IsGood b w')
    (e : (w.map (Nat.log 2) : Multiset ℕ) = w'.map (Nat.log 2)) : w = w' := by
  have hp : w.Perm w' := by
    rw [← h.map_log, ← h'.map_log]
    exact (Multiset.coe_eq_coe.mp e).map _
  exact hp.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) h.pairwise h'.pairwise

end IsGood

end TopComb.ConfigurationCells
