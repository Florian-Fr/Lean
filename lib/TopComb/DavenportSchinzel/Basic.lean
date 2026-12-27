module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Function
public import Mathlib.Tactic.Ring
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Davenport–Schinzel sequences

A Davenport–Schinzel sequence of order `s` is a finite word without two equal adjacent letters that
does not contain an alternation `a b a b …` of length `s + 2` with `a ≠ b` as a subsequence, which
need not be contiguous. Words are lists over an arbitrary type of letters. The largest length of
such a word with `n` letters is denoted by `λ_s(n)`.

## Main definitions

* `TopComb.DavenportSchinzel.alternating a b k`: the word `a b a b …` of length `k`.
* `TopComb.IsDavenportSchinzel s w`: the word `w` is a Davenport–Schinzel sequence of order `s`.
* `TopComb.DavenportSchinzel.maxLength s n`: the number `λ_s(n)`.

## Main results

* `TopComb.IsDavenportSchinzel.length_le`: a Davenport–Schinzel sequence of order `s` whose letters
  belong to a set with `n` elements has length at most `1 + s * C(n, 2)`. So `λ_s(n)` is finite.
* `TopComb.IsDavenportSchinzel.length_le_maxLength`: the length is at most `λ_s(n)` for every type
  of letters; `TopComb.DavenportSchinzel.exists_length_eq_maxLength`: the maximum is attained.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.1.
-/

@[expose] public section

open List

namespace TopComb

variable {α β : Type*}

namespace DavenportSchinzel

/-! ### Alternating words -/

/-- The alternating word `a b a b …` of length `k`. -/
def alternating (a b : α) : ℕ → List α
  | 0 => []
  | k + 1 => a :: alternating b a k

@[simp]
theorem alternating_zero (a b : α) : alternating a b 0 = [] := rfl

theorem alternating_succ (a b : α) (k : ℕ) :
    alternating a b (k + 1) = a :: alternating b a k := rfl

@[simp]
theorem length_alternating (a b : α) (k : ℕ) : (alternating a b k).length = k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => rw [alternating_succ, length_cons, ih]

theorem getElem_alternating (a b : α) (k : ℕ) {i : ℕ} (hi : i < (alternating a b k).length) :
    (alternating a b k)[i] = if Even i then a else b := by
  induction k generalizing a b i with
  | zero => simp at hi
  | succ k ih =>
    cases i with
    | zero => simp [alternating_succ]
    | succ i =>
      simp only [alternating_succ, getElem_cons_succ, ih, Nat.even_add_one]
      by_cases h : Even i <;> simp [h]

theorem eq_or_eq_of_mem_alternating {a b x : α} {k : ℕ} (h : x ∈ alternating a b k) :
    x = a ∨ x = b := by
  induction k generalizing a b with
  | zero => simp at h
  | succ k ih =>
    rw [alternating_succ, mem_cons] at h
    exact h.elim Or.inl fun h => (ih h).symm

theorem map_alternating (f : α → β) (a b : α) (k : ℕ) :
    (alternating a b k).map f = alternating (f a) (f b) k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => rw [alternating_succ, map_cons, ih, alternating_succ]

/-- The last letter of an alternating word. -/
theorem alternating_succ_eq_append (a b : α) (k : ℕ) :
    alternating a b (k + 1) = alternating a b k ++ [if Even k then a else b] := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [alternating_succ, ih, alternating_succ, cons_append]
    by_cases h : Even k <;> simp [h, Nat.even_add_one]

theorem alternating_sublist_of_le (a b : α) {k l : ℕ} (h : k ≤ l) :
    alternating a b k <+ alternating a b l := by
  induction l, h using Nat.le_induction with
  | base => exact Sublist.refl _
  | succ l _ ih =>
    rw [alternating_succ_eq_append]
    exact ih.trans (sublist_append_left _ _)

theorem mem_alternating_left (a b : α) {k : ℕ} (h : 1 ≤ k) : a ∈ alternating a b k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact mem_cons_self

theorem mem_alternating_right (a b : α) {k : ℕ} (h : 2 ≤ k) : b ∈ alternating a b k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact mem_cons_of_mem _ mem_cons_self

/-- The reverse of an alternating word is alternating. -/
theorem reverse_alternating (a b : α) (k : ℕ) : (alternating a b k).reverse =
    if Even k then alternating b a k else alternating a b k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [alternating_succ, reverse_cons, ih]
    by_cases h : Even k
    · simp only [h, ite_true, Nat.even_add_one, not_true_eq_false, ite_false]
      rw [← alternating_succ, alternating_succ_eq_append, ite_eq_left h]
    · simp only [h, ite_false, Nat.even_add_one, not_false_eq_true, ite_true]
      rw [alternating_succ_eq_append, ite_eq_right h]

end DavenportSchinzel

open DavenportSchinzel

/-! ### Davenport–Schinzel sequences -/

/-- **A Davenport–Schinzel sequence of order `s`**: a word in which any two adjacent letters are
different and that has no alternation `a b a b …` of length `s + 2` with `a ≠ b` as a (not
necessarily contiguous) subsequence. -/
structure IsDavenportSchinzel (s : ℕ) (w : List α) : Prop where
  /-- Adjacent letters are different. -/
  isChain : w.IsChain (· ≠ ·)
  /-- There is no alternation of length `s + 2`. -/
  not_sublist : ∀ a b, a ≠ b → ¬ alternating a b (s + 2) <+ w

namespace IsDavenportSchinzel

variable {s t n : ℕ} {v w : List α}

theorem nil (s : ℕ) : IsDavenportSchinzel s ([] : List α) :=
  ⟨isChain_nil, fun _ _ _ h => by simpa [alternating_succ] using sublist_nil.1 h⟩

theorem singleton (s : ℕ) (a : α) : IsDavenportSchinzel s [a] :=
  ⟨isChain_singleton a, fun _ _ _ h => by simpa using h.length_le⟩

/-- A subsequence without equal adjacent letters is again a Davenport–Schinzel sequence. -/
theorem sublist (h : IsDavenportSchinzel s w) (hv : v <+ w) (hc : v.IsChain (· ≠ ·)) :
    IsDavenportSchinzel s v :=
  ⟨hc, fun a b hab h' => h.not_sublist a b hab (h'.trans hv)⟩

theorem of_infix (h : IsDavenportSchinzel s w) (hv : v <:+: w) : IsDavenportSchinzel s v :=
  h.sublist hv.sublist (h.isChain.infix hv)

theorem of_cons {a : α} (h : IsDavenportSchinzel s (a :: w)) : IsDavenportSchinzel s w :=
  h.of_infix (infix_cons_iff.2 (Or.inr infix_rfl))

theorem mono (h : IsDavenportSchinzel s w) (hst : s ≤ t) : IsDavenportSchinzel t w :=
  ⟨h.isChain, fun a b hab h' =>
    h.not_sublist a b hab ((alternating_sublist_of_le a b (by omega)).trans h')⟩

theorem reverse (h : IsDavenportSchinzel s w) : IsDavenportSchinzel s w.reverse := by
  refine ⟨isChain_reverse.2 (h.isChain.imp fun _ _ => Ne.symm), fun a b hab h' => ?_⟩
  have h1 := h'.reverse
  rw [reverse_reverse, reverse_alternating] at h1
  split_ifs at h1
  exacts [h.not_sublist b a hab.symm h1, h.not_sublist a b hab h1]

private theorem eq_of_map_eq_map {f : α → β} {S : Set α} (hf : Set.InjOn f S) {l₁ l₂ : List α}
    (h₁ : ∀ x ∈ l₁, x ∈ S) (h₂ : ∀ x ∈ l₂, x ∈ S) (h : l₁.map f = l₂.map f) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (map_eq_nil_iff.1 h.symm).symm
  | cons x l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons y l₂ =>
      rw [map_cons, map_cons, cons_eq_cons] at h
      rw [hf (h₁ x mem_cons_self) (h₂ y mem_cons_self) h.1,
        ih (fun x hx => h₁ x (mem_cons_of_mem _ hx)) (fun x hx => h₂ x (mem_cons_of_mem _ hx)) h.2]

/-- Renaming the letters, where different letters of the word get different names. -/
theorem map (h : IsDavenportSchinzel s w) {f : α → β} (hf : Set.InjOn f {x | x ∈ w}) :
    IsDavenportSchinzel s (w.map f) := by
  refine ⟨(isChain_map f).2 (h.isChain.imp_of_mem_imp fun a b ha hb hab => hf.ne ha hb hab),
    fun a b hab h' => ?_⟩
  obtain ⟨l, hl, hl'⟩ := sublist_map_iff.1 h'
  have ha := mem_alternating_left a b (k := s + 2) (by omega)
  have hb := mem_alternating_right a b (k := s + 2) (by omega)
  rw [hl', mem_map] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  refine h.not_sublist a' b' (ne_of_apply_ne f hab) ?_
  rw [← map_alternating] at hl'
  rwa [eq_of_map_eq_map hf (fun x hx => ?_) (fun x hx => hl.subset hx) hl']
  rcases eq_or_eq_of_mem_alternating hx with rfl | rfl
  exacts [hl.subset ha', hl.subset hb']

/-- A Davenport–Schinzel sequence of order `1` is a word without repeated letters. -/
theorem nodup (h : IsDavenportSchinzel 1 w) : w.Nodup := by
  induction w with
  | nil => exact nodup_nil
  | cons x w ih =>
    refine nodup_cons.2 ⟨fun hx => ?_, ih (h.of_cons)⟩
    cases w with
    | nil => simp at hx
    | cons y w =>
      have hxy : x ≠ y := (isChain_cons_cons.1 h.isChain).1
      refine h.not_sublist x y hxy ?_
      simp only [alternating_succ, alternating_zero]
      exact ((singleton_sublist.2 ((mem_cons.1 hx).resolve_left hxy)).cons_cons y).cons_cons x

theorem _root_.List.Nodup.isDavenportSchinzel (h : w.Nodup) (hs : 1 ≤ s) :
    IsDavenportSchinzel s w := by
  refine IsDavenportSchinzel.mono (s := 1) ⟨h.isChain, fun a b _ h' => ?_⟩ hs
  have := h'.nodup h
  simp [alternating_succ] at this

theorem one_iff_nodup : IsDavenportSchinzel 1 w ↔ w.Nodup :=
  ⟨nodup, fun h => h.isDavenportSchinzel le_rfl⟩

/-- A word for which no letter occurs in both of two consecutive parts. -/
theorem append (hs : 1 ≤ s) (hv : IsDavenportSchinzel s v) (hw : IsDavenportSchinzel s w)
    (hd : v.Disjoint w) : IsDavenportSchinzel s (v ++ w) := by
  refine ⟨isChain_append.2 ⟨hv.isChain, hw.isChain, fun x hx y hy hxy => ?_⟩, fun a b hab h => ?_⟩
  · subst hxy
    exact hd (mem_of_mem_getLast? hx) (mem_of_mem_head? hy)
  · obtain ⟨l₁, l₂, h1, h2, h3⟩ := sublist_append_iff.1 h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
    cases l₁ with
    | nil => exact hw.not_sublist a b hab (h1 ▸ h3)
    | cons x l₁ =>
      rw [alternating_succ, cons_append, cons_eq_cons] at h1
      obtain ⟨rfl, h1⟩ := h1
      have ha : a ∉ w := hd (h2.subset mem_cons_self)
      cases l₁ with
      | nil =>
        rw [nil_append] at h1
        exact ha (h3.subset (h1 ▸ mem_alternating_right b a (by omega)))
      | cons y l₁ =>
        rw [alternating_succ, cons_append, cons_eq_cons] at h1
        obtain ⟨rfl, h1⟩ := h1
        have hb : b ∉ w := hd (h2.subset (mem_cons_of_mem _ mem_cons_self))
        cases l₂ with
        | nil =>
          rw [append_nil] at h1
          exact hv.not_sublist a b hab (by rwa [alternating_succ, alternating_succ, h1])
        | cons z l₂ =>
          have hz : z ∈ alternating a b (r + 1) := h1 ▸ mem_append_right _ mem_cons_self
          rcases eq_or_eq_of_mem_alternating hz with rfl | rfl
          exacts [ha (h3.subset mem_cons_self), hb (h3.subset mem_cons_self)]

/-- For order at least `2` a letter that does not occur in the word can be added at both ends. -/
theorem cons_append_singleton (hs : 2 ≤ s) (hw : IsDavenportSchinzel s w) (h0 : w ≠ []) {z : α}
    (hz : z ∉ w) : IsDavenportSchinzel s (z :: w ++ [z]) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  refine ⟨isChain_append.2 ⟨isChain_cons.2 ⟨fun y hy => ?_, hw.isChain⟩, isChain_singleton z,
    fun x hx y hy => ?_⟩, fun a b hab h => ?_⟩
  · rintro rfl
    exact hz (mem_of_mem_head? hy)
  · rintro rfl
    rw [head?_cons, Option.mem_some_iff] at hy
    subst hy
    rw [getLast?_cons_of_ne_nil h0] at hx
    exact hz (mem_of_mem_getLast? hx)
  -- an alternation in `w z` without its last letter is an alternation in `w`
  have key : ∀ c d k, c ≠ d → alternating c d (k + 1) <+ w ++ [z] → alternating c d k <+ w ∧
      (alternating c d (k + 1) <+ w ∨ (if Even k then c else d) = z) := by
    intro c d k hcd h
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := sublist_append_iff.1 h
    rcases sublist_singleton.1 h3 with rfl | rfl
    · rw [append_nil] at h1
      exact ⟨(alternating_sublist_of_le c d k.le_succ).trans (h1 ▸ h2), Or.inl (h1 ▸ h2)⟩
    · rw [alternating_succ_eq_append] at h1
      obtain ⟨h4, h5⟩ := append_inj' h1 rfl
      exact ⟨h4 ▸ h2, Or.inr (by simpa using h5)⟩
  by_cases ha : a = z
  · subst ha
    rw [alternating_succ, cons_append, cons_sublist_cons] at h
    exact hz ((key b a (r + 2) hab.symm h).1.subset (mem_alternating_right b a (by omega)))
  · rw [cons_append, sublist_cons_iff] at h
    replace h := h.resolve_right fun ⟨l, h1, _⟩ => ha (cons_eq_cons.1 h1).1
    obtain ⟨h1, h2⟩ := key a b (r + 2 + 1) hab h
    rcases h2 with h2 | h2
    · exact hw.not_sublist a b hab h2
    · split_ifs at h2
      · exact ha h2
      · exact hz (h2 ▸ h1.subset (mem_alternating_right a b (by omega)))

/-! ### The length is bounded -/

open Classical in
/-- The largest length of an alternation of the letters `a` and `b` in the word `w`. -/
private noncomputable def altLength (w : List α) (p : α × α) : ℕ :=
  Nat.findGreatest (fun k => alternating p.1 p.2 k <+ w ∨ alternating p.2 p.1 k <+ w) w.length

private theorem altLength_spec (w : List α) (p : α × α) :
    alternating p.1 p.2 (altLength w p) <+ w ∨ alternating p.2 p.1 (altLength w p) <+ w := by
  classical
  exact Nat.findGreatest_spec
    (P := fun k => alternating p.1 p.2 k <+ w ∨ alternating p.2 p.1 k <+ w)
    (Nat.zero_le _) (Or.inl (nil_sublist w))

private theorem le_altLength {w : List α} {p : α × α} {k : ℕ}
    (h : alternating p.1 p.2 k <+ w ∨ alternating p.2 p.1 k <+ w) : k ≤ altLength w p := by
  classical
  refine Nat.le_findGreatest ?_ h
  rcases h with h | h <;> simpa using h.length_le

private theorem altLength_swap (w : List α) (p : α × α) : altLength w p.swap = altLength w p :=
  le_antisymm (le_altLength (altLength_spec w p.swap).symm) (le_altLength (altLength_spec w p).symm)

private theorem altLength_cons_ge (x : α) (w : List α) (p : α × α) :
    altLength w p ≤ altLength (x :: w) p :=
  le_altLength ((altLength_spec w p).imp (Sublist.cons x) (Sublist.cons x))

private theorem altLength_cons_cons {x y : α} (hxy : x ≠ y) (w : List α) :
    altLength (y :: w) (x, y) + 1 ≤ altLength (x :: y :: w) (x, y) := by
  rcases altLength_spec (y :: w) (x, y) with h | h
  · -- an alternation that begins with `x` can be extended by `y`
    exfalso
    have h1 : alternating x y (altLength (y :: w) (x, y)) <+ w := by
      cases hk : altLength (y :: w) (x, y) with
      | zero => exact nil_sublist w
      | succ k =>
        simp only [hk, alternating_succ] at h
        exact (sublist_cons_iff.1 h).resolve_right fun ⟨l, h1, _⟩ => hxy (cons_eq_cons.1 h1).1
    exact (le_altLength (w := y :: w) (p := (x, y)) (k := altLength (y :: w) (x, y) + 1)
      (Or.inr (h1.cons_cons y))).not_gt (Nat.lt_succ_self _)
  · exact le_altLength (Or.inl (h.cons_cons x))

private theorem altLength_le (h : IsDavenportSchinzel s w) {p : α × α} (hp : p.1 ≠ p.2) :
    altLength w p ≤ s + 1 := by
  by_contra hlt
  rcases altLength_spec w p with h1 | h1
  · exact h.not_sublist _ _ hp ((alternating_sublist_of_le _ _ (by omega)).trans h1)
  · exact h.not_sublist _ _ hp.symm ((alternating_sublist_of_le _ _ (by omega)).trans h1)

open Finset in
private theorem two_mul_length_le_sum [DecidableEq α] {S : Finset α} (hc : w.IsChain (· ≠ ·))
    (hS : ∀ x ∈ w, x ∈ S) :
    2 * (w.length - 1) ≤ ∑ p ∈ S.offDiag, (altLength w p - 1) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    cases w with
    | nil => simp
    | cons y w =>
      obtain ⟨hxy, hc⟩ := isChain_cons_cons.1 hc
      have hx := hS x mem_cons_self
      have hy := hS y (mem_cons_of_mem _ mem_cons_self)
      have h1 := ih hc fun z hz => hS z (mem_cons_of_mem _ hz)
      have h2 : 1 ≤ altLength (y :: w) (x, y) :=
        le_altLength (Or.inr ((nil_sublist w).cons_cons y))
      have h3 := altLength_cons_cons hxy w
      have h4 := altLength_swap (y :: w) (x, y)
      have h5 := altLength_swap (x :: y :: w) (x, y)
      have h6 : ∑ p ∈ S.offDiag, ((altLength (y :: w) p - 1) +
          ((if p = (x, y) then 1 else 0) + if p = (y, x) then 1 else 0)) ≤
          ∑ p ∈ S.offDiag, (altLength (x :: y :: w) p - 1) := by
        refine sum_le_sum fun p _ => ?_
        have h7 := altLength_cons_ge x (y :: w) p
        by_cases h8 : p = (x, y)
        · subst h8
          have : (x, y) ≠ (y, x) := fun h => hxy (Prod.ext_iff.1 h).1
          simp only [ite_true, this, ite_false]
          omega
        · by_cases h9 : p = (y, x)
          · subst h9
            simp only [Prod.swap_prod_mk] at h4 h5
            simp only [h8, ite_true, ite_false]
            omega
          · simp only [h8, h9, ite_false]
            omega
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
        ite_eq_left (mem_offDiag.2 ⟨hx, hy, hxy⟩),
        ite_eq_left (mem_offDiag.2 ⟨hy, hx, hxy.symm⟩)] at h6
      simp only [length_cons] at h1 ⊢
      omega

/-- **The length is bounded**: a Davenport–Schinzel sequence of order `s` whose letters belong to a
set with `n` elements has length at most `1 + s * C(n, 2)`. -/
theorem length_le (h : IsDavenportSchinzel s w) {S : Finset α} (hS : ∀ x ∈ w, x ∈ S) :
    w.length ≤ 1 + s * S.card.choose 2 := by
  classical
  have h1 := two_mul_length_le_sum h.isChain hS
  have h2 : ∑ p ∈ S.offDiag, (altLength w p - 1) ≤ ∑ _p ∈ S.offDiag, s :=
    Finset.sum_le_sum fun p hp => by
      have := altLength_le h (Finset.mem_offDiag.1 hp).2.2
      omega
  rw [Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul, Nat.cast_id] at h2
  have h3 : S.card.choose 2 * 2 = S.card * S.card - S.card := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd,
      Nat.mul_sub_one]
  rw [← h3] at h2
  have : S.card.choose 2 * 2 * s = 2 * (s * S.card.choose 2) := by ring
  omega

end IsDavenportSchinzel

namespace DavenportSchinzel

/-! ### The largest length -/

/-- **The number `λ_s(n)`**: the largest length of a Davenport–Schinzel sequence of order `s` with
letters from a set of `n` elements. -/
noncomputable def maxLength (s n : ℕ) : ℕ :=
  sSup {ℓ | ∃ w : List (Fin n), IsDavenportSchinzel s w ∧ w.length = ℓ}

private theorem bddAbove_length (s n : ℕ) :
    BddAbove {ℓ | ∃ w : List (Fin n), IsDavenportSchinzel s w ∧ w.length = ℓ} := by
  refine ⟨1 + s * n.choose 2, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  simpa using hw.length_le (S := Finset.univ) fun x _ => Finset.mem_univ x

/-- The number `λ_s(n)` is attained. -/
theorem exists_length_eq_maxLength (s n : ℕ) :
    ∃ w : List (Fin n), IsDavenportSchinzel s w ∧ w.length = maxLength s n := by
  have h : {ℓ | ∃ w : List (Fin n), IsDavenportSchinzel s w ∧ w.length = ℓ}.Nonempty :=
    ⟨0, [], .nil s, rfl⟩
  exact Nat.sSup_mem h (bddAbove_length s n)

/-- `λ_s(n) ≤ 1 + s * C(n, 2)`. -/
theorem maxLength_le_choose (s n : ℕ) : maxLength s n ≤ 1 + s * n.choose 2 := by
  obtain ⟨w, hw, h⟩ := exists_length_eq_maxLength s n
  rw [← h]
  simpa using hw.length_le (S := Finset.univ) fun x _ => Finset.mem_univ x

end DavenportSchinzel

/-- **The length of a Davenport–Schinzel sequence of order `s` is at most `λ_s(n)`** if its letters
belong to a set with at most `n` elements. -/
theorem IsDavenportSchinzel.length_le_maxLength {s n : ℕ} {w : List α}
    (h : IsDavenportSchinzel s w) {S : Finset α} (hS : ∀ x ∈ w, x ∈ S) (hn : S.card ≤ n) :
    w.length ≤ maxLength s n := by
  classical
  cases w with
  | nil => exact Nat.zero_le _
  | cons a w =>
    have ha : 0 < n := (Finset.card_pos.2 ⟨a, hS a mem_cons_self⟩).trans_le hn
    obtain ⟨e⟩ : Nonempty (S ↪ Fin n) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hn)
    have h1 := h.map (f := fun x => if hx : x ∈ S then e ⟨x, hx⟩ else ⟨0, ha⟩) (by
      intro x hx y hy hxy
      simp only [hS x hx, hS y hy, dite_true] at hxy
      simpa using e.injective hxy)
    exact le_csSup (bddAbove_length s n) ⟨_, h1, length_map _⟩

/-- The length of a Davenport–Schinzel sequence of order `s` over a finite type of letters. -/
theorem IsDavenportSchinzel.length_le_maxLength_card [Fintype α] {s : ℕ} {w : List α}
    (h : IsDavenportSchinzel s w) : w.length ≤ maxLength s (Fintype.card α) :=
  h.length_le_maxLength (S := Finset.univ) (fun x _ => Finset.mem_univ x) le_rfl

end TopComb
