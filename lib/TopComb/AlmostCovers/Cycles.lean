module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# First passages in permutations

Rotating after the first prefix of maximum total gives a word whose sum is one
and whose proper prefixes all have smaller sums. Such a word at the beginning
of a permutation determines its support uniquely.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset
open scoped Nat

variable {α : Type*}

/-- Sum of the entries associated with a word. -/
def total (a : α → ℝ) (u : List α) : ℝ := (u.map a).sum

lemma total_append (a : α → ℝ) (u v : List α) :
    total a (u ++ v) = total a u + total a v := by simp [total]

/-- A word of sum one with no proper prefix of sum one. -/
def First (a : α → ℝ) (u : List α) : Prop :=
  total a u = 1 ∧ ∀ p q, u = p ++ q → total a p = 1 → q = []

lemma rotate_first (a : α → ℝ) (l : List α) (h : total a l = 1) :
    ∃ i < l.length, First a (l.rotate i) := by
  classical
  let P := l.inits.toFinset
  have mem (p : List α) : p ∈ P ↔ p <+: l := by simp [P, List.mem_inits]
  obtain ⟨m, hm, hm'⟩ := exists_max_image P (total a) ⟨l, (mem l).mpr ⟨[], by simp⟩⟩
  let F := P.filter fun p => total a p = total a m
  have mf : m ∈ F := mem_filter.mpr ⟨hm, rfl⟩
  obtain ⟨p, hp, hp'⟩ := exists_min_image F List.length ⟨m, mf⟩
  obtain ⟨mp, tp⟩ := mem_filter.mp hp
  obtain ⟨q, eq⟩ := (mem p).mp mp
  have pos : 0 < l.length := by
    by_contra! le
    simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le), total] at h
  refine ⟨p.length % l.length, Nat.mod_lt _ pos, ?_⟩
  rw [List.rotate_mod, ← eq, List.rotate_append_length_eq]
  rw [← eq, total_append] at h
  refine ⟨by rw [total_append, add_comm, h], ?_⟩
  intro s t e hs
  rcases List.append_eq_append_iff.mp e with ⟨w, rfl, e'⟩ | ⟨w, rfl, e'⟩
  · have mw : w ∈ P := (mem w).mpr ⟨t ++ q, by rw [← eq, e', List.append_assoc]⟩
    rw [total_append] at hs
    have ew : total a w = total a m := by linarith
    have len := hp' w (mem_filter.mpr ⟨mw, ew⟩)
    rw [e', List.length_append] at len
    exact List.length_eq_zero_iff.mp (by omega)
  · have ms : p ++ s ∈ P := (mem _).mpr ⟨w, by rw [← eq, List.append_assoc]⟩
    have := hm' _ ms
    rw [total_append] at this
    linarith

lemma first_unique {a : α → ℝ} {p q s t : List α} (hp : First a p) (hs : First a s)
    (e : p ++ q = s ++ t) : p = s := by
  rcases List.append_eq_append_iff.mp e with ⟨w, hw, _⟩ | ⟨w, hw, _⟩
  · rw [hw, hs.2 p w hw hp.1, List.append_nil]
  · rw [hw, hp.2 s w hw hs.1, List.append_nil]

variable [DecidableEq α]

/-- Linear orders of a finite set, as words without repetition. -/
def orders (S : Finset α) : Finset (List α) := S.toList.permutations.toFinset

lemma card_orders (S : Finset α) : (orders S).card = S.card ! := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations, length_toList]

lemma order_mem {S : Finset α} {l : List α} : l ∈ orders S ↔ l.Perm S.toList := by
  simp [orders]

lemma order_data {S : Finset α} {l : List α} (h : l ∈ orders S) :
    l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.length = S.card := by
  have e := order_mem.mp h
  exact ⟨e.nodup_iff.mpr S.nodup_toList, fun x => e.mem_iff.trans mem_toList,
    e.length_eq.trans (length_toList _)⟩

lemma order_append {S U : Finset α} (sub : S ⊆ U) {l r : List α}
    (hl : l ∈ orders S) (hr : r ∈ orders (U \ S)) : l ++ r ∈ orders U := by
  obtain ⟨nl, ml, _⟩ := order_data hl
  obtain ⟨nr, mr, _⟩ := order_data hr
  have nd : (l ++ r).Nodup := List.nodup_append.mpr ⟨nl, nr, by
    rintro x hx y hy rfl
    exact (mem_sdiff.mp ((mr x).mp hy)).2 ((ml x).mp hx)⟩
  rw [order_mem, List.perm_ext_iff_of_nodup nd U.nodup_toList]
  intro x
  rw [List.mem_append, ml, mr, mem_sdiff, mem_toList]
  by_cases m : x ∈ S <;> simp [m]
  exact sub m

open scoped Classical in
/-- Permutations of `U` whose first passage through one has support `S`. -/
def passages (a : α → ℝ) (U S : Finset α) : Finset (List α) :=
  (orders U).filter fun l => ∃ p ∈ orders S, First a p ∧ ∃ q, l = p ++ q

lemma passages_disjoint (a : α → ℝ) (U : Finset α) {S T : Finset α} (ne : S ≠ T) :
    Disjoint (passages a U S) (passages a U T) := by
  classical
  rw [Finset.disjoint_left]
  intro l hl hl'
  obtain ⟨p, mp, hp, q, eq⟩ := (mem_filter.mp hl).2
  obtain ⟨s, ms, hs, t, eq'⟩ := (mem_filter.mp hl').2
  have e := first_unique hp hs (eq.symm.trans eq')
  subst s
  exact ne (Finset.ext fun i => ((order_data mp).2.1 i).symm.trans ((order_data ms).2.1 i))

end TopComb.AlmostCovers
