module

public import TopComb.Kneser.Stable
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Schrijver's vertex-criticality

The second half of Schrijver's theorem (Theorem 5.1 of arXiv:1607.01003, from Schrijver 1978):
deleting any one vertex from the stable Kneser graph `KG(2n + k, n)_{2-stab}` leaves a
`(k + 1)`-colorable graph. Here in family form: for a `2`-stable `n`-subset `S` of `ℤ/m`, the
other `2`-stable `n`-subsets have a proper coloring with `m + 1 - 2n` colors.

The coloring. List `S` as `s 0 < s 1 < ⋯ < s (n - 1)`. Each `s i` with `i < n - 1` gets a part:
the pair `{s i, s i + 1}` if `s (i + 1) = s i + 2`, and otherwise the triple
`{s i, s (i + 1) - 1, s a + 1}` (modulo `m`), where `a` is the end of the run
`s (i + 1), s (i + 1) + 2, …` in `S` (`chainEnd`). The parts are pairwise disjoint
and miss `s (n - 1)`. The color classes are the stars `{σ | x ∈ σ}` at the elements `x` outside
the parts and `s (n - 1)`, and the majority classes `{σ | |σ ∩ T| ≥ 2}` of the triples `T`; these
are `m + 1 - 2n` intersecting families. A `2`-stable `n`-set in none of them meets each part at
most once (a pair by stability), so it contains `s (n - 1)` and one element of each part; going
down from `s (n - 1)`, the elements of the part of `s i` other than `s i` are next to elements
already forced, so the set is `S`.

* `SchrijverCritical.Stab.familyColorable`: the coloring for a list `s` of a `2`-stable set;
* `familyColorable_isStable_ne`, `familyColorable_stable_ne`: the statement for a `2`-stable
  `n`-subset `S` of `Fin m`, resp. of `Fin (2n + k)` with `k + 1` colors.
-/

open Finset

namespace TopComb
namespace SchrijverCritical

/-- The index of the last element of the run `s i, s i + 2, s i + 4, …` among `s i, …, s (n-1)`. -/
def chainEnd (n : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i + 1 < n ∧ s (i + 1) = s i + 2 then chainEnd n s (i + 1) else i
termination_by n - i

/-- `chainEnd n s i` lies in `[i, n)`, the steps from `i` to it are `+ 2`, and the next step is
not. -/
theorem chainEnd_spec (n : ℕ) (s : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    i ≤ chainEnd n s i ∧ chainEnd n s i < n ∧
      (∀ l, i ≤ l → l < chainEnd n s i → s (l + 1) = s l + 2) ∧
      (chainEnd n s i + 1 < n → s (chainEnd n s i + 1) ≠ s (chainEnd n s i) + 2) := by
  induction i using chainEnd.induct n s with
  | case1 i h ih =>
    rw [chainEnd, ite_eq_left h]
    obtain ⟨h1, h2, h3, h4⟩ := ih h.1
    refine ⟨by omega, h2, fun l hl hl' => ?_, h4⟩
    rcases Nat.eq_or_lt_of_le hl with rfl | hl
    · exact h.2
    · exact h3 l hl hl'
  | case2 i h =>
    rw [chainEnd, ite_eq_right h]
    refine ⟨le_rfl, hi, fun l hl hl' => by omega, fun h' h'' => h ⟨h', h''⟩⟩

variable {m n : ℕ} {s : ℕ → ℕ}

/-- The standing hypotheses: `s 0 < s 1 < ⋯ < s (n - 1)` lists a `2`-stable subset of `ℤ/m`. -/
structure Stab (m n : ℕ) (s : ℕ → ℕ) : Prop where
  one_le : 1 ≤ n
  two_le : 2 ≤ m
  step : ∀ i, i + 1 < n → s i + 2 ≤ s (i + 1)
  lt : ∀ i, i < n → s i < m
  wrap : s (n - 1) + 2 ≤ s 0 + m

theorem Stab.le_of_lt (h : Stab m n s) {a b : ℕ} (hab : a < b) (hb : b < n) : s a + 2 ≤ s b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hab | rfl
    · have := ih hab (by omega)
      have := h.step b hb
      omega
    · exact h.step a hb

theorem Stab.cmp (h : Stab m n s) (a b : ℕ) (ha : a < n) (hb : b < n) :
    (a < b ∧ s a + 2 ≤ s b) ∨ (a = b ∧ s a = s b) ∨ (b < a ∧ s b + 2 ≤ s a) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact Or.inl ⟨hab, h.le_of_lt hab hb⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨hab, h.le_of_lt hab ha⟩)

theorem Stab.zero_le (h : Stab m n s) {a : ℕ} (ha : a < n) : s 0 ≤ s a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · exact le_rfl
  · have := h.le_of_lt ha0 ha; omega

theorem Stab.le_last (h : Stab m n s) {a : ℕ} (ha : a < n) : s a ≤ s (n - 1) := by
  rcases Nat.lt_or_ge a (n - 1) with ha' | ha'
  · have := h.le_of_lt ha' (by have := h.one_le; omega); omega
  · rw [show a = n - 1 by omega]

/-- The facts on the third point `(s a + 1) % m` of a triple, `a` the end of the run starting at
`i + 1`. -/
theorem Stab.third (h : Stab m n s) {i : ℕ} (hi : i + 1 < n) :
    i + 1 ≤ chainEnd n s (i + 1) ∧ chainEnd n s (i + 1) < n ∧
      (∀ l, i + 1 ≤ l → l < chainEnd n s (i + 1) → s (l + 1) = s l + 2) ∧
      (chainEnd n s (i + 1) + 1 < n →
        s (chainEnd n s (i + 1) + 1) ≠ s (chainEnd n s (i + 1)) + 2) ∧
      (((s (chainEnd n s (i + 1)) + 1) % m = s (chainEnd n s (i + 1)) + 1 ∧
          s (chainEnd n s (i + 1)) + 1 < m) ∨
        ((s (chainEnd n s (i + 1)) + 1) % m = 0 ∧ chainEnd n s (i + 1) = n - 1 ∧
          s (n - 1) + 1 = m ∧ 1 ≤ s 0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := chainEnd_spec n s (i + 1) hi
  refine ⟨h1, h2, h3, h4, ?_⟩
  set a := chainEnd n s (i + 1)
  have ha := h.lt a h2
  rcases Nat.lt_or_ge (s a + 1) m with hlt | hge
  · exact Or.inl ⟨Nat.mod_eq_of_lt hlt, hlt⟩
  · have hm : s a + 1 = m := by omega
    have hlast := h.le_last h2
    have hlast' := h.lt (n - 1) (by omega)
    have han : a = n - 1 := by
      by_contra hne
      have := h.le_of_lt (show a < n - 1 by omega) (by omega)
      omega
    have := h.wrap
    refine Or.inr ⟨by rw [hm, Nat.mod_self], han, by rw [← han]; omega, by omega⟩

variable (m n s) in
/-- The values (in `ℕ`, below `m`) of the part of `s i`: a pair `{s i, s i + 1}` when
`s (i + 1) = s i + 2`, otherwise a triple `{s i, s (i + 1) - 1, s a + 1}` with `a` the end of the
run starting at `i + 1`. -/
def vals (i : ℕ) : Finset ℕ :=
  if s (i + 1) = s i + 2 then {s i, s i + 1}
  else {s i, s (i + 1) - 1, (s (chainEnd n s (i + 1)) + 1) % m}

theorem Stab.vals_disjoint (h : Stab m n s) {i j : ℕ} (hij : i < j) (hj : j + 1 < n) :
    Disjoint (vals m n s i) (vals m n s j) := by
  unfold vals
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.third (i := i) (by omega)
  obtain ⟨b1, b2, b3, b4, b5⟩ := h.third (i := j) hj
  set a := chainEnd n s (i + 1)
  set b := chainEnd n s (j + 1)
  have F1 := h.step i (by omega)
  have F3 := h.step j hj
  have F2 : s (i + 1) ≤ s j := by
    rcases h.cmp (i + 1) j (by omega) (by omega) with h' | h' | h' <;> omega
  have Faj := h.cmp a j a2 (by omega)
  have Fbj : s (j + 1) ≤ s b := by rcases h.cmp (j + 1) b hj b2 with h' | h' | h' <;> omega
  have Faj1 := h.cmp a (j + 1) a2 hj
  have Fab := h.cmp a b a2 b2
  have Fch : a ≤ j ∨ s (j + 1) = s j + 2 := by
    by_cases hja : j < a
    · exact Or.inr (a3 j (by omega) hja)
    · exact Or.inl (by omega)
  have Fae : a ≠ j ∨ s (j + 1) ≠ s j + 2 := by
    by_cases haj : a = j
    · subst haj; exact Or.inr (a4 (by omega))
    · exact Or.inl haj
  have F0i := h.zero_le (a := i) (by omega)
  have F0j := h.zero_le (a := j) (by omega)
  clear_value a b
  split_ifs with hi' hj' hj' <;>
  · simp only [disjoint_left, mem_insert, mem_singleton]
    intro x hx hx'
    omega

theorem mem_vals (i : ℕ) : s i ∈ vals m n s i := by
  unfold vals; split_ifs <;> simp

theorem Stab.vals_card (h : Stab m n s) {i : ℕ} (hi : i + 1 < n) :
    (vals m n s i).card = if s (i + 1) = s i + 2 then 2 else 3 := by
  unfold vals
  obtain ⟨a1, a2, -, -, a5⟩ := h.third hi
  set a := chainEnd n s (i + 1)
  have F1 := h.step i hi
  have Fa : s (i + 1) ≤ s a := by rcases h.cmp (i + 1) a hi a2 with h' | h' | h' <;> omega
  have F0 := h.zero_le (a := i) (by omega)
  clear_value a
  by_cases h1 : s (i + 1) = s i + 2
  · simp only [h1, ↓reduceIte]
    rw [card_insert_of_notMem (by simp), card_singleton]
  · simp only [h1, ↓reduceIte]
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_singleton]

theorem Stab.last_notMem_vals (h : Stab m n s) {i : ℕ} (hi : i + 1 < n) :
    s (n - 1) ∉ vals m n s i := by
  unfold vals
  obtain ⟨a1, a2, -, -, a5⟩ := h.third hi
  set a := chainEnd n s (i + 1)
  have F1 := h.step i hi
  have F2 : s (i + 1) ≤ s (n - 1) := h.le_last hi
  have Fa := h.cmp a (n - 1) a2 (by omega)
  have F0 := h.zero_le (a := i) (by omega)
  have Fl := h.lt (n - 1) (by omega)
  clear_value a
  split_ifs <;> simp <;> omega

theorem Stab.vals_lt (h : Stab m n s) {i : ℕ} (hi : i + 1 < n) : ∀ v ∈ vals m n s i, v < m := by
  unfold vals
  have F1 := h.step i hi
  have := h.lt (i + 1) hi
  have hm : 0 < m := by have := h.two_le; omega
  have := Nat.mod_lt (s (chainEnd n s (i + 1)) + 1) hm
  split_ifs <;> simp <;> omega

/-- Every value of the part of `s i` other than `s i` is next to some `s j` with `j > i`, in the
cyclic order of `ℤ/m`. -/
theorem Stab.vals_adj (h : Stab m n s) {i : ℕ} (hi : i + 1 < n) {v : ℕ} (hv : v ∈ vals m n s i)
    (hvi : v ≠ s i) : ∃ j, i < j ∧ j < n ∧ (s j = (v + 1) % m ∨ v = (s j + 1) % m) := by
  revert hv
  unfold vals
  obtain ⟨a1, a2, -, -, -⟩ := h.third hi
  have F1 := h.step i hi
  have hl := h.lt (i + 1) hi
  split_ifs with h1
  · simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact absurd rfl hvi
    · exact ⟨i + 1, by omega, hi, Or.inl (by rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
  · simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact absurd rfl hvi
    · exact ⟨i + 1, by omega, hi, Or.inl (by rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
    · exact ⟨_, by omega, a2, Or.inr rfl⟩

/-- Two cyclically consecutive elements of `ℤ/m` are not both in a `2`-stable set. -/
theorem not_adj_of_isStable {A : Finset (Fin m)} (hA : IsStable 2 A) (hm : 2 ≤ m) {x y : Fin m}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : y.val = (x.val + 1) % m) : False := by
  have hxm := x.isLt
  rcases Nat.lt_or_ge (x.val + 1) m with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hxy
    have hne : x ≠ y := fun e => by rw [e] at hxy; omega
    have := hA x hx y hy hne
    rw [show y.val + m - x.val = 1 + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have hxm' : x.val + 1 = m := by omega
    rw [hxm', Nat.mod_self] at hxy
    have hne : x ≠ y := fun e => by rw [e] at hxm'; omega
    have := hA x hx y hy hne
    rw [show y.val + m - x.val = 1 by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega

variable (m n s) in
/-- The values covered by the parts and by `s (n - 1)`; the other elements of `ℤ/m` are the
centers of the stars. -/
def cover : Finset ℕ := insert (s (n - 1)) ((range (n - 1)).biUnion (vals m n s))

/-- **The forcing argument.** A `2`-stable `n`-set `A` that contains no star center and at most
one element of each triple is the set `{s 0, …, s (n - 1)}`. -/
theorem Stab.eq_image (h : Stab m n s) {A : Finset (Fin m)} (hA : IsStable 2 A)
    (hcard : A.card = n) (hU : ∀ x ∈ A, x.val ∈ cover m n s)
    (htri : ∀ i, i + 1 < n → s (i + 1) ≠ s i + 2 →
      (A.map Fin.valEmbedding ∩ vals m n s i).card ≤ 1) :
    A.map Fin.valEmbedding = (range n).image s := by
  set V := A.map Fin.valEmbedding with hV
  have hVcard : V.card = n := by simp [V, hcard]
  have memV : ∀ v, v ∈ V ↔ ∃ x ∈ A, x.val = v := by simp [V]
  have hadj : ∀ u v, u ∈ V → v ∈ V → v = (u + 1) % m → False := by
    intro u v hu hv huv
    obtain ⟨x, hx, rfl⟩ := (memV u).1 hu
    obtain ⟨y, hy, rfl⟩ := (memV v).1 hv
    exact not_adj_of_isStable hA h.two_le hx hy huv
  have hle : ∀ i ∈ range (n - 1), (V ∩ vals m n s i).card ≤ 1 := by
    intro i hi
    have hi' : i + 1 < n := by simp only [mem_range] at hi; omega
    by_cases h1 : s (i + 1) = s i + 2
    · rw [card_le_one]
      intro u hu v hv
      simp only [mem_inter, vals, h1, ↓reduceIte, mem_insert, mem_singleton] at hu hv
      have := h.lt (i + 1) hi'
      have hmod : s i + 1 = (s i + 1) % m := (Nat.mod_eq_of_lt (by omega)).symm
      rcases hu with ⟨hu, rfl | rfl⟩ <;> rcases hv with ⟨hv, rfl | rfl⟩
      · rfl
      · exact (hadj _ _ hu hv hmod).elim
      · exact (hadj _ _ hv hu hmod).elim
      · rfl
    · exact htri i hi' h1
  have hsub : V ⊆ insert (s (n - 1)) ((range (n - 1)).biUnion fun i => V ∩ vals m n s i) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := (memV v).1 hv
    have := hU x hx
    simp only [cover, mem_insert, mem_biUnion] at this ⊢
    rcases this with h' | ⟨i, hi, hvi⟩
    · exact Or.inl h'
    · exact Or.inr ⟨i, hi, mem_inter.2 ⟨hv, hvi⟩⟩
  have hsum : ∑ i ∈ range (n - 1), (V ∩ vals m n s i).card ≤ n - 1 := by
    calc _ ≤ ∑ i ∈ range (n - 1), 1 := sum_le_sum hle
      _ = n - 1 := by simp
  have hz : s (n - 1) ∈ V := by
    by_contra hz
    have hsub' : V ⊆ (range (n - 1)).biUnion fun i => V ∩ vals m n s i := by
      intro v hv
      rcases mem_insert.1 (hsub hv) with rfl | h'
      · exact absurd hv hz
      · exact h'
    have := (card_le_card hsub').trans card_biUnion_le
    have := h.one_le
    omega
  have hne : ∀ i, i + 1 < n → (V ∩ vals m n s i).Nonempty := by
    intro i hi
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    have h2 := card_biUnion_le (s := range (n - 1)) (t := fun i => V ∩ vals m n s i)
    have hmem : i ∈ range (n - 1) := by simp only [mem_range]; omega
    rw [← add_sum_erase _ _ hmem, he, card_empty] at h2
    have h3 : ∑ j ∈ (range (n - 1)).erase i, (V ∩ vals m n s j).card ≤ n - 2 := by
      calc _ ≤ ∑ j ∈ (range (n - 1)).erase i, 1 :=
            sum_le_sum fun j hj => hle j (mem_of_mem_erase hj)
        _ = n - 2 := by simp [card_erase_of_mem hmem]; omega
    omega
  have hforce : ∀ d i, i + d = n - 1 → s i ∈ V := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hid
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simpa [show i = n - 1 by omega] using hz
      · have hi : i + 1 < n := by have := h.one_le; omega
        obtain ⟨v, hv⟩ := hne i hi
        rw [mem_inter] at hv
        by_cases hvi : v = s i
        · exact hvi ▸ hv.1
        · obtain ⟨j, hij, hjn, hj⟩ := h.vals_adj hi hv.2 hvi
          have hjV : s j ∈ V := ih (n - 1 - j) (by omega) j (by omega)
          rcases hj with hj | hj
          · exact (hadj v (s j) hv.1 hjV hj).elim
          · exact (hadj (s j) v hjV hv.1 hj).elim
  have hsubS : (range n).image s ⊆ V := by
    intro v hv
    simp only [mem_image, mem_range] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    exact hforce (n - 1 - i) i (by omega)
  have hScard : ((range n).image s).card = n := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    rcases h.cmp a b ha hb with h' | h' | h' <;> omega
  exact (eq_of_subset_of_card_le hsubS (by omega)).symm

end SchrijverCritical

/-- A family covered by `I.card` families without `r` pairwise disjoint members is
`I.card`-colorable. -/
theorem familyColorable_biUnion {α ι : Type*} {r : ℕ} (hr : 0 < r) (I : Finset ι)
    (C : ι → Set (Finset α)) (hC : ∀ i ∈ I, NoDisjointFamily r (C i)) :
    FamilyColorable r I.card (⋃ i ∈ I, C i) := by
  rw [familyColorable_iff_cover hr]
  refine ⟨fun j => C (I.equivFin.symm j), fun j => hC _ (I.equivFin.symm j).2, ?_⟩
  intro A hA
  simp only [Set.mem_iUnion] at hA ⊢
  obtain ⟨i, hi, hAi⟩ := hA
  exact ⟨I.equivFin ⟨i, hi⟩, by simpa using hAi⟩

/-- A star `{σ | x ∈ σ}` is intersecting. -/
theorem noDisjointFamily_two_star {α : Type*} [DecidableEq α] (x : α) :
    NoDisjointFamily 2 {σ : Finset α | x ∈ σ} := by
  rw [noDisjointFamily_two_iff]
  intro A hA B hB hd
  exact Finset.disjoint_left.mp hd hA hB

/-- The sets meeting a set of at most three values in at least two elements form an intersecting
family. -/
theorem noDisjointFamily_two_majority {m : ℕ} (W : Finset ℕ) (hW : W.card ≤ 3) :
    NoDisjointFamily 2 {σ : Finset (Fin m) | 2 ≤ (σ.map Fin.valEmbedding ∩ W).card} := by
  rw [noDisjointFamily_two_iff]
  intro A hA B hB hd
  have hd' : Disjoint (A.map Fin.valEmbedding ∩ W) (B.map Fin.valEmbedding ∩ W) :=
    ((Finset.disjoint_map Fin.valEmbedding).2 hd).mono inter_subset_left inter_subset_left
  have := card_le_card (show A.map Fin.valEmbedding ∩ W ∪ B.map Fin.valEmbedding ∩ W ⊆ W from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint hd'] at this
  simp only [Set.mem_ofPred_eq] at hA hB
  omega

namespace SchrijverCritical

variable {m n : ℕ} {s : ℕ → ℕ}

theorem card_filter_val_mem {m : ℕ} (U : Finset ℕ) (hU : ∀ v ∈ U, v < m) :
    (univ.filter fun x : Fin m => x.val ∈ U).card = U.card := by
  have : (univ.filter fun x : Fin m => x.val ∈ U).map Fin.valEmbedding = U := by
    ext v
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hv; exact ⟨⟨v, hU v hv⟩, hv, rfl⟩
  calc _ = ((univ.filter fun x : Fin m => x.val ∈ U).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ = U.card := by rw [this]

/-- **Schrijver's coloring after deleting one stable set**: with the stars at the elements outside
`cover` and the majority classes of the triples, the `2`-stable `n`-sets other than
`{s 0, …, s (n - 1)}` are `(m + 1 - 2n)`-colorable. -/
theorem Stab.familyColorable (h : Stab m n s) :
    FamilyColorable 2 (m + 1 - 2 * n) {A : Finset (Fin m) | A.card = n ∧ IsStable 2 A ∧
      A.map Fin.valEmbedding ≠ (range n).image s} := by
  set U := cover m n s with hUdef
  set stars := univ.filter fun x : Fin m => x.val ∉ U
  set T := (range (n - 1)).filter fun i => s (i + 1) ≠ s i + 2
  have hcov : {A : Finset (Fin m) | A.card = n ∧ IsStable 2 A ∧
      A.map Fin.valEmbedding ≠ (range n).image s} ⊆
      (⋃ x ∈ stars, {σ : Finset (Fin m) | x ∈ σ}) ∪
        ⋃ i ∈ T, {σ : Finset (Fin m) | 2 ≤ (σ.map Fin.valEmbedding ∩ vals m n s i).card} := by
    rintro A ⟨hc, hst, hne⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnot
    apply hne
    refine h.eq_image hst hc (fun x hx => ?_) (fun i hi htr => ?_)
    · by_contra hxU
      exact hnot.1 x (mem_filter.2 ⟨mem_univ _, hxU⟩) hx
    · have := hnot.2 i (by simp only [T, mem_filter, mem_range]; exact ⟨by omega, htr⟩)
      omega
  have hcol := (familyColorable_biUnion (r := 2) (by omega) stars _
      fun x _ => noDisjointFamily_two_star x).union
    (familyColorable_biUnion (r := 2) (by omega) T _ fun i hi => noDisjointFamily_two_majority _ (by
      have hi' : i + 1 < n := by simp only [T, mem_filter, mem_range] at hi; omega
      rw [h.vals_card hi']; split_ifs <;> omega))
  refine (hcol.mono hcov).mono_colors (le_of_eq ?_)
  have hUlt : ∀ v ∈ U, v < m := by
    intro v hv
    simp only [hUdef, cover, mem_insert, mem_biUnion, mem_range] at hv
    rcases hv with rfl | ⟨i, hi, hvi⟩
    · exact h.lt _ (by have := h.one_le; omega)
    · exact h.vals_lt (by omega) v hvi
  have hstars : stars.card + U.card = m := by
    rw [← card_filter_val_mem U hUlt, add_comm]
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun x : Fin m => x.val ∈ U)
  have hUcard : U.card = 1 + ∑ i ∈ range (n - 1), (vals m n s i).card := by
    rw [hUdef, cover, card_insert_of_notMem, card_biUnion, add_comm]
    · intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      rcases lt_or_gt_of_ne hij with hij | hij
      · exact h.vals_disjoint hij (by omega)
      · exact (h.vals_disjoint hij (by omega)).symm
    · simp only [mem_biUnion, mem_range, not_exists, not_and]
      intro i hi
      exact h.last_notMem_vals (by omega)
  have hsum : ∑ i ∈ range (n - 1), (vals m n s i).card = 2 * (n - 1) + T.card := by
    rw [card_filter]
    calc _ = ∑ i ∈ range (n - 1), (2 + if s (i + 1) ≠ s i + 2 then 1 else 0) := by
          refine sum_congr rfl fun i hi => ?_
          rw [h.vals_card (by simp only [mem_range] at hi; omega)]
          split_ifs <;> simp_all
      _ = _ := by rw [sum_add_distrib]; simp [mul_comm]
  have := h.one_le
  omega

end SchrijverCritical

open SchrijverCritical in
/-- **Schrijver's vertex-criticality** in family form: for a `2`-stable `n`-subset `S` of `ℤ/m`
(`n ≥ 1`), the other `2`-stable `n`-subsets are `(m + 1 - 2n)`-colorable. -/
theorem familyColorable_isStable_ne {m n : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) {S : Finset (Fin m)}
    (hS : S.card = n) (hSst : IsStable 2 S) :
    FamilyColorable 2 (m + 1 - 2 * n) {σ | σ ∈ kSets m n ∧ IsStable 2 σ ∧ σ ≠ S} := by
  set f := S.orderEmbOfFin hS
  let s : ℕ → ℕ := fun i => if hi : i < n then (f ⟨i, hi⟩).val else 0
  have hs : ∀ i (hi : i < n), s i = (f ⟨i, hi⟩).val := fun i hi => by simp [s, hi]
  have hmem : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hS i
  have hgap : ∀ x y : Fin m, x < y → x ∈ S → y ∈ S → x.val + 2 ≤ y.val ∧ y.val + 2 ≤ x.val + m := by
    intro x y hxy hx hy
    have hxy' : x.val < y.val := hxy
    have h1 := hSst x hx y hy hxy.ne
    have h2 := hSst y hy x hx hxy.ne'
    rw [show y.val + m - x.val = (y.val - x.val) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at h2
    omega
  have hst : Stab m n s := by
    refine ⟨hn, hm, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [hs i (by omega), hs (i + 1) hi]
      exact (hgap _ _ (f.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))) (hmem _) (hmem _)).1
    · rw [hs i hi]; exact (f _).isLt
    · rw [hs 0 (by omega), hs (n - 1) (by omega)]
      rcases Nat.eq_or_lt_of_le hn with hn1 | hn1
      · subst hn1; simp only [Nat.sub_self]; omega
      · exact (hgap _ _ (f.strictMono (Fin.mk_lt_mk.2 (show 0 < n - 1 by omega))) (hmem _)
          (hmem _)).2
  have himage : S.map Fin.valEmbedding = (range n).image s := by
    ext v
    simp only [mem_map, mem_image, mem_range, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : x ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := this
      exact ⟨i.val, i.isLt, hs i.val i.isLt⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨f ⟨i, hi⟩, hmem _, (hs i hi).symm⟩
  refine hst.familyColorable.mono ?_
  rintro σ ⟨hσ, hσst, hne⟩
  refine ⟨hσ, hσst, fun h => hne ?_⟩
  rw [← himage] at h
  exact Finset.map_injective _ h

/-- **Schrijver's vertex-criticality** for `KG(2n + k, n)_{2-stab}`: deleting any one vertex
leaves a `(k + 1)`-colorable family. -/
theorem familyColorable_stable_ne {n k : ℕ} (hn : 1 ≤ n) {S : Finset (Fin (2 * n + k))}
    (hS : S ∈ kSets (2 * n + k) n) (hSst : IsStable 2 S) :
    FamilyColorable 2 (k + 1) {σ | σ ∈ kSets (2 * n + k) n ∧ IsStable 2 σ ∧ σ ≠ S} := by
  have := familyColorable_isStable_ne hn (by omega) hS hSst
  rwa [show 2 * n + k + 1 - 2 * n = k + 1 by omega] at this

end TopComb
