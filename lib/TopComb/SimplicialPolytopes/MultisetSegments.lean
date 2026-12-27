module

public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import TopComb.AlgebraicShifting.KruskalKatona

/-!
# The colexicographic order on multisets, and the bijection with sets

A multiset with elements `b 0 ≤ b 1 ≤ ⋯ ≤ b (k - 1)` of natural numbers corresponds to the set with
the elements `b 0 < b 1 + 1 < ⋯ < b (k - 1) + (k - 1)`.

* `TopComb.SimplicialPolytopes.spread M`: the set of the multiset `M`.
* `TopComb.SimplicialPolytopes.collapse G`: the multiset of the set `G`; its elements are the
  numbers `g - #{h ∈ G | h < g}` for `g ∈ G`.
* `TopComb.SimplicialPolytopes.spreadEquiv`: these maps are inverse to each other.
* `TopComb.SimplicialPolytopes.spread_subset_range_iff`: the multisets of size `k` with elements in
  `{0, …, n - 1}` correspond to the `k`-subsets of `{0, …, n + k - 2}`.
* `TopComb.SimplicialPolytopes.multisetColex M`: the multiset `M` as element of the colexicographic
  order; `TopComb.SimplicialPolytopes.multisetColex_cons_lt_cons_iff` is the recursive description:
  one compares the largest elements, and if they are equal, one deletes one copy of each.
* `TopComb.SimplicialPolytopes.multisetColex_lt_iff`: on multisets of the same size the bijection
  preserves the colexicographic order.
* `TopComb.SimplicialPolytopes.multisetSegment k m`: the first `m` multisets of size `k` in this
  order.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 8.5, pp. 263–265.
-/

@[expose] public section

open Finset TopComb.AlgebraicShifting

namespace TopComb.SimplicialPolytopes

/-! ### Multisets with a largest element -/

/-- Induction on multisets of natural numbers by insertion of a largest element. -/
theorem multiset_induction_on_max {p : Multiset ℕ → Prop} (h0 : p 0)
    (h : ∀ a M, (∀ x ∈ M, x ≤ a) → p M → p (a ::ₘ M)) (M : Multiset ℕ) : p M := by
  induction hn : Multiset.card M generalizing M with
  | zero => rwa [Multiset.card_eq_zero.1 hn]
  | succ n ih =>
    have hne : M.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]
      rintro rfl
      simp at hn
    have ha := Multiset.mem_toFinset.1 (M.toFinset.max'_mem hne)
    rw [← Multiset.cons_erase ha]
    refine h _ _ (fun x hx => M.toFinset.le_max' x
      (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase hx))) (ih _ ?_)
    rw [Multiset.card_erase_of_mem ha, hn]
    rfl

/-- A multiset of size `k + 1` has a largest element. -/
theorem exists_eq_cons_of_card {M : Multiset ℕ} {k : ℕ} (hM : Multiset.card M = k + 1) :
    ∃ a N, M = a ::ₘ N ∧ (∀ x ∈ N, x ≤ a) ∧ Multiset.card N = k := by
  induction M using multiset_induction_on_max with
  | h0 => simp at hM
  | h a N ha _ => exact ⟨a, N, rfl, ha, by simpa using hM⟩

theorem sort_cons_of_le {a : ℕ} {M : Multiset ℕ} (ha : ∀ x ∈ M, x ≤ a) :
    (a ::ₘ M).sort (· ≤ ·) = M.sort (· ≤ ·) ++ [a] := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Multiset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨Multiset.pairwise_sort _ _, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.1 hy]
    exact ha x ((Multiset.mem_sort _).1 hx)
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq,
      Multiset.coe_singleton, add_comm, Multiset.singleton_add]

/-! ### The bijection -/

/-- The set `{b 0, b 1 + 1, …, b (k - 1) + (k - 1)}` of a multiset with the elements
`b 0 ≤ b 1 ≤ ⋯ ≤ b (k - 1)`. -/
def spread (M : Multiset ℕ) : Finset ℕ :=
  ((M.sort (· ≤ ·)).mapIdx fun i b => b + i).toFinset

/-- The multiset of the numbers `g - #{h ∈ G | h < g}` for the elements `g` of a finite set `G`. -/
def collapse (G : Finset ℕ) : Multiset ℕ :=
  G.val.map fun g => g - (G.filter (· < g)).card

@[simp] theorem spread_zero : spread 0 = ∅ := by simp [spread]

@[simp] theorem collapse_empty : collapse ∅ = 0 := rfl

theorem spread_cons {a : ℕ} {M : Multiset ℕ} (ha : ∀ x ∈ M, x ≤ a) :
    spread (a ::ₘ M) = insert (a + Multiset.card M) (spread M) := by
  rw [spread, sort_cons_of_le ha, List.mapIdx_append, List.toFinset_append, spread, union_comm]
  simp

@[simp] theorem card_collapse (G : Finset ℕ) : Multiset.card (collapse G) = G.card := by
  rw [collapse, Multiset.card_map]
  rfl

theorem collapse_insert {a : ℕ} {G : Finset ℕ} (ha : ∀ x ∈ G, x < a) :
    collapse (insert a G) = (a - G.card) ::ₘ collapse G := by
  have h : a ∉ G := fun h => lt_irrefl a (ha a h)
  rw [collapse, insert_val_of_notMem h, Multiset.map_cons]
  congr 1
  · rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem ha]
  · refine Multiset.map_congr rfl fun g hg => ?_
    rw [filter_insert, ite_eq_right (ha g hg).le.not_gt]

theorem lt_of_mem_spread {a : ℕ} {M : Multiset ℕ} (ha : ∀ x ∈ M, x ≤ a) :
    ∀ y ∈ spread M, y < a + Multiset.card M := by
  induction M using multiset_induction_on_max generalizing a with
  | h0 => simp
  | h b M hb ih =>
    intro y hy
    rw [spread_cons hb, mem_insert] at hy
    have h1 := ha b (Multiset.mem_cons_self b M)
    rw [Multiset.card_cons]
    rcases hy with rfl | hy
    · omega
    · have := ih hb y hy
      omega

@[simp] theorem card_spread (M : Multiset ℕ) : (spread M).card = Multiset.card M := by
  induction M using multiset_induction_on_max with
  | h0 => simp
  | h a M ha ih =>
    rw [spread_cons ha, card_insert_of_notMem fun h => lt_irrefl _ (lt_of_mem_spread ha _ h), ih,
      Multiset.card_cons]

theorem le_of_mem_collapse {a : ℕ} {G : Finset ℕ} (ha : ∀ x ∈ G, x < a) :
    ∀ y ∈ collapse G, y ≤ a - G.card := by
  induction G using Finset.induction_on_max generalizing a with
  | empty => simp
  | insert b G hb ih =>
    intro y hy
    rw [collapse_insert hb, Multiset.mem_cons] at hy
    have h1 := ha b (mem_insert_self b G)
    rw [card_insert_of_notMem fun h => lt_irrefl b (hb b h)]
    rcases hy with rfl | hy
    · omega
    · have := ih hb y hy
      omega

theorem collapse_spread (M : Multiset ℕ) : collapse (spread M) = M := by
  induction M using multiset_induction_on_max with
  | h0 => simp
  | h a M ha ih =>
    rw [spread_cons ha, collapse_insert (lt_of_mem_spread ha), ih, card_spread, Nat.add_sub_cancel]

theorem spread_collapse (G : Finset ℕ) : spread (collapse G) = G := by
  induction G using Finset.induction_on_max with
  | empty => simp
  | insert a G ha ih =>
    have h1 : G.card ≤ a := by
      simpa using card_le_card fun x hx => mem_range.2 (ha x hx)
    rw [collapse_insert ha, spread_cons (le_of_mem_collapse ha), ih, card_collapse,
      Nat.sub_add_cancel h1]

/-- **The bijection between finite multisets and finite sets of natural numbers.** It takes a
multiset with the elements `b 0 ≤ b 1 ≤ ⋯` to the set with the elements `b 0 < b 1 + 1 < ⋯`. -/
def spreadEquiv : Multiset ℕ ≃ Finset ℕ := ⟨spread, collapse, collapse_spread, spread_collapse⟩

theorem spread_injective : Function.Injective spread := spreadEquiv.injective

theorem collapse_injective : Function.Injective collapse := spreadEquiv.symm.injective

/-- The set of a multiset that is given as a monotone sequence. -/
theorem spread_map_of_monotone {k : ℕ} {b : Fin k → ℕ} (hb : Monotone b) :
    spread (univ.val.map b) = univ.image fun i => b i + i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (univ : Finset (Fin (k + 1))).val.map b =
        b (Fin.last k) ::ₘ univ.val.map fun i : Fin k => b i.castSucc := by
      rw [Fin.univ_castSuccEmb, cons_val, Multiset.map_cons, map_val, Multiset.map_map]
      rfl
    have h2 : ∀ x ∈ univ.val.map fun i : Fin k => b i.castSucc, x ≤ b (Fin.last k) := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      exact hb (Fin.le_last _)
    have h3 := ih (b := fun i => b i.castSucc) (hb.comp Fin.strictMono_castSucc.monotone)
    rw [h1, spread_cons h2, h3, Fin.univ_castSuccEmb,
      cons_eq_insert, image_insert, map_eq_image, image_image]
    simp [Function.comp_def]

/-- The multisets of size `k` with elements in `{0, …, n - 1}` correspond to the `k`-subsets of
`{0, …, n + k - 2}`. -/
theorem spread_subset_range_iff {M : Multiset ℕ} {n : ℕ} :
    spread M ⊆ range (n + Multiset.card M - 1) ↔ ∀ x ∈ M, x < n := by
  induction M using multiset_induction_on_max with
  | h0 => simp
  | h a M ha _ =>
    rw [spread_cons ha, Multiset.card_cons, insert_subset_iff, mem_range]
    constructor
    · rintro ⟨h, -⟩ x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · omega
      · have := ha x hx
        omega
    · intro h
      have h1 := h a (Multiset.mem_cons_self a M)
      refine ⟨by omega, fun y hy => mem_range.2 ?_⟩
      have := lt_of_mem_spread ha y hy
      omega

/-! ### The colexicographic order -/

/-- A finite multiset of natural numbers as an element of the colexicographic order on the
functions of multiplicities: `M < N` if at the largest number with different multiplicities `N` has
the larger one. -/
def multisetColex (M : Multiset ℕ) : Colex (ℕ →₀ ℕ) := toColex (Multiset.toFinsupp M)

theorem multisetColex_injective : Function.Injective multisetColex := fun _ _ h =>
  Multiset.toFinsupp.injective (toColex_inj.1 h)

theorem multisetColex_add (M N : Multiset ℕ) :
    multisetColex (M + N) = multisetColex M + multisetColex N := by
  rw [multisetColex, map_add]
  rfl

theorem multisetColex_lt_iff_count {M N : Multiset ℕ} : multisetColex M < multisetColex N ↔
    ∃ i, (∀ j, i < j → M.count j = N.count j) ∧ M.count i < N.count i := by
  rw [Finsupp.Colex.lt_iff]
  rfl

/-- **The recursive description of the order**: one compares the largest elements, and if they are
equal, one deletes one copy of each. -/
theorem multisetColex_cons_lt_cons_iff {a b : ℕ} {M N : Multiset ℕ} (ha : ∀ x ∈ M, x ≤ a)
    (hb : ∀ x ∈ N, x ≤ b) : multisetColex (a ::ₘ M) < multisetColex (b ::ₘ N) ↔
      a < b ∨ a = b ∧ multisetColex M < multisetColex N := by
  have key : ∀ {a b : ℕ} {M N : Multiset ℕ}, (∀ x ∈ M, x ≤ a) → (∀ x ∈ N, x ≤ b) → a < b →
      multisetColex (a ::ₘ M) < multisetColex (b ::ₘ N) := by
    intro a b M N ha hb hab
    have h0 : ∀ j, b ≤ j → (a ::ₘ M).count j = 0 := fun j hj =>
      Multiset.count_eq_zero.2 fun h => by
        rcases Multiset.mem_cons.1 h with rfl | h
        · omega
        · have := ha j h
          omega
    refine multisetColex_lt_iff_count.2 ⟨b, fun j hj => ?_, ?_⟩
    · rw [h0 j hj.le, eq_comm, Multiset.count_eq_zero]
      intro h
      rcases Multiset.mem_cons.1 h with rfl | h
      · omega
      · have := hb j h
        omega
    · rw [h0 b le_rfl, Multiset.count_cons_self]
      exact Nat.succ_pos _
  constructor
  · intro h
    rcases lt_trichotomy a b with h1 | rfl | h1
    · exact .inl h1
    · rw [← Multiset.singleton_add, ← Multiset.singleton_add, multisetColex_add,
        multisetColex_add, add_lt_add_iff_left] at h
      exact .inr ⟨rfl, h⟩
    · exact absurd h (key hb ha h1).asymm
  · rintro (h | ⟨rfl, h⟩)
    · exact key ha hb h
    · rw [← Multiset.singleton_add, ← Multiset.singleton_add, multisetColex_add,
        multisetColex_add, add_lt_add_iff_left]
      exact h

/-- The recursive description of the colexicographic order on finite sets. -/
theorem toColex_insert_lt_insert_iff {a b : ℕ} {G H : Finset ℕ} (ha : ∀ x ∈ G, x < a)
    (hb : ∀ x ∈ H, x < b) : toColex (insert a G) < toColex (insert b H) ↔
      a < b ∨ a = b ∧ toColex G < toColex H := by
  have key : ∀ {a b : ℕ} {G H : Finset ℕ}, (∀ x ∈ G, x < a) → a < b →
      toColex (insert a G) < toColex (insert b H) := by
    intro a b G H ha hab
    have h : ∀ y ∈ insert a G, y < b := fun y hy => by
      rcases mem_insert.1 hy with rfl | hy
      · exact hab
      · exact (ha y hy).trans hab
    exact Colex.toColex_lt_toColex_iff_exists_forall_lt.2
      ⟨b, mem_insert_self b H, fun h' => lt_irrefl b (h b h'), fun y hy _ => h y hy⟩
  have key2 : ∀ {a : ℕ} {G H : Finset ℕ}, (∀ x ∈ G, x < a) → (∀ x ∈ H, x < a) →
      (toColex (insert a G) < toColex (insert a H) ↔ toColex G < toColex H) := by
    intro a G H ha hb
    have h1 := Colex.toColex_sdiff_lt_toColex_sdiff (u := {a})
      (singleton_subset_iff.2 (mem_insert_self a G)) (singleton_subset_iff.2 (mem_insert_self a H))
    rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase,
      erase_insert fun h => lt_irrefl a (ha a h),
      erase_insert fun h => lt_irrefl a (hb a h)] at h1
    exact h1.symm
  constructor
  · intro h
    rcases lt_trichotomy a b with h1 | rfl | h1
    · exact .inl h1
    · exact .inr ⟨rfl, (key2 ha hb).1 h⟩
    · exact absurd h (key hb h1).asymm
  · rintro (h | ⟨rfl, h⟩)
    · exact key ha h
    · exact (key2 ha hb).2 h

/-- **The bijection preserves the colexicographic order** on multisets of the same size. -/
theorem multisetColex_lt_iff {M N : Multiset ℕ} (h : Multiset.card M = Multiset.card N) :
    multisetColex M < multisetColex N ↔ toColex (spread M) < toColex (spread N) := by
  induction hk : Multiset.card M generalizing M N with
  | zero =>
    obtain rfl := Multiset.card_eq_zero.1 hk
    obtain rfl := Multiset.card_eq_zero.1 (h ▸ hk)
    simp
  | succ k ih =>
    obtain ⟨a, M, rfl, ha, hM⟩ := exists_eq_cons_of_card hk
    obtain ⟨b, N, rfl, hb, hN⟩ := exists_eq_cons_of_card (h ▸ hk)
    rw [multisetColex_cons_lt_cons_iff ha hb, spread_cons ha, spread_cons hb,
      toColex_insert_lt_insert_iff (lt_of_mem_spread ha) (lt_of_mem_spread hb),
      ih (hM.trans hN.symm) hM, hM, hN, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-! ### Initial segments -/

/-- The first `m` multisets of size `k` of natural numbers in the colexicographic order. For `k = 0`
and `m ≥ 1` this is the set of the empty multiset. -/
def multisetSegment (k m : ℕ) : Finset (Multiset ℕ) := (colexSegment k m).image collapse

theorem mem_multisetSegment {k m : ℕ} {M : Multiset ℕ} :
    M ∈ multisetSegment k m ↔ spread M ∈ colexSegment k m := by
  rw [multisetSegment, mem_image]
  exact ⟨fun ⟨G, hG, h⟩ => by rwa [← h, spread_collapse], fun h => ⟨_, h, collapse_spread M⟩⟩

theorem card_eq_of_mem_multisetSegment {k m : ℕ} {M : Multiset ℕ} (h : M ∈ multisetSegment k m) :
    Multiset.card M = k := by
  rw [← card_spread, card_eq_of_mem_colexSegment (mem_multisetSegment.1 h)]

theorem card_multisetSegment {k m : ℕ} (h : k = 0 → m ≤ 1) : (multisetSegment k m).card = m := by
  rw [multisetSegment, card_image_of_injective _ collapse_injective, card_colexSegment h]

/-- A segment contains with a multiset all smaller multisets of the same size. -/
theorem mem_multisetSegment_of_lt {k m : ℕ} {M N : Multiset ℕ} (h : M ∈ multisetSegment k m)
    (hN : Multiset.card N = k) (hlt : multisetColex N < multisetColex M) :
    N ∈ multisetSegment k m := by
  have hM := card_eq_of_mem_multisetSegment h
  rw [mem_multisetSegment] at h ⊢
  exact (isInitSeg_colexSegment k m).2 h
    ⟨(multisetColex_lt_iff (hN.trans hM.symm)).1 hlt, by rw [card_spread, hN]⟩

/-- A finite set of multisets of size `k` that contains with a multiset all smaller multisets of
size `k` is a segment. -/
theorem eq_multisetSegment {k : ℕ} {A : Finset (Multiset ℕ)}
    (hk : ∀ M ∈ A, Multiset.card M = k)
    (h : ∀ M ∈ A, ∀ N, Multiset.card N = k → multisetColex N < multisetColex M → N ∈ A) :
    A = multisetSegment k A.card := by
  have h1 : A.card = (A.image spread).card := (card_image_of_injective _ spread_injective).symm
  have h2 : (A.image spread : Finset (Finset ℕ)) = colexSegment k A.card := by
    have h3 : Colex.IsInitSeg (A.image spread) k := by
      refine ⟨fun G hG => ?_, fun G H hG hH => ?_⟩
      · obtain ⟨M, hM, rfl⟩ := mem_image.1 hG
        rw [card_spread, hk M hM]
      · obtain ⟨M, hM, rfl⟩ := mem_image.1 hG
        refine mem_image.2 ⟨collapse H, h M hM _ (by rw [card_collapse, hH.2]) ?_,
          spread_collapse H⟩
        rw [multisetColex_lt_iff (by rw [card_collapse, hH.2, hk M hM]), spread_collapse]
        exact hH.1
    have h4 : (colexSegment k A.card).card = A.card := card_colexSegment fun h0 => by
      refine card_le_one.2 fun M hM N hN => ?_
      rw [Multiset.card_eq_zero.1 ((hk M hM).trans h0),
        Multiset.card_eq_zero.1 ((hk N hN).trans h0)]
    exact (h3.subset_of_card_le (isInitSeg_colexSegment k _) (h1.symm.trans h4.symm).le).antisymm
      ((isInitSeg_colexSegment k _).subset_of_card_le h3 (h4.trans h1).le)
  rw [multisetSegment, ← h2, image_image]
  ext M
  simp [collapse_spread]

end TopComb.SimplicialPolytopes
