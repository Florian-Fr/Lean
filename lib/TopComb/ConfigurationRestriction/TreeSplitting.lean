module

public import TopComb.ConfigurationCells.EuclideanBetti
public import TopComb.ConfigurationRestriction.SplitCocycles
public import Mathlib.Data.Sym.Card

/-!
# Cocycles that vanish on the words that split

Let `d = k + 1`. A cell `l : Fin N → Fin d` corresponds to a word `shape l` whose letters are trees
of level `k`. If this word is the concatenation of two words of which the first has `c + 1` labels,
then `l c = 0` (`apply_eq_zero_of_shape_eq_append`).

* `CellPairing.eq_zero_of_cocycle`, `CellPairing.mem_range_coboundary`: a cocycle of positive degree
  that vanishes at all cells without pair is a coboundary, if the coboundary has the coefficient
  zero at these cells;
* `exists_gen_of_critical`: let `N + 1 = 2^{m+1}` and `c + 1 = 2^m`. The critical cells with
  `l c ≠ 0` have words with one letter. For a critical word with at least two letters the numbers of
  labels of the letters are powers of `2` in weakly decreasing order, and the first letters of the
  word have together `2^m` labels (`exists_prefix_sum_eq`);
* `card_critical_le`: the number of these cells is at most `C(m + k, m + 1)`.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height (F)
open TopComb.ConfigurationCells
open TopComb.ConfigurationCells.CellTree

namespace TopComb.ConfigurationRestriction

/-! ### Words that are concatenations -/

theorem apply_eq_zero_of_treeOf_eq_append {α : Type} {k N : ℕ} (l : Fin N → Fin (k + 1))
    (p : Fin (N + 1) → α) (c : Fin N) {u v : List (CellTree α k)} (h : treeOf l p = u ++ v)
    (hu : (labels (d := k + 1) u).length = c.1 + 1) : (l c).1 = 0 := by
  induction N generalizing u with
  | zero => exact c.elim0
  | succ N ih =>
    have hT := isFull_treeOf (Fin.tail l) (Fin.tail p)
    obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil hT.1
    have hb : IsFull b := hT.2 b (hbt ▸ List.mem_cons_self)
    rw [treeOf_succ, hbt] at h
    cases u with
    | nil => simp [labels_word] at hu
    | cons x u =>
      rw [labels_cons, List.length_append] at hu
      match hg : (l 0).1 with
      | 0 =>
        rw [hg] at h
        obtain ⟨hx, h⟩ := List.cons_eq_cons.mp h
        rw [← hx, labels_single, List.length_singleton] at hu
        induction c using Fin.cases with
        | zero => exact hg
        | succ c =>
          rw [Fin.val_succ] at hu
          exact ih (Fin.tail l) (Fin.tail p) c (hbt.trans h) (by omega)
      | g + 1 =>
        rw [hg] at h
        obtain ⟨hx, h⟩ := List.cons_eq_cons.mp h
        have hgk : g < k := by have := (l 0).2; omega
        rw [← hx, (insertFirst_properties (p 0) hgk hb).1, List.length_cons] at hu
        induction c using Fin.cases with
        | zero =>
          rw [Fin.val_zero] at hu
          exact absurd (List.length_eq_zero_iff.mp (by omega)) hb.labels_ne_nil
        | succ c =>
          rw [Fin.val_succ] at hu
          refine ih (Fin.tail l) (Fin.tail p) c (u := b :: u)
            (hbt.trans (congrArg (List.cons b) h)) ?_
          rw [labels_cons, List.length_append]
          omega

/-- **The condition `l c = 0` in terms of words.** If the word of `l` is the concatenation of two
words and the first one has `c + 1` labels, then `l c = 0`. -/
theorem apply_eq_zero_of_shape_eq_append {k N : ℕ} {l : Fin N → Fin (k + 1)} {c : Fin N}
    {u v : List (CellTree Unit k)} (h : shape l = u ++ v)
    (hu : (labels (d := k + 1) u).length = c.1 + 1) : (l c).1 = 0 :=
  apply_eq_zero_of_treeOf_eq_append l _ c h hu

/-! ### Cocycles that vanish at the cells without pair -/

section Pairing

variable {d N : ℕ} {κ : Type} [LinearOrder κ] (P : CellPairing d N κ)

/-- A cocycle that vanishes at the cells without pair and at the cells of larger codimension of the
pairs is zero. -/
theorem _root_.TopComb.ConfigurationCells.CellPairing.eq_zero_of_cocycle {i : ℕ}
    (y : CellIndex d N (i + 1) → F) (hy : coboundary d N (i + 1) y = 0)
    (h : ∀ a, a.1 ∈ P.upper → y a = 0) (h' : ∀ a, a.1 ∈ P.unmatched → y a = 0) : y = 0 := by
  classical
  have hex (l : CellIndex d N (i + 1)) (hl : y l ≠ 0) :
      ∃ a : CellIndex d N (i + 2), a.1 ∈ P.upper ∧ P.partner a.1 = l.1 := by
    by_contra! hn
    exact hl (h' l (P.mem_unmatched.mpr
      ⟨fun hu ↦ hl (h l hu), fun a ha he ↦ hn ⟨a, by rw [P.codim_eq a ha, he, l.2]⟩ ha he⟩))
  by_contra hne
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  let S : Finset (CellIndex d N (i + 2)) := Finset.univ.filter fun a ↦
    a.1 ∈ P.upper ∧ ∃ l : CellIndex d N (i + 1), P.partner a.1 = l.1 ∧ y l ≠ 0
  obtain ⟨a₀, h₀, h₀'⟩ := hex l hl
  obtain ⟨a, haS, hmin⟩ := S.exists_min_image (fun a ↦ P.key a.1)
    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, l, h₀', hl⟩⟩
  obtain ⟨-, hau, w, hw, hyw⟩ := Finset.mem_filter.mp haS
  refine hyw ?_
  have hs := congrFun hy a
  rw [coboundary_apply, Finset.sum_eq_single w] at hs
  · rwa [ZMod.natCast_eq_one_iff_odd.mpr (hw ▸ P.odd_card a.1 hau), one_mul] at hs
  · intro w' _ hne'
    by_contra h'
    have hodd := ZMod.natCast_ne_zero_iff_odd.mp (left_ne_zero_of_mul h')
    have hyw' := right_ne_zero_of_mul h'
    obtain ⟨b, hb, hbw⟩ := hex w' hyw'
    refine absurd (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, w', hbw, hyw'⟩))
      (not_le.mpr (P.key_lt b.1 hb a.1 hau (fun he ↦ hne' (Subtype.ext ?_)) (by rw [a.2, b.2])
        (hbw ▸ hodd)))
    rw [← hbw, ← hw, he]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

variable (hP : ∀ a ∈ P.unmatched, ∀ l, codim a = codim l + 1 → Even (rayPerms l a).card)

include hP in
/-- The rank of the coboundary is the number of the pairs. -/
theorem _root_.TopComb.ConfigurationCells.CellPairing.finrank_range_coboundary (i : ℕ) :
    finrank F (LinearMap.range (coboundary d N i)) =
      (P.upper.filter fun a ↦ codim a = i + 1).card := by
  have h₁ := finrank_unordered_add_rank d N i
  have h₂ := P.finrank_range_coboundary_le hP i
  have h₃ := P.finrank_range_coboundary_le hP (i + 1)
  have h₄ := P.finrank_unordered_eq hP (i + 1)
  have h₅ := P.card_add_card_le (i + 1)
  omega

include hP in
/-- **Cocycles that vanish at the cells without pair.** If the coboundary has the coefficient zero
at the cells without pair, every cocycle of positive degree that vanishes at these cells is a
coboundary. -/
theorem _root_.TopComb.ConfigurationCells.CellPairing.mem_range_coboundary {i : ℕ}
    (z : CellIndex d N (i + 1) → F) (hz : coboundary d N (i + 1) z = 0)
    (h : ∀ a, a.1 ∈ P.unmatched → z a = 0) : z ∈ LinearMap.range (coboundary d N i) := by
  classical
  let r : (CellIndex d N (i + 1) → F) →ₗ[F]
      ({a // a ∈ P.upper.filter fun a ↦ codim a = i + 1} → F) :=
    LinearMap.funLeft F F fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
  have hr : Function.Injective (r.domRestrict (LinearMap.range (coboundary d N i))) := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨y, x, hx⟩ hy ↦ Subtype.ext ?_
    refine hx.symm.trans (P.eq_zero_of_coboundary hP x fun a ha ↦ ?_)
    rw [hx]
    exact congrFun hy ⟨a.1, Finset.mem_filter.mpr ⟨ha, a.2⟩⟩
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [P.finrank_range_coboundary hP, finrank_fintype_fun_eq_card, Fintype.card_coe])).mp hr
  obtain ⟨⟨_, x, rfl⟩, hy⟩ := hs (r z)
  refine ⟨x, (sub_eq_zero.mp (P.eq_zero_of_cocycle (z - coboundary d N i x) ?_ (fun a ha ↦ ?_)
    fun a ha ↦ ?_)).symm⟩
  · rw [map_sub, hz, zero_sub, neg_eq_zero]
    exact LinearMap.congr_fun (coboundary_comp d N i) x
  · exact sub_eq_zero.mpr (congrFun hy ⟨a.1, Finset.mem_filter.mpr ⟨ha, a.2⟩⟩).symm
  · rw [Pi.sub_apply, h a ha, coboundary_apply, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [ZMod.natCast_eq_zero_iff_even.mpr (hP a.1 ha l.1 (by rw [a.2, l.2])), zero_mul]

end Pairing

/-- The coboundary has the coefficient zero at the critical cells. -/
theorem even_card_of_mem_unmatched {d N : ℕ} {a : Fin N → Fin d}
    (ha : a ∈ (shapePairing d N).unmatched) (l : Fin N → Fin d) (hl : codim a = codim l + 1) :
    Even (rayPerms l a).card := by
  obtain ⟨s, hs⟩ := mem_unmatched_shapePairing.mp ha
  refine Nat.not_odd_iff_even.mp fun ho ↦ (treePairing d).not_incident_ι s (shape l) ?_
  rw [hs]
  exact (incident_shape_iff hl).mpr ho

/-! ### Critical words with two or more letters -/

/-- Let `e₁ ≥ e₂ ≥ ⋯` and let `T` be a multiple of `2 ^ e₁` that is at most `∑ 2 ^ e_i`. Then `T` is
the sum of the first terms `2 ^ e_i` up to some place. -/
theorem exists_prefix_sum_eq {Z : Type} (e : Z → ℕ) {w : List Z}
    (hw : w.Pairwise fun x y ↦ e y ≤ e x) {T : ℕ} (hd : ∀ z ∈ w, 2 ^ e z ∣ T)
    (hT : T ≤ (w.map fun z ↦ 2 ^ e z).sum) :
    ∃ u v, w = u ++ v ∧ (u.map fun z ↦ 2 ^ e z).sum = T := by
  induction w generalizing T with
  | nil => exact ⟨[], [], rfl, (Nat.le_zero.mp hT).symm⟩
  | cons z w ih =>
    rcases Nat.eq_zero_or_pos T with rfl | h₀
    · exact ⟨[], z :: w, rfl, rfl⟩
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hw
    have hz := hd z List.mem_cons_self
    have hle := Nat.le_of_dvd h₀ hz
    rw [List.map_cons, List.sum_cons] at hT
    obtain ⟨u, v, rfl, hu⟩ := ih h₂ (T := T - 2 ^ e z)
      (fun y hy ↦ (pow_dvd_pow 2 (h₁ y hy)).trans (Nat.dvd_sub hz dvd_rfl)) (by omega)
    exact ⟨z :: u, v, rfl, by rw [List.map_cons, List.sum_cons, hu]; omega⟩

variable {k N m : ℕ}

/-- **The critical cells with `l c ≠ 0`.** Let `N + 1 = 2^{m+1}` and `c + 1 = 2^m`. The word of a
critical cell with `l c ≠ 0` has one letter, which belongs to a sequence of `m + 1` indices. -/
theorem exists_gen_of_critical {c : Fin N} (hN : N + 1 = 2 ^ (m + 1)) (hc : c.1 + 1 = 2 ^ m)
    {l : Fin N → Fin (k + 1)} (hl : l ∈ (shapePairing (k + 1) N).unmatched) (h : (l c).1 ≠ 0) :
    ∃ z : Gen k, shape l = [genTree z] ∧ (Gen.indices z).length = m + 1 := by
  obtain ⟨s, hs⟩ := mem_unmatched_shapePairing.mp hl
  have hsum := ((exists_shape_eq_critical_iff s _).mp ⟨l, rfl, hs⟩).1
  rw [treePairing_ι] at hs
  have hw : ((decreasingWord s.1).map fun z ↦ 2 ^ (Gen.indices z).length).sum = 2 ^ (m + 1) :=
    (sum_map_decreasingWord _ _).trans (hsum.trans hN)
  have hdec := pairwise_decreasingWord s.1
  generalize decreasingWord s.1 = w at hs hw hdec
  match w with
  | [] => exact absurd hw (Nat.two_pow_pos _).ne
  | [z] =>
    refine ⟨z, hs.symm, Nat.pow_right_injective le_rfl ?_⟩
    simpa using hw
  | z :: y :: w =>
    have hexp := hdec.imp fun {a b : Gen k} (h : b ≤ a) ↦ Gen.exponent_mono h
    simp only [← Gen.length_indices] at hexp
    have hlt : (Gen.indices z).length < m + 1 := by
      refine (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp ?_
      rw [← hw, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have := Nat.two_pow_pos (Gen.indices y).length
      omega
    have hd (x) (hx : x ∈ z :: y :: w) : 2 ^ (Gen.indices x).length ∣ 2 ^ m := by
      refine pow_dvd_pow 2 ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.lt_succ_iff.mp hlt
      · exact ((List.pairwise_cons.mp hexp).1 x hx).trans (Nat.lt_succ_iff.mp hlt)
    obtain ⟨u, v, huv, hu⟩ := exists_prefix_sum_eq (fun z : Gen k ↦ (Gen.indices z).length) hexp hd
      (by rw [hw]; exact Nat.pow_le_pow_right Nat.two_pos m.le_succ)
    refine absurd (apply_eq_zero_of_shape_eq_append (c := c) (u := u.map genTree)
      (v := v.map genTree) (by rw [← hs, huv, List.map_append]) ?_) h
    rw [labels_word, List.length_flatMap, List.map_map, hc, ← hu]
    exact congrArg List.sum (List.map_congr_left fun z _ ↦ (genTree_properties z).1)

/-- The multiset of the indices of an element of `Gen k`. -/
def indexSym (n : ℕ) (z : {z : Gen k // (Gen.indices z).length = n}) :
    Sym (Finset.Icc 1 k) n :=
  ⟨((Gen.indices z.1).attachWith (· ∈ Finset.Icc 1 k) fun i hi ↦
    Finset.mem_Icc.mpr ((Gen.mem_indices z.1).2 i hi) : Multiset _), by
      rw [Multiset.coe_card, List.length_attachWith, z.2]⟩

theorem indexSym_injective (n : ℕ) : Function.Injective (indexSym (k := k) n) := fun z y h ↦ by
  have h := congrArg (Multiset.map Subtype.val) (congrArg Subtype.val h)
  simp only [indexSym, Multiset.map_coe, List.attachWith_map_subtype_val] at h
  exact Subtype.ext (Gen.indices_injective k ((Multiset.coe_eq_coe.mp h).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) (Gen.mem_indices z.1).1 (Gen.mem_indices y.1).1))

open Classical in
/-- **The number of the critical cells with `l c ≠ 0`** is at most `C(m + k, m + 1)`. -/
theorem card_critical_le {c : Fin N} (hN : N + 1 = 2 ^ (m + 1)) (hc : c.1 + 1 = 2 ^ m) :
    ((shapePairing (k + 1) N).unmatched.filter fun l ↦ (l c).1 ≠ 0).card ≤
      (m + k).choose (m + 1) := by
  have h (l : {l // l ∈ (shapePairing (k + 1) N).unmatched.filter fun l ↦ (l c).1 ≠ 0}) :
      ∃ z : {z : Gen k // (Gen.indices z).length = m + 1}, shape l.1 = [genTree z.1] := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp l.2
    obtain ⟨z, hz, hz'⟩ := exists_gen_of_critical hN hc h₁ h₂
    exact ⟨⟨z, hz'⟩, hz⟩
  choose f hf using h
  have hinj : Function.Injective f := fun l l' he ↦
    Subtype.ext (shape_injective (by rw [hf l, hf l', he]))
  have hcard := Fintype.card_le_of_injective _ ((indexSym_injective (m + 1)).comp hinj)
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_coe, Nat.card_Icc,
    Nat.add_sub_cancel] at hcard
  exact hcard.trans_eq (congrArg (Nat.choose · _) (by omega))

end TopComb.ConfigurationRestriction
