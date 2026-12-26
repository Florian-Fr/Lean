module

public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.GroupTheory.Coxeter.ChainProperty
public import Mathlib.Data.Finset.Sort

/-!
# Words indexed by finite sets of positions

Let `(W, S)` be a Coxeter system with simple reflections `s i`, `i : B`, and let `q : ι → B` be a
family of letters whose index set `ι` is linearly ordered. The elements of `ι` are called
*positions*. A finite set `S` of positions gives the word `subword q S` of the letters `q x`,
`x ∈ S`, in the order of the positions. For a word `Q` one takes `ι = Fin Q.length` and
`q = Q.get`; the subwords of `Q` are then the words `subword q S`
(`TopComb.SubwordComplex.sublist_subword_iff`).

* `TopComb.SubwordComplex.subword_insert_min`, `TopComb.SubwordComplex.subword_insert_max`: a
  position before or after all others gives a new first or last letter.
* `TopComb.SubwordComplex.bruhatLE_demazureProd_subword_iff`: the elements below the Demazure
  product of `subword q S` in the Bruhat order are the products of the words `subword q T` with
  `T ⊆ S`; the set `T` can be chosen such that the word is reduced
  (`TopComb.SubwordComplex.exists_isReduced_subword_eq`).
* `TopComb.SubwordComplex.isGreatest_demazureProd`: **the Demazure product of a word is the greatest
  element, in the Bruhat order, among the products of its subwords.**

## References

* A. Knutson and E. Miller, *Subword complexes in Coxeter groups*, arXiv:math/0309259.
-/

@[expose] public section

open Finset CoxeterSystem

namespace TopComb.SubwordComplex

variable {ι B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **The Demazure product of a word is the greatest product of a subword**, in the Bruhat order
(A. Knutson and E. Miller, arXiv:math/0309259). -/
theorem isGreatest_demazureProd (ω : List B) :
    @IsGreatest W cs.bruhatPartialOrder.toPreorder.toLE
      {w | ∃ σ : List B, σ.Sublist ω ∧ cs.wordProd σ = w} (cs.demazureProd ω) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, h, -, e⟩ := cs.exists_sublist_isReduced_wordProd_eq_demazureProd ω
    exact ⟨σ, h, e⟩
  · rintro _ ⟨σ, h, rfl⟩
    exact (congrFun₂ cs.bruhatPartialOrder_le _ _).mpr
      (cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.2 ⟨σ, h, rfl⟩)

section Cons

variable {cs}

/-- If `s i` is a left descent of `u`, then `u` is below the Demazure product of `i :: ω` if and
only if `s i * u` is below the Demazure product of `ω`. -/
theorem bruhatLE_demazureProd_cons_iff_of_isLeftDescent {u : W} {i : B} {ω : List B}
    (hu : cs.IsLeftDescent u i) : cs.BruhatLE u (cs.demazureProd (i :: ω)) ↔
      cs.BruhatLE (cs.simple i * u) (cs.demazureProd ω) := by
  have hsu : ¬cs.IsLeftDescent (cs.simple i * u) i := by
    rw [cs.isLeftDescent_iff_not_isLeftDescent_mul] at hu
    exact hu
  by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
  · rw [cs.demazureProd_cons_of_isLeftDescent h]
    refine ⟨fun h' => h'.simple_mul_of_isLeftDescent i h, fun h' => ?_⟩
    simpa using h'.simple_mul_of_isLeftDescent i h
  · rw [cs.demazureProd_cons_of_not_isLeftDescent h]
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · simpa using h'.simple_mul_simple_mul_of_isLeftDescent hu
    · simpa using h'.simple_mul_of_not_isLeftDescent i h

/-- If `s i` is not a left descent of `u`, then `u` is below the Demazure product of `i :: ω` if and
only if `u` is below the Demazure product of `ω`. -/
theorem bruhatLE_demazureProd_cons_iff_of_not_isLeftDescent {u : W} {i : B} {ω : List B}
    (hu : ¬cs.IsLeftDescent u i) : cs.BruhatLE u (cs.demazureProd (i :: ω)) ↔
      cs.BruhatLE u (cs.demazureProd ω) := by
  refine ⟨fun h' => ?_, fun h' => h'.trans (cs.bruhatLE_demazureProd_cons i ω)⟩
  by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
  · rwa [cs.demazureProd_cons_of_isLeftDescent h] at h'
  · rw [cs.demazureProd_cons_of_not_isLeftDescent h] at h'
    simpa using h'.bruhatLE_simple_mul hu

/-- If `s i` is a right descent of `u`, then `u` is below the Demazure product of `ω ++ [i]` if and
only if `u * s i` is below the Demazure product of `ω`. -/
theorem bruhatLE_demazureProd_concat_iff_of_isRightDescent {u : W} {i : B} {ω : List B}
    (hu : cs.IsRightDescent u i) : cs.BruhatLE u (cs.demazureProd (ω ++ [i])) ↔
      cs.BruhatLE (u * cs.simple i) (cs.demazureProd ω) := by
  have h := bruhatLE_demazureProd_cons_iff_of_isLeftDescent (ω := ω.reverse)
    (cs.isLeftDescent_inv_iff.2 hu)
  rwa [← List.reverse_concat', cs.demazureProd_reverse, cs.demazureProd_reverse, bruhatLE_inv_iff,
    ← cs.inv_simple i, ← mul_inv_rev, bruhatLE_inv_iff] at h

/-- If `s i` is not a right descent of `u`, then `u` is below the Demazure product of `ω ++ [i]` if
and only if `u` is below the Demazure product of `ω`. -/
theorem bruhatLE_demazureProd_concat_iff_of_not_isRightDescent {u : W} {i : B} {ω : List B}
    (hu : ¬cs.IsRightDescent u i) : cs.BruhatLE u (cs.demazureProd (ω ++ [i])) ↔
      cs.BruhatLE u (cs.demazureProd ω) := by
  have h := bruhatLE_demazureProd_cons_iff_of_not_isLeftDescent (ω := ω.reverse)
    (mt cs.isLeftDescent_inv_iff.1 hu)
  rwa [← List.reverse_concat', cs.demazureProd_reverse, cs.demazureProd_reverse, bruhatLE_inv_iff,
    bruhatLE_inv_iff] at h

end Cons

section Subword

variable [LinearOrder ι] (q : ι → B)

/-- **The word with the letters `q x` for `x ∈ S`**, in the order of the positions. -/
def subword (S : Finset ι) : List B := S.sort.map q

variable {q}

@[simp]
theorem subword_empty : subword q ∅ = [] := by simp [subword]

@[simp]
theorem length_subword (S : Finset ι) : (subword q S).length = S.card := by simp [subword]

/-- The letters of a set of positions with a first position. -/
theorem subword_insert_min {a : ι} {S : Finset ι} (h : ∀ x ∈ S, a < x) :
    subword q (insert a S) = q a :: subword q S := by
  rw [subword, sort_insert _ (fun x hx => (h x hx).le) fun ha => (h a ha).false]
  rfl

theorem subword_singleton (a : ι) : subword q {a} = [q a] := by simp [subword]

/-- The letters of a union of two sets of positions, one before the other. -/
theorem subword_union {S T : Finset ι} (h : ∀ x ∈ S, ∀ y ∈ T, x < y) :
    subword q (S ∪ T) = subword q S ++ subword q T := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S ha ih =>
    rw [insert_union, subword_insert_min fun x hx => ?_, subword_insert_min ha,
      ih fun x hx => h x (mem_insert_of_mem hx), List.cons_append]
    rcases mem_union.1 hx with hx | hx
    exacts [ha x hx, h a (mem_insert_self _ _) x hx]

/-- The letters of a set of positions with a last position. -/
theorem subword_insert_max {a : ι} {S : Finset ι} (h : ∀ x ∈ S, x < a) :
    subword q (insert a S) = subword q S ++ [q a] := by
  rw [insert_eq, union_comm, subword_union fun x hx y hy => mem_singleton.1 hy ▸ h x hx,
    subword_singleton]

/-- **The subwords** of `subword q S` are the words `subword q T` with `T ⊆ S`. -/
theorem sublist_subword_iff {S : Finset ι} {σ : List B} :
    σ.Sublist (subword q S) ↔ ∃ T ⊆ S, subword q T = σ := by
  induction S using Finset.induction_on_min generalizing σ with
  | empty => simp [subset_empty, eq_comm]
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => (ha a h).false
    rw [subword_insert_min ha, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨r, rfl, h⟩)
      · obtain ⟨T, hT, rfl⟩ := ih.1 h
        exact ⟨T, hT.trans (subset_insert _ _), rfl⟩
      · obtain ⟨T, hT, rfl⟩ := ih.1 h
        exact ⟨insert a T, insert_subset_insert a hT, subword_insert_min fun x hx => ha x (hT hx)⟩
    · rintro ⟨T, hT, rfl⟩
      by_cases haT : a ∈ T
      · have h : T.erase a ⊆ S := subset_insert_iff.1 hT
        refine Or.inr ⟨subword q (T.erase a), ?_, ih.2 ⟨_, h, rfl⟩⟩
        rw [← subword_insert_min fun x hx => ha x (h hx), insert_erase haT]
      · exact Or.inl (ih.2 ⟨T, (subset_insert_iff_of_notMem haT).1 hT, rfl⟩)

theorem subword_sublist {S T : Finset ι} (h : T ⊆ S) :
    (subword q T).Sublist (subword q S) := sublist_subword_iff.2 ⟨T, h, rfl⟩

variable {cs}

/-- **The subword property** for the Demazure product of a subword. -/
theorem bruhatLE_demazureProd_subword_iff {S : Finset ι} {w : W} :
    cs.BruhatLE w (cs.demazureProd (subword q S)) ↔ ∃ T ⊆ S, cs.wordProd (subword q T) = w := by
  rw [bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨T, hT, rfl⟩ := sublist_subword_iff.1 hσ
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, subword_sublist hT, rfl⟩

/-- An element below the Demazure product of a word is the product of a **reduced** subword. -/
theorem exists_isReduced_subword_eq {S : Finset ι} {w : W}
    (h : cs.BruhatLE w (cs.demazureProd (subword q S))) :
    ∃ T ⊆ S, cs.IsReduced (subword q T) ∧ cs.wordProd (subword q T) = w := by
  obtain ⟨T, hT, rfl⟩ := bruhatLE_demazureProd_subword_iff.1 h
  obtain ⟨σ, hσ, h₁, h₂⟩ := cs.exists_isReduced_sublist (subword q T)
  obtain ⟨T', hT', rfl⟩ := sublist_subword_iff.1 hσ
  exact ⟨T', hT'.trans hT, h₁, h₂⟩

theorem bruhatLE_demazureProd_subword_of_subset {S T : Finset ι} (h : T ⊆ S) :
    cs.BruhatLE (cs.demazureProd (subword q T)) (cs.demazureProd (subword q S)) :=
  cs.bruhatLE_demazureProd_of_sublist (subword_sublist h)

/-- A reduced subword has as many letters as the length of its product. -/
theorem card_eq_length {T : Finset ι} (h : cs.IsReduced (subword q T)) :
    T.card = cs.length (cs.wordProd (subword q T)) := by
  rw [h.eq, length_subword]

theorem length_wordProd_subword_le (T : Finset ι) :
    cs.length (cs.wordProd (subword q T)) ≤ T.card :=
  (cs.length_wordProd_le _).trans_eq (length_subword T)

/-- A subword whose number of letters is the length of its product is reduced. -/
theorem isReduced_of_card_eq {T : Finset ι}
    (h : cs.length (cs.wordProd (subword q T)) = T.card) : cs.IsReduced (subword q T) :=
  h.trans (length_subword T).symm

end Subword

end TopComb.SubwordComplex
