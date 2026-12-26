module

public import TopComb.SubwordComplexes.Words
public import TopComb.Evasive.Decomposable

/-!
# Subword complexes

Let `(W, S)` be a Coxeter system, `Q` a word in the simple reflections and `w ∈ W`. The *subword
complex* `Δ(Q, w)` of Knutson and Miller has the positions of the letters of `Q` as vertices, and a
set `F` of positions is a face if the word that remains after the letters at the positions in `F`
are removed contains a reduced word for `w` as a subword.

The word is given by a finite set `S` of positions in a linear order and the letters `q x`, `x ∈ S`
(see `TopComb.SubwordComplexes.Words`), so that links and deletions of vertices are again subword
complexes on a smaller set of positions. Complexes are given by their nonempty faces; the complex
`⊥` stands for `{∅}`.

* `TopComb.SubwordComplex.subwordComplex cs q S w`: the subword complex.
* `TopComb.SubwordComplex.mem_subwordComplex_iff`: `F ⊆ S` is a face if and only if `w` is below the
  Demazure product of the word of `S \ F` in the Bruhat order.
* `TopComb.SubwordComplex.isPure_subwordComplex`: the complex is pure; its facets are the
  complements of the reduced words for `w`
  (`TopComb.SubwordComplex.mem_and_card_iff`).
* `TopComb.SubwordComplex.link_subwordComplex`: the link of a face `F` is the subword complex of the
  word of `S \ F`.
* `TopComb.SubwordComplex.deletion_insert_min_of_isLeftDescent`,
  `TopComb.SubwordComplex.deletion_insert_min_of_not_isLeftDescent`: the deletion of the first
  letter `s` is the subword complex of the remaining word for `s w` if `s w < w`, and for `w`
  otherwise; in the second case the first letter is a cone point
  (`TopComb.SubwordComplex.link_eq_deletion_of_not_isLeftDescent`). The same holds for the last
  letter.
* `TopComb.SubwordComplex.isVertexDecomposable_subwordComplex`: **subword complexes are vertex
  decomposable**, and therefore shellable (`TopComb.SubwordComplex.isShellable_subwordComplex`).

## References

* A. Knutson and E. Miller, *Subword complexes in Coxeter groups*, arXiv:math/0309259.
-/

@[expose] public section

open Finset CoxeterSystem PreAbstractSimplicialComplex

namespace TopComb.SubwordComplex

variable {ι B W : Type*} [LinearOrder ι] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (q : ι → B)

/-- **The subword complex** of the word with the letters `q x`, `x ∈ S`, and the element `w` of a
Coxeter group: a nonempty subset `F` of `S` is a face if `S \ F` contains a set of positions whose
letters form a reduced word for `w`. This is the definition of A. Knutson and E. Miller, *Subword
complexes in Coxeter groups*, arXiv:math/0309259. -/
def subwordComplex (S : Finset ι) (w : W) : PreAbstractSimplicialComplex ι where
  faces := {F | F.Nonempty ∧ F ⊆ S ∧
    ∃ T ⊆ S \ F, cs.IsReduced (subword q T) ∧ cs.wordProd (subword q T) = w}
  isRelLowerSet_faces := fun _ ⟨h₁, h₂, T, h₃, h₄⟩ => ⟨h₁, fun _ hsub hne =>
    ⟨hne, hsub.trans h₂, T, h₃.trans (sdiff_subset_sdiff Subset.rfl hsub), h₄⟩⟩

variable {cs q} {S F : Finset ι} {w : W} {d : ℕ}

theorem mem_subwordComplex_iff_exists : F ∈ subwordComplex cs q S w ↔ F.Nonempty ∧ F ⊆ S ∧
    ∃ T ⊆ S \ F, cs.IsReduced (subword q T) ∧ cs.wordProd (subword q T) = w := Iff.rfl

/-- **The faces of a subword complex** are the sets whose complement has a Demazure product that is
at least `w` in the Bruhat order. -/
theorem mem_subwordComplex_iff : F ∈ subwordComplex cs q S w ↔
    F.Nonempty ∧ F ⊆ S ∧ cs.BruhatLE w (cs.demazureProd (subword q (S \ F))) :=
  and_congr_right' (and_congr_right' ⟨fun ⟨T, h, _, h'⟩ =>
    bruhatLE_demazureProd_subword_iff.2 ⟨T, h, h'⟩, exists_isReduced_subword_eq⟩)

theorem finite_faces_subwordComplex : (subwordComplex cs q S w).faces.Finite :=
  S.powerset.finite_toSet.subset fun _ h => mem_coe.2 (mem_powerset.2 h.2.1)

/-- The number of elements of a face. -/
theorem card_add_length_le (h : F ∈ subwordComplex cs q S w) :
    F.card + cs.length w ≤ S.card := by
  obtain ⟨-, hF, T, hT, hr, rfl⟩ := h
  rw [← card_eq_length hr, ← card_sdiff_add_card_eq_card hF, add_comm]
  exact Nat.add_le_add_right (card_le_card hT) _

/-- If the word has at most `ℓ w` letters, the only possible face is the empty set. -/
theorem subwordComplex_eq_bot_of_card_le (h : S.card ≤ cs.length w) :
    subwordComplex cs q S w = ⊥ :=
  eq_bot_iff.2 fun F hF => absurd (card_add_length_le hF) (by
    have := card_pos.2 (mem_subwordComplex_iff.1 hF).1
    omega)

/-- If the word does not contain `w`, the complex has no faces. -/
theorem subwordComplex_eq_bot_of_not_bruhatLE
    (h : ¬cs.BruhatLE w (cs.demazureProd (subword q S))) : subwordComplex cs q S w = ⊥ :=
  eq_bot_iff.2 fun _ hF => absurd ((mem_subwordComplex_iff.1 hF).2.2.trans
    (bruhatLE_demazureProd_subword_of_subset sdiff_subset)) h

/-- **The facets** of the subword complex are the complements of the reduced words for `w`. -/
theorem mem_and_card_iff (hS : S.card = cs.length w + d + 1) :
    F ∈ subwordComplex cs q S w ∧ F.card = d + 1 ↔
      F ⊆ S ∧ cs.IsReduced (subword q (S \ F)) ∧ cs.wordProd (subword q (S \ F)) = w := by
  constructor
  · rintro ⟨⟨-, hF, T, hT, hr, h⟩, hc⟩
    have : T = S \ F := eq_of_subset_of_card_le hT (by
      rw [card_sdiff_of_subset hF, card_eq_length hr, h]
      omega)
    exact ⟨hF, this ▸ hr, this ▸ h⟩
  · rintro ⟨hF, hr, h⟩
    have hc : F.card = d + 1 := by
      have h₁ := card_eq_length hr
      have h₂ := card_sdiff_add_card_eq_card hF
      rw [h] at h₁
      omega
    exact ⟨⟨card_pos.1 (by omega), hF, _, Subset.rfl, hr, h⟩, hc⟩

/-- **Subword complexes are pure.** The dimension is one less than the difference of the number of
letters and the length of `w`. -/
theorem isPure_subwordComplex (hS : S.card = cs.length w + d + 1) :
    (subwordComplex cs q S w).IsPure d := by
  refine isPure_iff.2 fun F ⟨_, hF, T, hT, hr, h⟩ => ?_
  have hTS : T ⊆ S := hT.trans sdiff_subset
  obtain ⟨h₁, h₂⟩ := (mem_and_card_iff (cs := cs) (q := q) (F := S \ T) hS).2
    ⟨sdiff_subset, by rwa [Finset.sdiff_sdiff_eq_self hTS], by rwa [Finset.sdiff_sdiff_eq_self hTS]⟩
  exact ⟨S \ T, h₁, fun x hx => mem_sdiff.2 ⟨hF hx, fun h => (mem_sdiff.1 (hT h)).2 hx⟩, h₂⟩

theorem exists_isPure_subwordComplex : ∃ d, (subwordComplex cs q S w).IsPure d := by
  rcases le_or_gt S.card (cs.length w) with h | h
  · exact ⟨0, subwordComplex_eq_bot_of_card_le (cs := cs) (q := q) h ▸ isPure_bot 0⟩
  · exact ⟨S.card - cs.length w - 1, isPure_subwordComplex (by omega)⟩

/-! ### Links and deletions -/

/-- **The link of a set of positions** in a subword complex is the subword complex of the word
without these letters. -/
theorem link_subwordComplex (hF : F ⊆ S) :
    link (subwordComplex cs q S w) F = subwordComplex cs q (S \ F) w := by
  refine SetLike.ext fun G => ?_
  rw [mem_link_nonempty, mem_subwordComplex_iff, mem_subwordComplex_iff, subset_sdiff,
    sdiff_sdiff_left, union_comm F G]
  constructor
  · rintro ⟨h₁, h₂, -, h₃, h₄⟩
    exact ⟨h₁, ⟨subset_union_left.trans h₃, h₂⟩, h₄⟩
  · rintro ⟨h₁, ⟨h₂, h₃⟩, h₄⟩
    exact ⟨h₁, h₃, h₁.mono subset_union_left, union_subset h₂ hF, h₄⟩

/-- The link of a letter. -/
theorem link_singleton_insert {a : ι} (ha : a ∉ S) :
    link (subwordComplex cs q (insert a S) w) {a} = subwordComplex cs q S w := by
  rw [link_subwordComplex (singleton_subset_iff.2 (mem_insert_self a S)), sdiff_singleton_eq_erase,
    erase_insert ha]

private theorem deletion_aux {a : ι} (ha : a ∉ S) {w' : W}
    (h : ∀ T ⊆ S, cs.BruhatLE w (cs.demazureProd (subword q (insert a T))) ↔
      cs.BruhatLE w' (cs.demazureProd (subword q T))) :
    deletion (subwordComplex cs q (insert a S) w) {a} = subwordComplex cs q S w' := by
  refine SetLike.ext fun F => ?_
  rw [mem_deletion, mem_subwordComplex_iff, mem_subwordComplex_iff, singleton_subset_iff]
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    rw [insert_sdiff_of_notMem _ h₄] at h₃
    exact ⟨h₁, (subset_insert_iff_of_notMem h₄).1 h₂, (h _ sdiff_subset).1 h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have h₄ : a ∉ F := fun h => ha (h₂ h)
    refine ⟨⟨h₁, h₂.trans (subset_insert _ _), ?_⟩, h₄⟩
    rw [insert_sdiff_of_notMem _ h₄]
    exact (h _ sdiff_subset).2 h₃

section Min

variable {a : ι} (ha : ∀ x ∈ S, a < x)

include ha

/-- **The deletion of the first letter** `s`, if `s w < w`: the subword complex of the remaining
word for `s w`. -/
theorem deletion_insert_min_of_isLeftDescent (hw : cs.IsLeftDescent w (q a)) :
    deletion (subwordComplex cs q (insert a S) w) {a} =
      subwordComplex cs q S (cs.simple (q a) * w) :=
  deletion_aux (fun h => (ha a h).false) fun T hT => by
    rw [subword_insert_min fun x hx => ha x (hT hx),
      bruhatLE_demazureProd_cons_iff_of_isLeftDescent hw]

/-- The deletion of the first letter `s`, if `s w > w`: the subword complex of the remaining word
for `w`. -/
theorem deletion_insert_min_of_not_isLeftDescent (hw : ¬cs.IsLeftDescent w (q a)) :
    deletion (subwordComplex cs q (insert a S) w) {a} = subwordComplex cs q S w :=
  deletion_aux (fun h => (ha a h).false) fun T hT => by
    rw [subword_insert_min fun x hx => ha x (hT hx),
      bruhatLE_demazureProd_cons_iff_of_not_isLeftDescent hw]

/-- If the first letter `s` satisfies `s w > w`, its link and its deletion agree, so the complex is
a cone. -/
theorem link_eq_deletion_of_not_isLeftDescent (hw : ¬cs.IsLeftDescent w (q a)) :
    link (subwordComplex cs q (insert a S) w) {a} =
      deletion (subwordComplex cs q (insert a S) w) {a} :=
  (link_singleton_insert fun h => (ha a h).false).trans
    (deletion_insert_min_of_not_isLeftDescent ha hw).symm

end Min

section Max

variable {a : ι} (ha : ∀ x ∈ S, x < a)

include ha

/-- The deletion of the last letter `s`, if `w s < w`: the subword complex of the remaining word for
`w s`. -/
theorem deletion_insert_max_of_isRightDescent (hw : cs.IsRightDescent w (q a)) :
    deletion (subwordComplex cs q (insert a S) w) {a} =
      subwordComplex cs q S (w * cs.simple (q a)) :=
  deletion_aux (fun h => (ha a h).false) fun T hT => by
    rw [subword_insert_max fun x hx => ha x (hT hx),
      bruhatLE_demazureProd_concat_iff_of_isRightDescent hw]

/-- The deletion of the last letter `s`, if `w s > w`: the subword complex of the remaining word for
`w`. -/
theorem deletion_insert_max_of_not_isRightDescent (hw : ¬cs.IsRightDescent w (q a)) :
    deletion (subwordComplex cs q (insert a S) w) {a} = subwordComplex cs q S w :=
  deletion_aux (fun h => (ha a h).false) fun T hT => by
    rw [subword_insert_max fun x hx => ha x (hT hx),
      bruhatLE_demazureProd_concat_iff_of_not_isRightDescent hw]

end Max

/-! ### Vertex decomposability -/

/-- **Subword complexes are vertex decomposable.** This is a theorem of A. Knutson and E. Miller,
*Subword complexes in Coxeter groups*, arXiv:math/0309259. -/
theorem isVertexDecomposable_subwordComplex :
    IsVertexDecomposable (subwordComplex cs q S w) := by
  induction S using Finset.induction_on_min generalizing w with
  | empty =>
    rw [subwordComplex_eq_bot_of_card_le (by simp)]
    exact .bot
  | insert a S ha ih =>
    have hdel : IsVertexDecomposable (deletion (subwordComplex cs q (insert a S) w) {a}) := by
      by_cases hw : cs.IsLeftDescent w (q a)
      · rw [deletion_insert_min_of_isLeftDescent ha hw]
        exact ih
      · rw [deletion_insert_min_of_not_isLeftDescent ha hw]
        exact ih
    by_cases hv : ({a} : Finset ι) ∈ subwordComplex cs q (insert a S) w
    · refine .of_link_deletion exists_isPure_subwordComplex hv ?_ hdel
      rw [link_singleton_insert fun h => (ha a h).false]
      exact ih
    · have : deletion (subwordComplex cs q (insert a S) w) {a} =
          subwordComplex cs q (insert a S) w := by
        refine SetLike.ext fun F => mem_deletion.trans (and_iff_left_of_imp fun hF h => hv ?_)
        exact ((subwordComplex cs q (insert a S) w).isRelLowerSet_faces hF).2 h
          (singleton_nonempty a)
      exact this ▸ hdel

/-- **Subword complexes are shellable** (A. Knutson and E. Miller, *Subword complexes in Coxeter
groups*, arXiv:math/0309259). -/
theorem isShellable_subwordComplex (hS : S.card = cs.length w + d + 1) :
    (subwordComplex cs q S w).IsShellable d :=
  isVertexDecomposable_subwordComplex.isShellable (isPure_subwordComplex hS)

end TopComb.SubwordComplex
