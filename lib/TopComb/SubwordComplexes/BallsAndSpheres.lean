module

public import TopComb.SubwordComplexes.Basic
public import TopComb.SubwordComplexes.ShellableBalls
public import TopComb.Nerve.Polyhedron
import TopComb.CohenMacaulay.Sphere
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# Subword complexes are balls or spheres

Let `Δ(Q, w)` be the subword complex of a word `Q` of length `ℓ w + d + 1` that contains `w`, and
let `δ(Q)` be the Demazure product of `Q`.

* `TopComb.SubwordComplex.card_filter_erase_eq`: a word with `ℓ w + 1` letters that contains `w` has
  exactly two letters whose removal gives a reduced word for `w` if its Demazure product is `w`, and
  exactly one otherwise.
* `TopComb.SubwordComplex.isCombinatorialSphere_subwordComplex`,
  `TopComb.SubwordComplex.isCombinatorialBall_subwordComplex`: **`Δ(Q, w)` is a combinatorial
  `d`-sphere if `δ(Q) = w` and a combinatorial `d`-ball otherwise.** The equivalences are
  `TopComb.SubwordComplex.isCombinatorialSphere_iff` and
  `TopComb.SubwordComplex.isCombinatorialBall_iff`.
* `TopComb.SubwordComplex.mem_pseudomanifoldBoundary_iff`: **a face is in the boundary if and only
  if the Demazure product of the complementary word is not `w`.**
* `TopComb.SubwordComplex.nonempty_homeomorph_sphere`,
  `TopComb.SubwordComplex.contractibleSpace_subwordComplex`: the polyhedra.

The complex is shellable, and by the count of the letters every face with `d` elements is contained
in one or two facets, so the theorem of Danaraj and Klee applies.

## References

* A. Knutson and E. Miller, *Subword complexes in Coxeter groups*, arXiv:math/0309259.
-/

@[expose] public section

open Finset CoxeterSystem PreAbstractSimplicialComplex

namespace TopComb.SubwordComplex

variable {ι B W : Type*} [LinearOrder ι] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {q : ι → B} {S F : Finset ι} {w : W} {d : ℕ}

section Count

/-- A word with `ℓ w` letters whose Demazure product is at least `w` is a reduced word for `w`. -/
theorem wordProd_eq_of_bruhatLE (hS : S.card = cs.length w)
    (hw : cs.BruhatLE w (cs.demazureProd (subword q S))) :
    cs.IsReduced (subword q S) ∧ cs.wordProd (subword q S) = w := by
  obtain ⟨T, hT, hr, h⟩ := exists_isReduced_subword_eq hw
  obtain rfl : T = S := eq_of_subset_of_card_le hT (by rw [hS, ← h, card_eq_length hr])
  exact ⟨hr, h⟩

open Classical in
/-- **The letters that can be removed.** Let `S` be a word with `ℓ w + 1` letters whose Demazure
product is at least `w`. If the Demazure product is `w`, there are exactly two letters whose removal
gives a word for `w`; otherwise there is exactly one. This is a lemma of A. Knutson and E. Miller,
arXiv:math/0309259. -/
theorem card_filter_erase_eq (hS : S.card = cs.length w + 1)
    (hw : cs.BruhatLE w (cs.demazureProd (subword q S))) :
    (S.filter fun a => cs.wordProd (subword q (S.erase a)) = w).card =
      if cs.demazureProd (subword q S) = w then 2 else 1 := by
  induction S using Finset.induction_on_min generalizing w with
  | empty => simp at hS
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h => (hm m h).false
    rw [card_insert_of_notMem hmS, Nat.add_right_cancel_iff] at hS
    have herase (b : ι) (hb : b ∈ S) : (cs.wordProd (subword q ((insert m S).erase b)) = w) ↔
        cs.wordProd (subword q (S.erase b)) = cs.simple (q m) * w := by
      rw [erase_insert_of_ne (by rintro rfl; exact hmS hb),
        subword_insert_min fun x hx => hm x (mem_of_mem_erase hx), cs.wordProd_cons]
      constructor
      · rintro rfl
        simp
      · intro h
        rw [h]
        simp
    have hcount : ((insert m S).filter fun a =>
        cs.wordProd (subword q ((insert m S).erase a)) = w).card =
        (if cs.wordProd (subword q S) = w then 1 else 0) +
          (S.filter fun a => cs.wordProd (subword q (S.erase a)) = cs.simple (q m) * w).card := by
      rw [filter_insert, erase_insert hmS, filter_congr herase]
      split_ifs with h
      · rw [card_insert_of_notMem fun h => hmS (mem_filter.1 h).1, add_comm]
      · rw [zero_add]
    rw [hcount, subword_insert_min hm] at *
    by_cases hd : cs.IsLeftDescent w (q m)
    · have hlen : cs.length (cs.simple (q m) * w) + 1 = cs.length w :=
        cs.isLeftDescent_iff.1 hd
      have hw' := (bruhatLE_demazureProd_cons_iff_of_isLeftDescent hd).1 hw
      rw [ih (by omega) hw']
      by_cases h₁ : cs.demazureProd (subword q S) = cs.simple (q m) * w
      · have h₂ : ¬cs.IsLeftDescent (cs.demazureProd (subword q S)) (q m) := by
          rw [h₁]
          exact cs.isLeftDescent_iff_not_isLeftDescent_mul.1 hd
        have h₃ : cs.wordProd (subword q S) ≠ w := fun h => by
          have hr : cs.IsReduced (subword q S) := isReduced_of_card_eq (by rw [h, hS])
          rw [cs.demazureProd_eq_wordProd_of_isReduced hr, h] at h₁
          rw [← h₁] at hlen
          omega
        rw [ite_eq_right h₃, ite_eq_left h₁, cs.demazureProd_cons_of_not_isLeftDescent h₂, h₁,
          cs.simple_mul_simple_cancel_left, ite_eq_left rfl]
      · rw [ite_eq_right h₁]
        by_cases h₂ : cs.wordProd (subword q S) = w
        · have hr : cs.IsReduced (subword q S) := isReduced_of_card_eq (by rw [h₂, hS])
          have h₃ := cs.demazureProd_eq_wordProd_of_isReduced hr
          rw [ite_eq_left h₂, cs.demazureProd_cons_of_isLeftDescent (by rwa [h₃, h₂]), h₃,
            ite_eq_left h₂]
        · rw [ite_eq_right h₂, ite_eq_right]
          intro h₃
          by_cases h₄ : cs.IsLeftDescent (cs.demazureProd (subword q S)) (q m)
          · rw [cs.demazureProd_cons_of_isLeftDescent h₄] at h₃
            exact h₂ (wordProd_eq_of_bruhatLE hS (h₃ ▸ cs.bruhatLE_refl _)).2
          · rw [cs.demazureProd_cons_of_not_isLeftDescent h₄] at h₃
            exact h₁ (by rw [← h₃, cs.simple_mul_simple_cancel_left])
    · have hlen : cs.length (cs.simple (q m) * w) = cs.length w + 1 :=
        cs.not_isLeftDescent_iff.1 hd
      obtain ⟨hr, h⟩ := wordProd_eq_of_bruhatLE hS
        ((bruhatLE_demazureProd_cons_iff_of_not_isLeftDescent hd).1 hw)
      have h₀ : (S.filter fun a =>
          cs.wordProd (subword q (S.erase a)) = cs.simple (q m) * w) = ∅ := by
        refine filter_eq_empty_iff.2 fun a ha h' => ?_
        have h₁ := length_wordProd_subword_le (cs := cs) (q := q) (S.erase a)
        rw [h', hlen, card_erase_of_mem ha] at h₁
        omega
      rw [h₀, card_empty, ite_eq_left h, ite_eq_right]
      rw [cs.demazureProd_cons_of_not_isLeftDescent
        (by rwa [cs.demazureProd_eq_wordProd_of_isReduced hr, h]),
        cs.demazureProd_eq_wordProd_of_isReduced hr, h]
      intro h'
      rw [h'] at hlen
      omega

/-- **Different letters of a reduced word** give different elements if their removal leaves a
reduced word. -/
theorem eq_of_wordProd_erase_eq (hS : cs.IsReduced (subword q S)) {a b : ι} (ha : a ∈ S)
    (hb : b ∈ S) (hr : cs.IsReduced (subword q (S.erase a)))
    (h : cs.wordProd (subword q (S.erase a)) = cs.wordProd (subword q (S.erase b))) : a = b := by
  classical
  have h₁ := card_eq_length hr
  have h₂ := card_eq_length hS
  have h₃ := card_erase_add_one ha
  have h₄ := card_filter_erase_eq (cs := cs) (q := q) (S := S)
    (w := cs.wordProd (subword q (S.erase a))) (by omega)
    (bruhatLE_demazureProd_subword_iff.2 ⟨_, erase_subset _ _, rfl⟩)
  rw [ite_eq_right] at h₄
  · exact card_le_one.1 h₄.le a (mem_filter.2 ⟨ha, rfl⟩) b (mem_filter.2 ⟨hb, h.symm⟩)
  · rw [cs.demazureProd_eq_wordProd_of_isReduced hS]
    intro h₅
    rw [h₅] at h₂
    omega

end Count

/-- The facets that contain a face with `d` elements correspond to the letters of the complementary
word whose removal gives a word for `w`. -/
theorem incidentFacets_eq (hS : S.card = cs.length w + d + 1) (hF : F ⊆ S) (hd : F.card = d) :
    (subwordComplex cs q S w).incidentFacets d F = (fun a => insert a F) ''
      {a | a ∈ S \ F ∧ cs.wordProd (subword q ((S \ F).erase a)) = w} := by
  have hc : (S \ F).card = cs.length w + 1 := by
    rw [card_sdiff_of_subset hF]
    omega
  ext G
  rw [mem_incidentFacets_iff, and_left_comm, mem_and_card_iff hS]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have hG : (G \ F).card = 1 := by
      have := card_eq_length h₃
      have h₅ := card_sdiff_add_card_eq_card h₂
      have h₆ := card_sdiff_add_card_eq_card h₁
      rw [h₄] at this
      omega
    obtain ⟨a, ha⟩ := card_eq_one.1 hG
    have haG : a ∈ G \ F := ha ▸ mem_singleton_self a
    have hG' : insert a F = G := by
      rw [insert_eq, ← ha, sdiff_union_of_subset h₁]
    refine ⟨a, ⟨mem_sdiff.2 ⟨h₂ (mem_sdiff.1 haG).1, (mem_sdiff.1 haG).2⟩, ?_⟩, hG'⟩
    rwa [← sdiff_insert, hG']
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    refine ⟨subset_insert _ _, insert_subset (mem_sdiff.1 ha).1 hF, ?_, by rwa [sdiff_insert]⟩
    refine isReduced_of_card_eq ?_
    rw [sdiff_insert, h, card_erase_of_mem ha, hc, Nat.add_sub_cancel]

open Classical in
/-- **The number of facets that contain a face with `d` elements** is two if the Demazure product of
the complementary word is `w`, and one otherwise. -/
theorem encard_incidentFacets (hS : S.card = cs.length w + d + 1) (hF : F ⊆ S) (hd : F.card = d)
    (hw : cs.BruhatLE w (cs.demazureProd (subword q (S \ F)))) :
    ((subwordComplex cs q S w).incidentFacets d F).encard =
      if cs.demazureProd (subword q (S \ F)) = w then 2 else 1 := by
  classical
  have hc : (S \ F).card = cs.length w + 1 := by
    rw [card_sdiff_of_subset hF]
    omega
  have h := card_filter_erase_eq hc hw
  rw [incidentFacets_eq hS hF hd, Set.InjOn.encard_image, ← coe_filter,
    Set.encard_coe_eq_coe_finsetCard, h]
  · split_ifs <;> rfl
  · intro a ha b hb hab
    have : a ∈ insert b F := (show insert a F = insert b F from hab) ▸ mem_insert_self a F
    exact (mem_insert.1 this).resolve_right (mem_sdiff.1 ha.1).2

theorem isWeakPseudomanifold_subwordComplex (hS : S.card = cs.length w + d + 1) :
    (subwordComplex cs q S w).IsWeakPseudomanifold d := by
  refine isWeakPseudomanifold_iff.2 ⟨isPure_subwordComplex hS, fun F hF => ?_⟩
  obtain ⟨h₁, h₂⟩ := isRidge_iff.1 hF
  obtain ⟨-, h₃, h₄⟩ := mem_subwordComplex_iff.1 h₁
  rw [encard_incidentFacets hS h₃ h₂ h₄]
  split_ifs <;> decide

/-- **Boundary ridges** of the subword complex. -/
theorem isBoundaryRidge_iff_demazureProd (hS : S.card = cs.length w + d + 1) :
    (subwordComplex cs q S w).IsBoundaryRidge d F ↔ F ∈ subwordComplex cs q S w ∧ F.card = d ∧
      cs.demazureProd (subword q (S \ F)) ≠ w := by
  rw [isBoundaryRidge_iff, isRidge_iff, and_assoc]
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  obtain ⟨-, h₃, h₄⟩ := mem_subwordComplex_iff.1 h₁
  rw [encard_incidentFacets hS h₃ h₂ h₄]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- For `u < w` in the Bruhat order there is an element between them whose length is `ℓ u + 1`. -/
theorem exists_bruhatLE_length_eq {u v : W} (h : cs.BruhatLE u v) (hne : u ≠ v) :
    ∃ x, cs.BruhatLE u x ∧ cs.BruhatLE x v ∧ cs.length x = cs.length u + 1 := by
  induction hn : cs.length v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    obtain ⟨z, h₁, h₂, h₃⟩ := h.exists_bruhatStep_of_ne hne
    by_cases hz : u = z
    · exact ⟨v, h, cs.bruhatLE_refl v, by rw [hz, h₃]⟩
    · obtain ⟨x, h₄, h₅, h₆⟩ := ih _ (by omega) h₁ hz rfl
      exact ⟨x, h₄, h₅.trans h₂.bruhatLE, h₆⟩

/-- If the Demazure product of the word that is left after the removal of `F ⊆ S` is larger than
`w`, then `F` is contained in a face with `d` elements that has the same property. -/
theorem exists_card_eq_and_demazureProd_ne (hS : S.card = cs.length w + d + 1) (hF : F ⊆ S)
    (hw : cs.BruhatLE w (cs.demazureProd (subword q (S \ F))))
    (hne : cs.demazureProd (subword q (S \ F)) ≠ w) : ∃ G, F ⊆ G ∧ G ⊆ S ∧ G.card = d ∧
      cs.BruhatLE w (cs.demazureProd (subword q (S \ G))) ∧
        cs.demazureProd (subword q (S \ G)) ≠ w := by
  obtain ⟨x, h₁, h₂, h₃⟩ := exists_bruhatLE_length_eq hw hne.symm
  obtain ⟨T, hT, hr, rfl⟩ := exists_isReduced_subword_eq h₂
  have hTS : T ⊆ S := hT.trans sdiff_subset
  have hc := card_eq_length hr
  refine ⟨S \ T, fun x hx => mem_sdiff.2 ⟨hF hx, fun h => (mem_sdiff.1 (hT h)).2 hx⟩,
    sdiff_subset, by rw [card_sdiff_of_subset hTS]; omega, ?_⟩
  rw [Finset.sdiff_sdiff_eq_self hTS, cs.demazureProd_eq_wordProd_of_isReduced hr]
  refine ⟨h₁, fun h => ?_⟩
  rw [h] at h₃
  omega

/-- **The boundary of a subword complex.** Let `Q` be a word with `ℓ w + d + 1` letters. A face `F`
of `Δ(Q, w)` belongs to the boundary if and only if the Demazure product of the word `Q \ F` is
different from `w`. This is a theorem of A. Knutson and E. Miller, *Subword complexes in Coxeter
groups*, arXiv:math/0309259. -/
theorem mem_pseudomanifoldBoundary_iff (hS : S.card = cs.length w + d + 1) :
    F ∈ (subwordComplex cs q S w).pseudomanifoldBoundary d ↔
      F ∈ subwordComplex cs q S w ∧ cs.demazureProd (subword q (S \ F)) ≠ w := by
  rw [PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨h₁, G, hG, hFG⟩
    obtain ⟨h₂, h₃, h₄⟩ := (isBoundaryRidge_iff_demazureProd hS).1 hG
    refine ⟨((subwordComplex cs q S w).isRelLowerSet_faces h₂).2 hFG h₁, fun h₅ => h₄ ?_⟩
    refine BruhatLE.antisymm (cs := cs) ?_ (mem_subwordComplex_iff.1 h₂).2.2
    have := bruhatLE_demazureProd_subword_of_subset (cs := cs) (q := q)
      (sdiff_subset_sdiff (Subset.refl S) hFG)
    rwa [h₅] at this
  · rintro ⟨h₁, h₂⟩
    obtain ⟨h₃, h₄, h₅⟩ := mem_subwordComplex_iff.1 h₁
    obtain ⟨G, h₆, h₇, h₈, h₉, h₁₀⟩ := exists_card_eq_and_demazureProd_ne hS h₄ h₅ h₂
    exact ⟨h₃, G, (isBoundaryRidge_iff_demazureProd hS).2
      ⟨mem_subwordComplex_iff.2 ⟨h₃.mono h₆, h₇, h₉⟩, h₈, h₁₀⟩, h₆⟩

/-! ### Balls and spheres -/

/-- The subword complex has a face if the word contains `w` and has more than `ℓ w` letters. -/
theorem subwordComplex_ne_bot (hS : S.card = cs.length w + d + 1)
    (hw : cs.BruhatLE w (cs.demazureProd (subword q S))) : subwordComplex cs q S w ≠ ⊥ := by
  obtain ⟨T, hT, hr, h⟩ := exists_isReduced_subword_eq hw
  have h₁ := ((mem_and_card_iff (cs := cs) (q := q) (F := S \ T) hS).2 ⟨sdiff_subset, by
    rwa [Finset.sdiff_sdiff_eq_self hT], by rwa [Finset.sdiff_sdiff_eq_self hT]⟩).1
  exact fun h₂ => (h₂ ▸ h₁ : S \ T ∈ (⊥ : PreAbstractSimplicialComplex ι))

/-- In dimension `0` the vertices are the letters that can be removed. -/
private theorem mem_iff_of_card_eq_one (hS : S.card = cs.length w + 1) :
    F ∈ subwordComplex cs q S w ↔
      ∃ a ∈ S, cs.wordProd (subword q (S.erase a)) = w ∧ F = {a} := by
  constructor
  · intro h
    have h₁ := card_add_length_le h
    have h₂ := card_pos.2 (mem_subwordComplex_iff.1 h).1
    obtain ⟨a, rfl⟩ := card_eq_one.1 (show F.card = 1 by omega)
    obtain ⟨h₃, -, h₄⟩ := (mem_and_card_iff (d := 0) hS).1 ⟨h, card_singleton a⟩
    exact ⟨a, singleton_subset_iff.1 h₃, by rwa [← sdiff_singleton_eq_erase], rfl⟩
  · rintro ⟨a, ha, h, rfl⟩
    rw [← sdiff_singleton_eq_erase] at h
    refine ((mem_and_card_iff (d := 0) hS).2
      ⟨singleton_subset_iff.2 ha, isReduced_of_card_eq ?_, h⟩).1
    rw [h, card_sdiff_of_subset (singleton_subset_iff.2 ha), card_singleton, hS]
    rfl

/-- **Subword complexes that are spheres.** Let `Q` be a word with `ℓ w + d + 1` letters. If the
Demazure product of `Q` is `w`, then `Δ(Q, w)` is a combinatorial `d`-sphere. This is a theorem of
A. Knutson and E. Miller, *Subword complexes in Coxeter groups*, arXiv:math/0309259. -/
theorem isCombinatorialSphere_subwordComplex (hS : S.card = cs.length w + d + 1)
    (hw : cs.demazureProd (subword q S) = w) :
    (subwordComplex cs q S w).IsCombinatorialSphere d := by
  classical
  have hw' : cs.BruhatLE w (cs.demazureProd (subword q S)) := hw ▸ cs.bruhatLE_refl _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h := card_filter_erase_eq hS hw'
    rw [ite_eq_left hw] at h
    refine IsCombinatorialSphere.zero_iff.2 ⟨_, h, SetLike.ext fun F => ?_⟩
    rw [mem_iff_of_card_eq_one hS, mem_simplexBoundary]
    constructor
    · rintro ⟨a, ha, h₁, rfl⟩
      refine ⟨singleton_nonempty a, (singleton_subset_iff.2 (mem_filter.2 ⟨ha, h₁⟩)).ssubset_of_ne
        fun h₂ => ?_⟩
      rw [← h₂, card_singleton] at h
      omega
    · rintro ⟨h₁, h₂⟩
      have h₃ := card_lt_card h₂
      have h₄ := card_pos.2 h₁
      obtain ⟨a, rfl⟩ := card_eq_one.1 (show F.card = 1 by omega)
      obtain ⟨h₅, h₆⟩ := mem_filter.1 (singleton_subset_iff.1 h₂.subset)
      exact ⟨a, h₅, h₆, rfl⟩
  · refine IsShellable.isCombinatorialSphere_of_isClosedWeakPseudomanifold hd
      (subwordComplex_ne_bot hS hw') (isShellable_subwordComplex hS)
      (isClosedWeakPseudomanifold_iff.2 ⟨isWeakPseudomanifold_subwordComplex hS,
        pseudomanifoldBoundary_eq_bot_iff.2 fun F hF => ?_⟩)
    obtain ⟨h₁, -, h₂⟩ := (isBoundaryRidge_iff_demazureProd hS).1 hF
    refine h₂ (BruhatLE.antisymm (cs := cs) ?_ (mem_subwordComplex_iff.1 h₁).2.2)
    exact hw ▸ bruhatLE_demazureProd_subword_of_subset sdiff_subset

/-- **Subword complexes that are balls.** Let `Q` be a word with `ℓ w + d + 1` letters. If the
Demazure product of `Q` is larger than `w`, then `Δ(Q, w)` is a combinatorial `d`-ball. This is a
theorem of A. Knutson and E. Miller, *Subword complexes in Coxeter groups*, arXiv:math/0309259. -/
theorem isCombinatorialBall_subwordComplex (hS : S.card = cs.length w + d + 1)
    (hw : cs.BruhatLE w (cs.demazureProd (subword q S)))
    (hne : cs.demazureProd (subword q S) ≠ w) :
    (subwordComplex cs q S w).IsCombinatorialBall d := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h := card_filter_erase_eq hS hw
    rw [ite_eq_right hne] at h
    obtain ⟨a, ha⟩ := card_eq_one.1 h
    refine isCombinatorialBall_zero_iff.2 ⟨a, SetLike.ext fun F => ?_⟩
    rw [mem_iff_of_card_eq_one hS, mem_simplex, subset_singleton_iff]
    constructor
    · rintro ⟨b, hb, h₁, rfl⟩
      exact ⟨singleton_nonempty b, Or.inr (congrArg _ (mem_singleton.1
        (ha ▸ mem_filter.2 ⟨hb, h₁⟩)))⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := mem_filter.1 (ha.symm ▸ mem_singleton_self a :
        a ∈ S.filter fun a => cs.wordProd (subword q (S.erase a)) = w)
      exact ⟨a, h₃, h₄, h₂.resolve_left h₁.ne_empty⟩
  · obtain ⟨G, -, h₁, h₂, h₃, h₄⟩ := exists_card_eq_and_demazureProd_ne (F := ∅) hS
      (empty_subset S) (by rwa [sdiff_empty]) (by rwa [sdiff_empty])
    exact isCombinatorialBall_of_isShellable hd (isShellable_subwordComplex hS)
      (isWeakPseudomanifold_subwordComplex hS) ((isBoundaryRidge_iff_demazureProd hS).2
        ⟨mem_subwordComplex_iff.2 ⟨card_pos.1 (by omega), h₁, h₃⟩, h₂, h₄⟩)

/-- A combinatorial sphere is not a combinatorial ball. -/
private theorem not_isCombinatorialBall {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsCombinatorialSphere d) : ¬K.IsCombinatorialBall d := fun h => by
  have h₁ := PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq hK
  rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.eulerChar_eq_one h] at h₁
  have h₂ : ((-1 : ℤ) ^ d) = 0 := by linarith
  exact absurd h₂ (pow_ne_zero _ (by norm_num))

/-- **A subword complex is a sphere if and only if the Demazure product of the word is `w`**
(A. Knutson and E. Miller, *Subword complexes in Coxeter groups*, arXiv:math/0309259). The word
contains a reduced word for `w`, which is the condition that `w` is at most the Demazure product,
and it has `ℓ w + d + 1` letters, at least one more than `ℓ w`. -/
theorem isCombinatorialSphere_iff (hS : S.card = cs.length w + d + 1)
    (hw : cs.BruhatLE w (cs.demazureProd (subword q S))) :
    (subwordComplex cs q S w).IsCombinatorialSphere d ↔ cs.demazureProd (subword q S) = w :=
  ⟨fun h => by_contra fun hne => not_isCombinatorialBall h
    (isCombinatorialBall_subwordComplex hS hw hne), isCombinatorialSphere_subwordComplex hS⟩

/-- The subword complex of a word that contains a reduced word for `w` and has `ℓ w + d + 1` letters
is a ball of dimension `d` if and only if the Demazure product of the word is larger than `w`. -/
theorem isCombinatorialBall_iff (hS : S.card = cs.length w + d + 1)
    (hw : cs.BruhatLE w (cs.demazureProd (subword q S))) :
    (subwordComplex cs q S w).IsCombinatorialBall d ↔ cs.demazureProd (subword q S) ≠ w :=
  ⟨fun h hne => not_isCombinatorialBall (isCombinatorialSphere_subwordComplex hS hne) h,
    isCombinatorialBall_subwordComplex hS hw⟩

/-- **The polyhedron of a subword complex** is homeomorphic to a sphere if the Demazure product of
the word is `w`. -/
theorem nonempty_homeomorph_sphere (hS : S.card = cs.length w + d + 1)
    (hw : cs.demazureProd (subword q S) = w) :
    Nonempty (Nerve.Poly (subwordComplex cs q S w) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  (isCombinatorialSphere_subwordComplex hS hw).nonempty_homeomorph_sphere
    (A := (⊤ : AbstractSimplicialComplex ι)) (PreAbstractSimplicialComplex.le_top _)

/-- The polyhedron of a subword complex is contractible if the Demazure product of the word is
larger than `w`. -/
theorem contractibleSpace_subwordComplex (hS : S.card = cs.length w + d + 1)
    (hw : cs.BruhatLE w (cs.demazureProd (subword q S)))
    (hne : cs.demazureProd (subword q S) ≠ w) :
    ContractibleSpace (Nerve.Poly (subwordComplex cs q S w)) :=
  (isCombinatorialBall_subwordComplex hS hw hne).contractibleSpace
    (A := (⊤ : AbstractSimplicialComplex ι)) (PreAbstractSimplicialComplex.le_top _)

end TopComb.SubwordComplex
