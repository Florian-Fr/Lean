module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Relation
public import Mathlib.Order.UpperLower.Basic

/-!
# Decomposable families of facets

A pure simplicial complex whose facets have `n` vertices is given by the family `𝓕` of its facets,
a nonempty finite family of sets with `n` elements. For `n = 0` this is the complex `{∅}`. The class
of `k`-decomposable complexes of J. S. Provan and L. J. Billera is described in this language in a
form that is convenient for constructions: a complex is obtained from its deletion `D` and the link
`L` of a shedding face `F` by gluing the facets `G ∪ F`, `G ∈ L`, to `D`. The translation from and
to simplicial complexes is in `TopComb.Shelling.Decomposability`.

* `TopComb.FacetDecomposable k n 𝓕`: the family `𝓕` of sets with `n` elements is `k`-decomposable.
* `TopComb.FacetExtends P 𝓕 𝓖`: the family `𝓖` is obtained from `𝓕` by adding one member at a time
  such that every family that occurs after `𝓕` has the property `P`.
* `TopComb.FacetDecomposable.exists_extends`: a `k`-decomposable family can be built from one of its
  members by adding one member at a time through `k`-decomposable families (Lemma 2.3 of
  arXiv:2609.32721, Lemma 2.8 of arXiv:2508.04555).
* `TopComb.FacetDecomposable.extends_link`, `TopComb.FacetDecomposable.extends_deletion`: extensions
  of the link and of the deletion of a shedding face give extensions of the complex.
* `TopComb.facetDecomposable_powersetCard`: skeleta of simplices are vertex decomposable.
* `TopComb.FacetDecomposable.skeleton`: skeleta of `k`-decomposable complexes are `k`-decomposable
  (Lemma 2.5 of arXiv:2609.32721).

## References

* J. S. Provan, L. J. Billera, *Decompositions of simplicial complexes related to diameters of
  convex polyhedra*, Math. Oper. Res. 5 (1980), 576–594.
* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721.
* A. Ghosal, B. Han, B. Keller, S. Kerr, J. Liu, S. Oh, R. Tang, C. Weng, arXiv:2508.04555.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} [DecidableEq V]

/-! ### Adding one member at a time -/

/-- The family `𝓖` is obtained from `𝓕` by adding one member at a time, and every family that occurs
after `𝓕`, including `𝓖`, has the property `P`. -/
def FacetExtends (P : Finset (Finset V) → Prop) : Finset (Finset V) → Finset (Finset V) → Prop :=
  Relation.ReflTransGen fun X Y => P Y ∧ ∃ s, s ∉ X ∧ Y = insert s X

namespace FacetExtends

variable {P Q : Finset (Finset V) → Prop} {𝓕 𝓖 𝓗 : Finset (Finset V)}

theorem refl (P : Finset (Finset V) → Prop) (𝓕 : Finset (Finset V)) : FacetExtends P 𝓕 𝓕 :=
  Relation.ReflTransGen.refl

theorem trans (h : FacetExtends P 𝓕 𝓖) (h' : FacetExtends P 𝓖 𝓗) : FacetExtends P 𝓕 𝓗 :=
  Relation.ReflTransGen.trans h h'

theorem mono (hPQ : ∀ X, P X → Q X) (h : FacetExtends P 𝓕 𝓖) : FacetExtends Q 𝓕 𝓖 :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨hPQ _ h.1, h.2⟩) _ _ h

theorem subset (h : FacetExtends P 𝓕 𝓖) : 𝓕 ⊆ 𝓖 := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ h ih =>
    obtain ⟨-, s, -, rfl⟩ := h
    exact ih.trans (subset_insert _ _)

/-- The last family has the property `P` if the first family has it. -/
theorem prop (h : FacetExtends P 𝓕 𝓖) (h𝓕 : P 𝓕) : P 𝓖 := by
  cases h with
  | refl => exact h𝓕
  | tail _ h => exact h.1

/-- Adding one member. -/
theorem insert (s : Finset V) (h : P (insert s 𝓕)) : FacetExtends P 𝓕 (insert s 𝓕) := by
  by_cases hs : s ∈ 𝓕
  · rw [insert_eq_of_mem hs]
    exact refl P 𝓕
  · exact .single ⟨h, s, hs, rfl⟩

/-- Extensions under a map of families that respects the insertion of a member. -/
theorem map {W : Type*} [DecidableEq W] {R : Finset (Finset W) → Prop}
    {Φ : Finset (Finset V) → Finset (Finset W)} {φ : Finset V → Finset W}
    (hΦ : ∀ s X, Φ (Insert.insert s X) = Insert.insert (φ s) (Φ X))
    (h : FacetExtends P 𝓕 𝓖) (hR : ∀ X, P X → 𝓕 ⊆ X → X ⊆ 𝓖 → R (Φ X)) :
    FacetExtends R (Φ 𝓕) (Φ 𝓖) := by
  induction h with
  | refl => exact refl R _
  | @tail X Y h1 h2 ih =>
    obtain ⟨hY, s, hs, rfl⟩ := h2
    have h3 : 𝓕 ⊆ X := FacetExtends.subset h1
    refine (ih fun Z hZ h4 h5 => hR Z hZ h4 (h5.trans (subset_insert _ _))).trans ?_
    rw [hΦ]
    exact FacetExtends.insert _ (hΦ s X ▸ hR _ hY (h3.trans (subset_insert _ _)) Subset.rfl)

/-- The members that are added, in the order in which they are added. -/
theorem exists_list (h : FacetExtends P 𝓕 𝓖) : ∃ l : List (Finset V), l.Nodup ∧
    (∀ s, s ∈ l ↔ s ∈ 𝓖 ∧ s ∉ 𝓕) ∧ ∀ l', l' <+: l → l' ≠ [] → P (𝓕 ∪ l'.toFinset) := by
  induction h with
  | refl => exact ⟨[], List.nodup_nil, by simp, fun l' h1 h2 => absurd (List.prefix_nil.1 h1) h2⟩
  | @tail X Y h1 h2 ih =>
    obtain ⟨l, hl1, hl2, hl3⟩ := ih
    obtain ⟨hY, s, hs, rfl⟩ := h2
    have h3 : 𝓕 ⊆ X := FacetExtends.subset h1
    refine ⟨l ++ [s], ?_, fun t => ?_, fun l' h4 h5 => ?_⟩
    · refine List.nodup_append.2 ⟨hl1, List.nodup_singleton s, ?_⟩
      rintro a ha b hb rfl
      exact hs (List.mem_singleton.1 hb ▸ ((hl2 a).1 ha).1)
    · rw [List.mem_append, hl2, List.mem_singleton, mem_insert]
      constructor
      · rintro (h | rfl)
        exacts [⟨.inr h.1, h.2⟩, ⟨.inl rfl, fun h => hs (h3 h)⟩]
      · rintro ⟨rfl | h, h'⟩
        exacts [.inr rfl, .inl ⟨h, h'⟩]
    · rcases List.prefix_concat_iff.1 h4 with rfl | h6
      · convert hY using 1
        ext t
        simp only [mem_union, List.mem_toFinset, List.mem_append, hl2,
          List.mem_singleton, mem_insert]
        have := @h3 t
        tauto
      · exact hl3 l' h6 h5

/-- A list of members gives an extension. -/
theorem of_list {l : List (Finset V)} (hP : ∀ l', l' <+: l → l' ≠ [] → P (𝓕 ∪ l'.toFinset)) :
    FacetExtends P 𝓕 (𝓕 ∪ l.toFinset) := by
  induction l using List.reverseRecOn with
  | nil => simpa using refl P 𝓕
  | append_singleton l s ih =>
    refine (ih fun l' h => hP l' (h.trans (List.prefix_append _ _))).trans ?_
    have h : 𝓕 ∪ (l ++ [s]).toFinset = Insert.insert s (𝓕 ∪ l.toFinset) := by
      ext t
      simp only [mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton, mem_insert]
      tauto
    rw [h]
    exact FacetExtends.insert s (h ▸ hP _ List.prefix_rfl (by simp))

end FacetExtends

/-! ### Decomposable families -/

/-- **Decomposable families of facets.** The family `𝓕` of sets with `n` elements, the facets of a
pure complex, is `k`-decomposable if it has only one member, or if it is obtained as follows: `D` is
a `k`-decomposable family of sets with `n` elements that do not contain the nonempty set `F`, where
`#F ≤ k + 1`; `L` is a `k`-decomposable family of sets with `n - #F` elements that are disjoint from
`F`; for `G ∈ L` and `f ∈ F` the set `G ∪ (F \ {f})` lies in a member of `D`; and `𝓕` consists of
the members of `D` and the sets `G ∪ F` for `G ∈ L`. So `F` is a shedding face of the complex, `D`
its deletion and `L` its link, compare Definition 2.1 and Lemma 2.2 of arXiv:2609.32721. -/
inductive FacetDecomposable (k : ℕ) : ℕ → Finset (Finset V) → Prop
  /-- A simplex. -/
  | single (s : Finset V) : FacetDecomposable k #s {s}
  /-- The recursive step. -/
  | glue {n m : ℕ} {D L : Finset (Finset V)} {F : Finset V} (hF : F.Nonempty) (hFk : #F ≤ k + 1)
      (hmn : m + #F = n) (hD : FacetDecomposable k n D) (hL : FacetDecomposable k m L)
      (hFD : ∀ H ∈ D, ¬ F ⊆ H) (hFL : ∀ G ∈ L, Disjoint G F)
      (hbd : ∀ G ∈ L, ∀ f ∈ F, ∃ H ∈ D, G ∪ F.erase f ⊆ H) :
      FacetDecomposable k n (D ∪ L.image (· ∪ F))

namespace FacetDecomposable

variable {k k' m n : ℕ} {𝓕 D D' L L' : Finset (Finset V)} {F s : Finset V}

theorem of_card (hs : #s = n) : FacetDecomposable k n {s} := hs ▸ .single s

theorem card_eq (h : FacetDecomposable k n 𝓕) : ∀ H ∈ 𝓕, #H = n := by
  induction h with
  | single s => simp
  | glue _ _ hmn _ _ _ hFL _ ih₁ ih₂ =>
    intro H hH
    rcases mem_union.1 hH with hH | hH
    · exact ih₁ H hH
    · obtain ⟨G, hG, rfl⟩ := mem_image.1 hH
      rw [card_union_of_disjoint (hFL G hG), ih₂ G hG, hmn]

theorem nonempty (h : FacetDecomposable k n 𝓕) : 𝓕.Nonempty := by
  induction h with
  | single s => exact singleton_nonempty s
  | glue _ _ _ _ _ _ _ _ ih₁ _ => exact ih₁.mono subset_union_left

theorem mono (h : FacetDecomposable k n 𝓕) (hk : k ≤ k') : FacetDecomposable k' n 𝓕 := by
  induction h with
  | single s => exact .single s
  | glue hF hFk hmn _ _ hFD hFL hbd ih₁ ih₂ =>
    exact .glue hF (hFk.trans (by omega)) hmn ih₁ ih₂ hFD hFL hbd

theorem eq_singleton_empty (h : FacetDecomposable k 0 𝓕) : 𝓕 = {∅} := by
  refine Subset.antisymm (fun s hs => ?_) (singleton_subset_iff.2 ?_)
  · exact mem_singleton.2 (card_eq_zero.1 (h.card_eq s hs))
  · obtain ⟨s, hs⟩ := h.nonempty
    rwa [← card_eq_zero.1 (h.card_eq s hs)]

/-- If the family `L'` is extended to `L` through `k`-decomposable families, then the same holds
after gluing the shedding face `F`. -/
theorem extends_link (hF : F.Nonempty) (hFk : #F ≤ k + 1) (hmn : m + #F = n)
    (hD : FacetDecomposable k n D) (hL : FacetExtends (FacetDecomposable k m) L' L)
    (hFD : ∀ H ∈ D, ¬ F ⊆ H) (hFL : ∀ G ∈ L, Disjoint G F)
    (hbd : ∀ G ∈ L, ∀ f ∈ F, ∃ H ∈ D, G ∪ F.erase f ⊆ H) :
    FacetExtends (FacetDecomposable k n) (D ∪ L'.image (· ∪ F)) (D ∪ L.image (· ∪ F)) := by
  refine hL.map (Φ := fun X => D ∪ X.image (· ∪ F)) (φ := (· ∪ F)) (fun s X => ?_)
    fun X hX _ hXL => .glue hF hFk hmn hD hX hFD (fun G hG => hFL G (hXL hG))
      fun G hG => hbd G (hXL hG)
  rw [image_insert, union_insert]

/-- If the family `D` is extended to `D'` through `k`-decomposable families whose members do not
contain the shedding face `F`, then the same holds after gluing the shedding face `F`. -/
theorem extends_deletion (hF : F.Nonempty) (hFk : #F ≤ k + 1) (hmn : m + #F = n)
    (hD : FacetExtends (FacetDecomposable k n) D D') (hL : FacetDecomposable k m L)
    (hFD : ∀ H ∈ D', ¬ F ⊆ H) (hFL : ∀ G ∈ L, Disjoint G F)
    (hbd : ∀ G ∈ L, ∀ f ∈ F, ∃ H ∈ D, G ∪ F.erase f ⊆ H) :
    FacetExtends (FacetDecomposable k n) (D ∪ L.image (· ∪ F)) (D' ∪ L.image (· ∪ F)) := by
  refine hD.map (Φ := fun X => X ∪ L.image (· ∪ F)) (φ := id) (fun s X => insert_union _ _ _)
    fun X hX hDX hXD => .glue hF hFk hmn hX hL (fun H hH => hFD H (hXD hH)) hFL fun G hG f hf => ?_
  obtain ⟨H, hH, h⟩ := hbd G hG f hf
  exact ⟨H, hDX hH, h⟩

/-- **Orderings of the facets** (Lemma 2.3 of arXiv:2609.32721). A `k`-decomposable family can be
built from one of its members by adding one member at a time through `k`-decomposable families. -/
theorem exists_extends (h : FacetDecomposable k n 𝓕) :
    ∃ s ∈ 𝓕, FacetExtends (FacetDecomposable k n) {s} 𝓕 := by
  induction h with
  | single s => exact ⟨s, mem_singleton_self s, .refl _ _⟩
  | @glue n m D L F hF hFk hmn hD hL hFD hFL hbd ih₁ ih₂ =>
    obtain ⟨s, hs, hsD⟩ := ih₁
    obtain ⟨t, ht, htL⟩ := ih₂
    refine ⟨s, mem_union_left _ hs, hsD.trans ?_⟩
    refine FacetExtends.trans ?_ (extends_link hF hFk hmn hD htL hFD hFL hbd)
    have h1 : D ∪ ({t} : Finset (Finset V)).image (· ∪ F) = insert (t ∪ F) D := by
      rw [image_singleton, union_comm, insert_eq]
    rw [h1]
    refine FacetExtends.insert _ (h1 ▸ .glue hF hFk hmn hD (of_card (hL.card_eq t ht)) hFD ?_ ?_)
    · exact fun G hG => mem_singleton.1 hG ▸ hFL t ht
    · exact fun G hG => mem_singleton.1 hG ▸ hbd t ht

/-- Gluing the shedding face `F` with link `L` to `D`, one facet at a time. -/
theorem extends_glue (hF : F.Nonempty) (hFk : #F ≤ k + 1) (hmn : m + #F = n)
    (hD : FacetDecomposable k n D) (hL : FacetDecomposable k m L)
    (hFD : ∀ H ∈ D, ¬ F ⊆ H) (hFL : ∀ G ∈ L, Disjoint G F)
    (hbd : ∀ G ∈ L, ∀ f ∈ F, ∃ H ∈ D, G ∪ F.erase f ⊆ H) :
    FacetExtends (FacetDecomposable k n) D (D ∪ L.image (· ∪ F)) := by
  obtain ⟨t, ht, htL⟩ := hL.exists_extends
  refine FacetExtends.trans ?_ (extends_link hF hFk hmn hD htL hFD hFL hbd)
  have h1 : D ∪ ({t} : Finset (Finset V)).image (· ∪ F) = insert (t ∪ F) D := by
    rw [image_singleton, union_comm, insert_eq]
  rw [h1]
  refine FacetExtends.insert _ (h1 ▸ .glue hF hFk hmn hD (of_card (hL.card_eq t ht)) hFD ?_ ?_)
  · exact fun G hG => mem_singleton.1 hG ▸ hFL t ht
  · exact fun G hG => mem_singleton.1 hG ▸ hbd t ht

end FacetDecomposable

/-! ### Skeleta of simplices -/

/-- **Skeleta of simplices are vertex decomposable** (J. S. Provan and L. J. Billera). -/
theorem facetDecomposable_powersetCard {k n : ℕ} {U : Finset V} (hn : n ≤ #U) :
    FacetDecomposable k n (U.powersetCard n) := by
  induction U using Finset.induction_on generalizing n with
  | empty =>
    obtain rfl : n = 0 := by simpa using hn
    simpa using FacetDecomposable.single (k := k) (∅ : Finset V)
  | insert x U hx ih =>
    rw [card_insert_of_notMem hx] at hn
    rcases n with _ | n
    · simpa using FacetDecomposable.single (k := k) (∅ : Finset V)
    rcases (Nat.lt_or_ge n #U) with h | h
    · rw [powersetCard_succ_insert hx]
      have h1 : (powersetCard n U).image (insert x) = (powersetCard n U).image (· ∪ {x}) :=
        image_congr fun s _ => by rw [union_comm]; rfl
      rw [h1]
      refine .glue (singleton_nonempty x) (by simp) (by simp) (ih h) (ih (by omega)) ?_ ?_ ?_
      · intro H hH hxH
        exact hx ((mem_powersetCard.1 hH).1 (singleton_subset_iff.1 hxH))
      · intro G hG
        exact disjoint_singleton_right.2 fun h' => hx ((mem_powersetCard.1 hG).1 h')
      · intro G hG f hf
        obtain ⟨h2, h3⟩ := mem_powersetCard.1 hG
        obtain ⟨H, h4, h5, h6⟩ := exists_subsuperset_card_eq h2 (n := n + 1) (by omega) h
        refine ⟨H, mem_powersetCard.2 ⟨h5, h6⟩, ?_⟩
        rw [mem_singleton.1 hf]
        simpa using h4
    · obtain rfl : n = #U := by omega
      have h1 : #(insert x U) = #U + 1 := card_insert_of_notMem hx
      rw [← h1, powersetCard_self]
      exact .single _

/-! ### Skeleta -/

/-- The sets with `t` elements that lie in a member of `𝓕`: the facets of the skeleton. -/
def facetSkeleton (t : ℕ) (𝓕 : Finset (Finset V)) : Finset (Finset V) :=
  𝓕.biUnion (powersetCard t)

theorem mem_facetSkeleton {t : ℕ} {𝓕 : Finset (Finset V)} {s : Finset V} :
    s ∈ facetSkeleton t 𝓕 ↔ (∃ H ∈ 𝓕, s ⊆ H) ∧ #s = t := by
  simp only [facetSkeleton, mem_biUnion, mem_powersetCard]
  constructor
  · rintro ⟨H, h1, h2, h3⟩
    exact ⟨⟨H, h1, h2⟩, h3⟩
  · rintro ⟨⟨H, h1, h2⟩, h3⟩
    exact ⟨H, h1, h2, h3⟩

/-- **Skeleta of `k`-decomposable complexes are `k`-decomposable** (Lemma 2.5 of
arXiv:2609.32721). -/
theorem FacetDecomposable.skeleton {k n t : ℕ} {𝓕 : Finset (Finset V)}
    (h : FacetDecomposable k n 𝓕) (ht : t ≤ n) : FacetDecomposable k t (facetSkeleton t 𝓕) := by
  induction h generalizing t with
  | single s => simpa [facetSkeleton] using facetDecomposable_powersetCard ht
  | @glue n m D L F hF hFk hmn hD hL hFD hFL hbd ih₁ ih₂ =>
    have key : ∀ s, (∃ G ∈ L, s ⊆ G ∪ F) → ¬ F ⊆ s → ∃ H ∈ D, s ⊆ H := by
      rintro s ⟨G, hG, hs⟩ hFs
      obtain ⟨f, hf, hfs⟩ := not_subset.1 hFs
      obtain ⟨H, hH, h⟩ := hbd G hG f hf
      refine ⟨H, hH, fun x hx => h ?_⟩
      rcases mem_union.1 (hs hx) with h1 | h1
      · exact mem_union_left _ h1
      · exact mem_union_right _ (mem_erase.2 ⟨fun h2 => hfs (h2 ▸ hx), h1⟩)
    rcases Nat.lt_or_ge t #F with h | h
    · have h1 : facetSkeleton t (D ∪ L.image (· ∪ F)) = facetSkeleton t D := by
        ext s
        simp only [mem_facetSkeleton]
        refine and_congr_left fun hs => ⟨?_, fun ⟨H, h1, h2⟩ => ⟨H, mem_union_left _ h1, h2⟩⟩
        rintro ⟨H, h1, h2⟩
        rcases mem_union.1 h1 with h1 | h1
        · exact ⟨H, h1, h2⟩
        · obtain ⟨G, hG, rfl⟩ := mem_image.1 h1
          exact key s ⟨G, hG, h2⟩ fun h3 => by have := card_le_card h3; omega
      rw [h1]
      exact ih₁ ht
    · have h1 : facetSkeleton t (D ∪ L.image (· ∪ F)) =
          facetSkeleton t D ∪ (facetSkeleton (t - #F) L).image (· ∪ F) := by
        ext s
        simp only [mem_facetSkeleton, mem_union, mem_image]
        constructor
        · rintro ⟨⟨H, h1, h2⟩, h3⟩
          rcases h1 with h1 | ⟨G, hG, rfl⟩
          · exact .inl ⟨⟨H, h1, h2⟩, h3⟩
          · by_cases hFs : F ⊆ s
            · refine .inr ⟨s \ F, ⟨⟨G, hG, ?_⟩, ?_⟩, sdiff_union_of_subset hFs⟩
              · intro x hx
                obtain ⟨h4, h5⟩ := mem_sdiff.1 hx
                exact (mem_union.1 (h2 h4)).resolve_right h5
              · rw [card_sdiff_of_subset hFs, h3]
            · exact .inl ⟨key s ⟨G, hG, h2⟩ hFs, h3⟩
        · rintro (⟨⟨H, h1, h2⟩, h3⟩ | ⟨T, ⟨⟨G, hG, h2⟩, h3⟩, rfl⟩)
          · exact ⟨⟨H, .inl h1, h2⟩, h3⟩
          · refine ⟨⟨_, .inr ⟨G, hG, rfl⟩, union_subset_union_left h2⟩, ?_⟩
            rw [card_union_of_disjoint ((hFL G hG).mono_left h2), h3]
            omega
      rw [h1]
      refine .glue hF hFk (by omega) (ih₁ ht) (ih₂ (by omega)) ?_ ?_ ?_
      · intro H hH hFH
        obtain ⟨⟨H', h2, h3⟩, -⟩ := mem_facetSkeleton.1 hH
        exact hFD H' h2 (hFH.trans h3)
      · intro T hT
        obtain ⟨⟨G, hG, h2⟩, -⟩ := mem_facetSkeleton.1 hT
        exact (hFL G hG).mono_left h2
      · intro T hT f hf
        obtain ⟨⟨G, hG, h2⟩, h3⟩ := mem_facetSkeleton.1 hT
        obtain ⟨H, hH, h4⟩ := hbd G hG f hf
        have h5 : T ∪ F.erase f ⊆ H := (union_subset_union_left h2).trans h4
        have h6 : #(T ∪ F.erase f) ≤ t := by
          refine (card_union_le _ _).trans ?_
          rw [h3, card_erase_of_mem hf]
          omega
        obtain ⟨S, h7, h8, h9⟩ := exists_subsuperset_card_eq h5 h6 (hD.card_eq H hH ▸ ht)
        exact ⟨S, mem_facetSkeleton.2 ⟨⟨H, hH, h8⟩, h9⟩, h7⟩

end TopComb
