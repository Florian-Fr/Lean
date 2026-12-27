module

public import TopComb.SelectionStructures.LinkCriterion
public import TopComb.CohenMacaulay.Matroid
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Selection structures of matroids and of colors

* `isSelectionStructure_matroidComplex`: let `M` be a matroid of rank at least `d + 1` on the finite
  set `W`. The independent sets with at most `d + 1` elements and the family of all sets of rank at
  least `d + 1` form a `d`-admissible selection structure. This is Example 1 of P. Soberón, *KKM
  theorems and discrete geometry beyond matroids*, arXiv:2606.16832.
* `isSelectionStructure_rainbowComplex`: let every element of `W` have one of `d + 1` colors such
  that all colors occur. The sets with at most one element of each color and the family of the sets
  that contain all colors form a `d`-admissible selection structure. This is Example 2 of
  arXiv:2606.16832, the case of a partition matroid.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.SelectionStructures

variable {W : Type*}

/-- The complex of the independent sets of `M` contained in `U` is the complex of the restriction of
`M` to `U`. -/
theorem inducedComplex_matroidComplex (M : Matroid W) (U : Finset W) :
    inducedComplex (matroidComplex M) U = matroidComplex (M.restrict (U : Set W)) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_inducedComplex, mem_matroidComplex, mem_matroidComplex, Matroid.restrict_indep_iff,
    and_assoc, coe_subset]

variable [Fintype W] [DecidableEq W]

/-- **The selection structure of a matroid** (Example 1 of arXiv:2606.16832). Let `M` be a matroid
of rank at least `d + 1` on the finite set `W`. The `d`-skeleton of the complex of the independent
sets of `M` and the family of all subsets of `W` of rank at least `d + 1` form a `d`-admissible
selection structure. -/
theorem isSelectionStructure_matroidComplex (M : Matroid W) {d : ℕ}
    (hM : ((d + 1 : ℕ) : ℕ∞) ≤ M.eRank) :
    IsSelectionStructure d ((matroidComplex M).skeleton d)
      {U : Finset W | ((d + 1 : ℕ) : ℕ∞) ≤ M.eRk (U : Set W)} := by
  refine isSelectionStructure_of_isLinkConnected ⟨univ, ?_⟩
    (fun U U' hU h => le_trans h (M.eRk_mono (coe_subset.2 hU))) fun U hU => ?_
  · rw [Set.mem_ofPred_eq, coe_univ, M.eRk_univ_eq]
    exact hM
  · have : (M.restrict (U : Set W)).Finite := ⟨U.finite_toSet⟩
    rw [inducedComplex_matroidComplex]
    obtain ⟨B, hB⟩ := (M.restrict (U : Set W)).exists_isBase
    have hBcard : d + 1 ≤ B.toFinite.toFinset.card := by
      have := hB.encard_eq_eRank
      rw [Matroid.eRank_restrict] at this
      rw [Set.mem_ofPred_eq, ← this, B.toFinite.encard_eq_coe_toFinset_card] at hU
      exact_mod_cast hU
    intro σ hσ hσd
    -- the link of an independent set `σ` with at most `d` elements has a face with `d + 1 - |σ|`
    -- elements
    have hCM := isHomotopyCohenMacaulay_matroidComplex (M.restrict (U : Set W)) σ hσ
    have hσi : (M.restrict (U : Set W)).Indep (σ : Set W) := by
      rcases hσ with rfl | hσ
      · simp
      · exact hσ.2
    obtain ⟨B', hB', hσB'⟩ := hσi.exists_isBase_superset
    have hB'card : B'.toFinite.toFinset.card = B.toFinite.toFinset.card := by
      have := hB.encard_eq_encard_of_isBase hB'
      rw [B.toFinite.encard_eq_coe_toFinset_card, B'.toFinite.encard_eq_coe_toFinset_card] at this
      exact_mod_cast this.symm
    have hσs : σ ⊆ B'.toFinite.toFinset := fun x hx => by simpa using hσB' hx
    have hc := card_sdiff_of_subset hσs
    refine (hCM (B'.toFinite.toFinset \ σ) (mem_link_nonempty.2 ⟨card_pos.1 (by omega),
      sdiff_disjoint, ?_⟩)).mono (by omega)
    rw [sdiff_union_of_subset hσs, mem_matroidComplex]
    refine ⟨card_pos.1 (by omega), ?_⟩
    simpa using hB'.indep

/-- The complex of the sets with at most one element of every color, for a coloring `c`. -/
def rainbowComplex {C : Type*} (c : W → C) : PreAbstractSimplicialComplex W where
  faces := {σ | σ.Nonempty ∧ Set.InjOn c σ}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, hσ.2.mono (coe_subset.2 hτσ)⟩⟩

omit [Fintype W] [DecidableEq W] in
theorem mem_rainbowComplex {C : Type*} {c : W → C} {σ : Finset W} :
    σ ∈ rainbowComplex c ↔ σ.Nonempty ∧ Set.InjOn c σ := Iff.rfl

/-- **Colorful choices** (Example 2 of arXiv:2606.16832). Let every element of `W` have one of
`d + 1` colors, and let every color occur. The complex of the sets with at most one element of every
color and the family of the sets that contain at least one element of every color form a
`d`-admissible selection structure. -/
theorem isSelectionStructure_rainbowComplex {d : ℕ} (c : W → Fin (d + 1))
    (hc : Function.Surjective c) :
    IsSelectionStructure d (rainbowComplex c) {U : Finset W | ∀ i, ∃ w ∈ U, c w = i} := by
  let M : Matroid W := (Matroid.freeOn (Set.univ : Set (Fin (d + 1)))).comap c
  have hind : ∀ I : Set W, M.Indep I ↔ Set.InjOn c I := fun I => by
    simp [M, Matroid.comap_indep_iff]
  have hK : (matroidComplex M).skeleton d = rainbowComplex c := by
    refine SetLike.ext fun σ => ?_
    rw [mem_skeleton, mem_matroidComplex, hind, mem_rainbowComplex]
    refine and_iff_left_of_imp fun h => ?_
    rw [← card_image_of_injOn h.2]
    exact (card_le_univ _).trans (by simp)
  have hL : ∀ U : Finset W,
      ((d + 1 : ℕ) : ℕ∞) ≤ M.eRk (U : Set W) ↔ ∀ i, ∃ w ∈ U, c w = i := fun U => by
    rw [Matroid.le_eRk_iff]
    constructor
    · rintro ⟨I, hIU, hI, hcard⟩ i
      have h₁ : (c '' I).encard = (d + 1 : ℕ) := ((hind I).1 hI).encard_image.trans hcard
      have h₂ : c '' I = Set.univ := by
        refine Set.toFinite _ |>.eq_of_subset_of_encard_le (Set.subset_univ _) ?_
        rw [h₁, Set.encard_univ]
        simp
      obtain ⟨w, hw, rfl⟩ := h₂.ge (Set.mem_univ i)
      exact ⟨w, hIU hw, rfl⟩
    · intro h
      choose g hgU hg using h
      have hinj : Function.Injective g := fun i j hij => by rw [← hg i, ← hg j, hij]
      refine ⟨Set.range g, ?_, (hind _).2 ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hgU i
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
        rw [hg, hg] at hij
        rw [hij]
      · rw [← Set.image_univ, hinj.encard_image, Set.encard_univ]
        simp
  have := isSelectionStructure_matroidComplex M (d := d) (by
    rw [← M.eRk_univ_eq, ← coe_univ, hL]
    exact fun i => (hc i).imp fun w hw => ⟨mem_univ w, hw⟩)
  rw [hK] at this
  convert this using 1
  exact Set.ext fun U => (hL U).symm

end TopComb.SelectionStructures
