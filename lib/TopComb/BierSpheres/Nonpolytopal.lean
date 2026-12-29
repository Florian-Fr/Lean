module

public import TopComb.BierSpheres.SignPatterns
public import TopComb.BierSpheres.Starshaped
public import TopComb.ShellabilityObstructions.Basic

/-!
# An explicit nonpolytopal Bier sphere

Let `R` be a set with `m` elements and `2 ≤ r ≤ m - 2`. The complex `K_{m,r}`
(`TopComb.Bier.universalComplex`) has a vertex for each element of `R` and a vertex `y_T` for each
subset `T` of `R` with `r` elements. A set is a face if it contains at most `r` elements of `R` and
if it does not contain `T ∪ {y_T}` for any `T`. For each family `H` of subsets with `r` elements,
the Bier sphere of `K_{m,r}` has a face whose link is the Bier sphere of the complex `K_H` of the
sets with fewer than `r` elements and the members of `H`. If the Bier sphere of `K_{m,r}` is
polytopal, all these links are supported by vectors in `ℝ ^ m`, and their number `2 ^ C(m, r)` is
bounded by a number of sign patterns. For `m = 17` and `r = 8` this is a contradiction.

## Main results

* `TopComb.Bier.link_universalComplex`: **the links of the faces.**
* `TopComb.Bier.not_isPolytopal_universalComplex`: **the Bier sphere of `K_{17,8}` is not
  polytopal**, with `TopComb.Bier.dimension_universalComplex` and
  `TopComb.Bier.ncard_vertices_universalComplex` for its dimension 24325 and its 48654 vertices.
* `TopComb.Bier.link_bierPre_compl`: links and induced subcomplexes.

Infinite families are in `TopComb.BierSpheres.InfiniteFamilies`.

## References

* A. Ferents, I. Limonchenko, *An explicit example of a nonpolytopal Bier sphere*,
  arXiv:2612.02875.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Springer, 2003, Section 5.6.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb

/-- If the link of `F` in `K` is isomorphic to `L`, then vectors for `K` give vectors for `L`. -/
theorem HasConicSupport.of_link_eq {V W : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W} {n : ℕ}
    (h : HasConicSupport K n) {F : Finset V} (hF : F ∈ K) (e : W ↪ V) (hL : link K F = L.map e) :
    HasConicSupport L (n - F.card) := by
  have key : ∀ σ ∈ L, Disjoint (σ.map e) F ∧ F ∪ σ.map e ∈ K := fun σ hσ => by
    have : σ.image e ∈ link K F := hL ▸ ⟨σ, hσ, rfl⟩
    rw [map_eq_image, union_comm]
    exact ⟨(mem_link_nonempty.mp this).2.1, (mem_link_nonempty.mp this).2.2⟩
  refine h.of_union_mem (.inr hF) e (fun σ hσ => (key σ hσ).2) fun i hi => ?_
  exact disjoint_left.mp (key _ hi).1 (by simp)

namespace Bier

/-! ### Dimension and vertices -/

section Basic

variable {α : Type*} [Fintype α] [DecidableEq α] {K : Set (Finset α)}

theorem empty_mem_bierComplex (hemp : ∅ ∈ K) (hu : univ ∉ K) : ∅ ∈ bierComplex K := by
  have h₁ : (∅ : Finset (α ⊕ α)).toLeft = ∅ := by ext; simp
  have h₂ : (∅ : Finset (α ⊕ α)).toRight = ∅ := by ext; simp
  refine ⟨by rwa [h₁], ?_, by rw [h₁]; exact disjoint_empty_left _⟩
  rwa [mem_alexanderDual, h₂, compl_empty]

/-- The Bier sphere on a set with `d + 2` elements has dimension `d`. -/
theorem dimension_bierPre (hK : IsLowerSet K) (hemp : ∅ ∈ K) (hu : univ ∉ K) {d : ℕ}
    (hd : Fintype.card α = d + 2) : dimension (bierPre K hK) = d := by
  refine ShellabilityObstructions.dimension_eq_iff.mpr ⟨fun σ hσ => ?_, ?_⟩
  · obtain ⟨τ, hτ, hsub⟩ := exists_maximal_bierComplex_superset hσ.2
    have := card_of_maximal_bierComplex hτ
    have := card_le_card hsub
    omega
  · obtain ⟨τ, hτ, -⟩ := exists_maximal_bierComplex_superset (K := K) (s := ∅)
      (empty_mem_bierComplex hemp hu)
    have := card_of_maximal_bierComplex hτ
    exact ⟨τ, ⟨card_pos.mp (by omega), hτ.1⟩, by omega⟩

/-- If the Bier sphere is polytopal, there are vectors in dimension `|α|` that support it. -/
theorem hasConicSupport_of_isPolytopal (hK : IsLowerSet K) (hα : 1 ≤ Fintype.card α)
    (h : IsPolytopal (bierPre K hK)) : HasConicSupport (bierPre K hK) (Fintype.card α) := by
  have := h.hasConicSupport (n := Fintype.card α - 1) fun σ hσ => by
    obtain ⟨τ, hτ, hsub⟩ := exists_maximal_bierComplex_superset hσ.2
    have := card_of_maximal_bierComplex hτ
    have := card_le_card hsub
    omega
  rwa [Nat.sub_add_cancel hα] at this

end Basic

/-! ### Links and induced subcomplexes -/

section Comap

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- The complex of the sets whose images under `e` are faces of `K`, that is, the induced subcomplex
on the image of `e`. -/
def comapComplex (e : β ↪ α) (K : Set (Finset α)) : Set (Finset β) := {S | S.map e ∈ K}

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem isLowerSet_comapComplex (e : β ↪ α) {K : Set (Finset α)} (hK : IsLowerSet K) :
    IsLowerSet (comapComplex e K) := fun _ _ h hS => hK (map_subset_map.mpr h) hS

/-- The face of the Bier sphere that consists of the primed copies of the elements that are not in
the image of `e`. -/
def complFace (e : β ↪ α) : Finset (α ⊕ α) := (univ.map e)ᶜ.map .inr

omit [DecidableEq β] in
theorem complFace_mem (e : β ↪ α) {K : Set (Finset α)} (hK : IsLowerSet K) (hemp : ∅ ∈ K)
    (hW : univ.map e ∉ K) (hne : univ.map e ≠ univ) : complFace e ∈ bierPre K hK := by
  have h₁ : (complFace e).toLeft = ∅ := by ext; simp [complFace]
  have h₂ : (complFace e).toRight = (univ.map e)ᶜ := by ext; simp [complFace]
  refine mem_bierPre.mpr ⟨?_, by rwa [h₁], by rwa [h₂, compl_compl], by simp [h₁]⟩
  rw [complFace, map_nonempty, nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
  exact hne

/-- **Lemma 2.5 of arXiv:2612.02875** (A. Ferents and I. Limonchenko). Let `W` be the image of the
embedding `e`. The link of `(Wᶜ)'` in the Bier sphere of `K` is the Bier sphere of the induced
subcomplex of `K` on `W`. If `W ∉ K`, then `(Wᶜ)'` is a face. If `W ∈ K`, neither side has faces. -/
theorem link_bierPre_compl (e : β ↪ α) {K : Set (Finset α)} (hK : IsLowerSet K) :
    link (bierPre K hK) (complFace e) =
      (bierPre (comapComplex e K) (isLowerSet_comapComplex e hK)).map (Sum.map e e) := by
  -- the complement of the union of a set of primed vertices with the face
  have hcompl : ∀ S : Finset β, (S.map e ∪ (univ.map e)ᶜ)ᶜ = Sᶜ.map e := fun S => by
    ext x
    simp only [mem_compl, mem_union, mem_map, mem_univ, true_and, not_or, not_not]
    constructor
    · rintro ⟨h, y, rfl⟩
      exact ⟨y, fun hy => h ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun ⟨z, hz, h⟩ => hy (e.injective h ▸ hz), y, rfl⟩
  have key : ∀ S S' : Finset β, S.Nonempty ∨ S'.Nonempty →
      ((S.map e).disjSum (S'.map e) ∪ complFace e ∈ bierPre K hK ↔
        S.disjSum S' ∈ bierPre (comapComplex e K) (isLowerSet_comapComplex e hK)) := by
    intro S S' hne
    have h₁ : ((S.map e).disjSum (S'.map e) ∪ complFace e).toLeft = S.map e := by
      ext; simp [complFace]
    have h₂ : ((S.map e).disjSum (S'.map e) ∪ complFace e).toRight =
        S'.map e ∪ (univ.map e)ᶜ := by
      ext; simp [complFace]
    rw [mem_bierPre, mem_bierPre, h₁, h₂, hcompl, toLeft_disjSum, toRight_disjSum]
    refine and_congr (iff_of_true ?_ ?_) (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    · refine Nonempty.mono subset_union_left ?_
      rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨.inl (e x), by simp [hx]⟩
      · exact ⟨.inr (e x), by simp [hx]⟩
    · rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨.inl x, by simp [hx]⟩
      · exact ⟨.inr x, by simp [hx]⟩
    · rw [disjoint_union_right, disjoint_map, and_iff_left]
      exact disjoint_compl_right.mono_left (map_subset_map.mpr (subset_univ S))
  have himg : ∀ S S' : Finset β, (S.disjSum S').image (Sum.map e e) =
      (S.map e).disjSum (S'.map e) := fun S S' => by
    ext (x | x) <;> simp
  refine SetLike.ext fun ρ => ⟨?_, ?_⟩
  · intro hlink
    obtain ⟨hne, hdis, hρ⟩ := mem_link_nonempty.mp hlink
    -- all elements of `ρ` come from `W`
    have hr : ∀ x, .inr x ∈ ρ → ∃ y, e y = x := fun x hx => by
      by_contra h
      exact disjoint_left.mp hdis hx (by simpa [complFace] using fun y hy => h ⟨y, hy⟩)
    have hl : ∀ x, .inl x ∈ ρ → ∃ y, e y = x := fun x hx => by
      by_contra h
      refine disjoint_left.mp hρ.2.2.2 (mem_toLeft.mpr (mem_union_left _ hx))
        (mem_toRight.mpr (mem_union_right _ ?_))
      simpa [complFace] using fun y hy => h ⟨y, hy⟩
    let S : Finset β := univ.filter fun y => .inl (e y) ∈ ρ
    let S' : Finset β := univ.filter fun y => .inr (e y) ∈ ρ
    have he : (S.map e).disjSum (S'.map e) = ρ := by
      ext (x | x)
      · simp only [inl_mem_disjSum, mem_map, S, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun hx => by
          obtain ⟨y, rfl⟩ := hl x hx
          exact ⟨y, hx, rfl⟩⟩
      · simp only [inr_mem_disjSum, mem_map, S', mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun hx => by
          obtain ⟨y, rfl⟩ := hr x hx
          exact ⟨y, hx, rfl⟩⟩
    refine ⟨S.disjSum S', (key S S' ?_).mp (he ▸ hρ), (himg S S').trans he⟩
    rw [← he] at hne
    by_contra h
    rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at h
    simp [h.1, h.2] at hne
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨S, S', rfl⟩ : ∃ S S', σ = S.disjSum S' :=
      ⟨σ.toLeft, σ.toRight, toLeft_disjSum_toRight.symm⟩
    have hne : S.Nonempty ∨ S'.Nonempty := by
      by_contra h
      rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at h
      simpa [h.1, h.2] using hσ.1
    have he : (fun s => s.image (Sum.map e e)) (S.disjSum S') =
      (S.map e).disjSum (S'.map e) := himg S S'
    rw [he]
    refine mem_link_nonempty.mpr ⟨he ▸ hσ.1.image _, ?_, (key S S' hne).mpr hσ⟩
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx'
    obtain ⟨z, -, hz⟩ := mem_map.mp (inr_mem_disjSum.mp hx)
    exact mem_compl.mp hy (mem_map.mpr ⟨z, mem_univ z, hz⟩)

end Comap

/-! ### The complexes `K_{m,r}` -/

section Universal

variable {R : Type*} [Fintype R] [DecidableEq R] {r : ℕ}

variable (R r) in
/-- The complex `K_{m,r}`, where `m` is the number of the elements of `R`. The vertices are the
elements of `R` and one element `y_T` for each subset `T` of `R` with `r` elements. The faces are
the sets that contain at most `r` elements of `R` and contain `T ∪ {y_T}` for no `T`. -/
def universalComplex : Set (Finset (R ⊕ Level R r)) :=
  {X | X.toLeft.card ≤ r ∧ ∀ T : Level R r, .inr T ∈ X → ¬ T.1 ⊆ X.toLeft}

omit [Fintype R] [DecidableEq R] in
theorem isLowerSet_universalComplex : IsLowerSet (universalComplex R r) := fun _ _ h hX =>
  ⟨(card_le_card (toLeft_subset_toLeft h)).trans hX.1, fun T hT hsub =>
    hX.2 T (h hT) (hsub.trans (toLeft_subset_toLeft h))⟩

omit [Fintype R] [DecidableEq R] in
theorem empty_mem_universalComplex : ∅ ∈ universalComplex R r := by
  refine ⟨?_, by simp⟩
  rw [show (∅ : Finset (R ⊕ Level R r)).toLeft = ∅ by ext; simp, card_empty]
  exact Nat.zero_le r

omit [DecidableEq R] in
theorem univ_notMem_universalComplex (hr : r < Fintype.card R) :
    univ ∉ universalComplex R r := fun h => by
  have := h.1
  rw [show (univ : Finset (R ⊕ Level R r)).toLeft = univ by ext; simp, card_univ] at this
  omega

variable (R r) in
/-- The Bier sphere of `K_{m,r}`. -/
abbrev universalSphere : PreAbstractSimplicialComplex ((R ⊕ Level R r) ⊕ (R ⊕ Level R r)) :=
  bierPre (universalComplex R r) isLowerSet_universalComplex

/-- The face `F_H` that consists of the vertices `y_T'` for `T ∈ H` and `y_T` for `T ∉ H`. -/
def familyFace (H : Finset (Level R r)) : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r)) :=
  ((∅ : Finset R).disjSum Hᶜ).disjSum ((∅ : Finset R).disjSum H)

theorem card_familyFace (H : Finset (Level R r)) :
    (familyFace H).card = (Fintype.card R).choose r := by
  rw [familyFace, card_disjSum, card_disjSum, card_disjSum, card_empty, zero_add, zero_add,
    card_compl_add_card]
  exact Fintype.card_finset_len r

/-- A set `S ⊆ R` together with the vertices `y_T` for `T ∉ H` is a face of `K_{m,r}` if and only if
`S` is a face of `K_H`. -/
theorem disjSum_mem_universalComplex_iff {H : Finset (Level R r)} {S : Finset R} :
    S.disjSum Hᶜ ∈ universalComplex R r ↔ S ∈ levelComplex H := by
  change (S.disjSum Hᶜ).toLeft.card ≤ r ∧ _ ↔ _
  simp only [toLeft_disjSum, inr_mem_disjSum, mem_compl]
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases h₁.lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, by_contra fun h' => h₂ ⟨S, h⟩ h' Subset.rfl⟩
  · rintro (h | ⟨h, hH⟩)
    · exact ⟨h.le, fun T _ hsub => absurd (card_le_card hsub) (by rw [T.2]; omega)⟩
    · refine ⟨h.le, fun T hT hsub => hT ?_⟩
      have := eq_of_subset_of_card_le hsub (by rw [T.2, h])
      rwa [show T = ⟨S, h⟩ from Subtype.ext this]

/-- The faces of the Bier sphere of `K_{m,r}` that contain `F_H`. -/
theorem disjSum_mem_universalSphere_iff {H : Finset (Level R r)} {S S' : Finset R}
    (hne : S.Nonempty ∨ S'.Nonempty) :
    (S.disjSum Hᶜ).disjSum (S'.disjSum H) ∈ universalSphere R r ↔
      S.disjSum S' ∈ levelSphere H := by
  rw [mem_bierPre, mem_bierPre, toLeft_disjSum, toRight_disjSum, toLeft_disjSum, toRight_disjSum,
    show (S'.disjSum H)ᶜ = S'ᶜ.disjSum Hᶜ by ext (x | x) <;> simp,
    disjSum_mem_universalComplex_iff, disjSum_mem_universalComplex_iff]
  refine and_congr (iff_of_true ?_ ?_) (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  · rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨.inl (.inl x), by simp [hx]⟩
    · exact ⟨.inr (.inl x), by simp [hx]⟩
  · rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨.inl x, by simp [hx]⟩
    · exact ⟨.inr x, by simp [hx]⟩
  · constructor
    · exact fun h => disjoint_left.mpr fun x hx hx' => disjoint_left.mp h
        (inl_mem_disjSum.mpr hx) (inl_mem_disjSum.mpr hx')
    · refine fun h => disjoint_left.mpr ?_
      rintro (x | x) hx hx'
      · exact disjoint_left.mp h (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hx')
      · exact mem_compl.mp (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hx')

/-- **Lemma 2.2 of arXiv:2612.02875** (A. Ferents and I. Limonchenko). For every family `H` of
subsets of `R` with `r` elements, the link of the face `F_H` in the Bier sphere of `K_{m,r}` is the
Bier sphere of `K_H`. -/
theorem link_universalComplex (H : Finset (Level R r)) :
    link (universalSphere R r) (familyFace H) = (levelSphere H).map (Sum.map .inl .inl) := by
  have himg : ∀ S S' : Finset R,
      (S.disjSum S').image (Sum.map .inl .inl : R ⊕ R → (R ⊕ Level R r) ⊕ (R ⊕ Level R r)) ∪
        familyFace H = (S.disjSum Hᶜ).disjSum (S'.disjSum H) := fun S S' => by
    ext ((x | x) | (x | x)) <;> simp [familyFace]
  refine SetLike.ext fun ρ => ⟨?_, ?_⟩
  · intro hlink
    obtain ⟨hne, hdis, hρ⟩ := mem_link_nonempty.mp hlink
    have h₁ : ∀ T, .inl (.inr T) ∉ ρ := fun T hT => by
      by_cases hTH : T ∈ H
      · exact disjoint_left.mp hρ.2.2.2 (mem_toLeft.mpr (mem_union_left _ hT))
          (mem_toRight.mpr (mem_union_right _ (by simp [familyFace, hTH])))
      · exact disjoint_left.mp hdis hT (by simp [familyFace, hTH])
    have h₂ : ∀ T, .inr (.inr T) ∉ ρ := fun T hT => by
      by_cases hTH : T ∈ H
      · exact disjoint_left.mp hdis hT (by simp [familyFace, hTH])
      · exact disjoint_left.mp hρ.2.2.2 (mem_toLeft.mpr (mem_union_right _
          (by simp [familyFace, hTH]))) (mem_toRight.mpr (mem_union_left _ hT))
    let S : Finset R := ρ.toLeft.toLeft
    let S' : Finset R := ρ.toRight.toLeft
    have he : (S.disjSum S').image (Sum.map .inl .inl) = ρ := by
      ext ((x | x) | (x | x)) <;> simp [S, S', h₁, h₂]
    refine ⟨S.disjSum S', (disjSum_mem_universalSphere_iff ?_).mp (himg S S' ▸ he.symm ▸ hρ), he⟩
    rw [← he] at hne
    by_contra h
    rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at h
    simp [h.1, h.2] at hne
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨S, S', rfl⟩ : ∃ S S', σ = S.disjSum S' :=
      ⟨σ.toLeft, σ.toRight, toLeft_disjSum_toRight.symm⟩
    have hne : S.Nonempty ∨ S'.Nonempty := by
      by_contra h
      rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at h
      simpa [h.1, h.2] using hσ.1
    refine mem_link_nonempty.mpr ⟨hσ.1.image _, ?_,
      himg S S' ▸ (disjSum_mem_universalSphere_iff hne).mpr hσ⟩
    refine disjoint_left.mpr ?_
    rintro ((x | x) | (x | x)) hx hx' <;> simp [familyFace] at hx hx'

omit [DecidableEq R] in
/-- The number of the vertices of `K_{m,r}`. -/
theorem card_universal : Fintype.card (R ⊕ Level R r) =
    Fintype.card R + (Fintype.card R).choose r := by
  rw [Fintype.card_sum, show Fintype.card (Level R r) = (Fintype.card R).choose r from
    Fintype.card_finset_len r]

/-- Neither `K_{m,r}` nor its Alexander dual has ghost vertices. -/
theorem vertices_universalSphere (hr : 1 ≤ r) (hr' : r + 2 ≤ Fintype.card R) :
    (universalSphere R r).vertices = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  change {x} ∈ universalSphere R r
  refine mem_bierPre.mpr ⟨singleton_nonempty x, ?_, fun h => ?_, ?_⟩
  · have hsub : (({x} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))).toLeft).card ≤ 1 := by
      have := card_toLeft_add_card_toRight
        (u := ({x} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))))
      rw [card_singleton] at this
      omega
    have h₁ := card_toLeft_add_card_toRight
      (u := (({x} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))).toLeft))
    refine ⟨by omega, fun T hT hT' => ?_⟩
    have h₂ := card_le_card hT'
    have h₃ : 0 < (({x} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))).toLeft.toRight).card :=
      card_pos.mpr ⟨T, mem_toRight.mpr hT⟩
    rw [T.2] at h₂
    omega
  · have h₁ := h.1
    have h₂ : (({x} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))).toRightᶜ).toLeft =
        (({x} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))).toRight.toLeft)ᶜ := by
      ext; simp
    have h₃ := card_compl_add_card
      (({x} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))).toRight.toLeft)
    have h₄ := card_toLeft_add_card_toRight
      (u := ({x} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))))
    have h₅ := card_toLeft_add_card_toRight
      (u := (({x} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))).toRight))
    rw [card_singleton] at h₄
    rw [h₂] at h₁
    omega
  · refine disjoint_left.mpr fun y hy hy' => ?_
    rw [mem_toLeft, mem_singleton] at hy
    rw [mem_toRight, mem_singleton, ← hy] at hy'
    exact Sum.inr_ne_inl hy'

/-- If the Bier sphere of `K_{m,r}` is supported by vectors in dimension `m + C(m, r)`, the number
of its vertices without the primed copies, then `2 ^ C(m, r)` is at most a number of sign patterns.
-/
theorem two_pow_choose_le_of_universal (hr : 2 ≤ r) (hr' : r + 2 ≤ Fintype.card R)
    (h : HasConicSupport (universalSphere R r) (Fintype.card (R ⊕ Level R r))) :
    2 ^ (Fintype.card R).choose r ≤ (8 * Fintype.card R *
      (2 * (2 * Fintype.card R).choose (Fintype.card R) +
        2 * (2 * Fintype.card R * Fintype.card R) + 1)) ^
          (2 * Fintype.card R * Fintype.card R) := by
  refine two_pow_choose_le hr hr' fun H => ?_
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  let x : R := Classical.arbitrary R
  have hF : familyFace H ∈ universalSphere R r := by
    have h₁ : ({.inl (.inl x)} : Finset ((R ⊕ Level R r) ⊕ (R ⊕ Level R r))) ∈
        link (universalSphere R r) (familyFace H) := by
      rw [link_universalComplex]
      exact ⟨{.inl x}, mem_vertices_levelSphere hr hr' H (.inl x), by simp⟩
    refine ((universalSphere R r).isRelLowerSet_faces (mem_link_nonempty.mp h₁).2.2).2
      subset_union_right ?_
    rw [← card_pos, card_familyFace]
    exact Nat.choose_pos (by omega)
  have := h.of_link_eq hF ((Function.Embedding.inl).sumMap .inl) (link_universalComplex H)
  rwa [card_familyFace, card_universal, Nat.add_sub_cancel] at this

/-- The Bier sphere of `K_{17,8}` is not supported by vectors in dimension `17 + 24310`. -/
theorem not_hasConicSupport_universalSphere :
    ¬ HasConicSupport (universalSphere (Fin 17) 8) (Fintype.card (Fin 17 ⊕ Level (Fin 17) 8)) := by
  intro h
  have key := two_pow_choose_le_of_universal (by norm_num) (by simp) h
  have h₁ : Nat.choose 17 8 = 24310 := by norm_num [Nat.choose]
  have h₂ : Nat.choose (2 * 17) 17 = 2333606220 := by
    rw [show Nat.choose (2 * 17) 17 = Nat.centralBinom 17 from rfl]
    norm_num [Nat.centralBinom, Nat.choose_eq_factorial_div_factorial, Nat.factorial]
  rw [Fintype.card_fin, h₁, h₂] at key
  have h₃ : ∀ a M N : ℕ, a ≤ 2 ^ 40 → 2 ^ M ≤ a ^ N → M ≤ 40 * N := fun a M N h h' => by
    refine (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).mp (h'.trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left h N
  have h₄ := h₃ _ _ _ (by norm_num) key
  norm_num at h₄

/-- **Theorem 2.3 of arXiv:2612.02875** (A. Ferents and I. Limonchenko). The Bier sphere of the
complex `K_{17,8}` is not polytopal. -/
theorem not_isPolytopal_universalComplex : ¬ IsPolytopal (universalSphere (Fin 17) 8) := fun h =>
  not_hasConicSupport_universalSphere
    (hasConicSupport_of_isPolytopal _ (Fintype.card_pos_iff.mpr ⟨.inl 0⟩) h)

theorem card_universal_seventeen : Fintype.card (Fin 17 ⊕ Level (Fin 17) 8) = 24327 := by
  rw [card_universal, Fintype.card_fin, show Nat.choose 17 8 = 24310 by norm_num [Nat.choose]]

/-- The Bier sphere of `K_{17,8}` is a combinatorial sphere of dimension 24325. -/
theorem isCombinatorialSphere_universalComplex :
    (universalSphere (Fin 17) 8).IsCombinatorialSphere 24325 := by
  have h := isCombinatorialSphere_bierPre (by rw [card_universal_seventeen]; norm_num)
    (universalComplex (Fin 17) 8) isLowerSet_universalComplex empty_mem_universalComplex
    fun h => univ_notMem_universalComplex (R := Fin 17) (r := 8) (by simp) (h ▸ Set.mem_univ _)
  rwa [card_universal_seventeen] at h

/-- The dimension of the Bier sphere of `K_{17,8}`. -/
theorem dimension_universalComplex : dimension (universalSphere (Fin 17) 8) = 24325 :=
  dimension_bierPre _ empty_mem_universalComplex (univ_notMem_universalComplex (by simp))
    card_universal_seventeen

/-- The number of the vertices of the Bier sphere of `K_{17,8}`. -/
theorem ncard_vertices_universalComplex : (universalSphere (Fin 17) 8).vertices.ncard = 48654 := by
  rw [vertices_universalSphere (by norm_num) (by simp), Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, card_universal_seventeen]

/-- The Bier sphere of `K_{17,8}` is starshaped. -/
theorem isStarshaped_universalComplex : IsStarshaped (universalSphere (Fin 17) 8) 24326 := by
  have h := isStarshaped_bierPre isLowerSet_universalComplex empty_mem_universalComplex
    (univ_notMem_universalComplex (R := Fin 17) (r := 8) (by simp))
  rwa [card_universal_seventeen] at h

end Universal

end Bier

end TopComb
