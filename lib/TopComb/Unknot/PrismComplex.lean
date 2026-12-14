module

public import TopComb.Unknot.Facets
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

@[expose] public section

/-!
# Prismwise collapses over a triangulated base

Zeeman's "collapse prismwise from the top, in order of decreasing dimension of the prisms"
(*Seminar on combinatorial topology*, Ch. IV, proof of Lemma 20).

Let `L` be a finite geometric simplicial complex in `F`. For each face `s` of a set `A` of faces
("active" faces), let `β s ≤ γ s` be affine functions with `β s < γ s` on the open face of `s`.
The **cell** over `s` is the prism `{(y, t) | y ∈ conv s, β s y ≤ t ≤ γ s y}`. Its **kept part**
is its bottom together with its part over the boundary of `s`.

`collapses_prismComplex`: suppose, for a closed set `Y`, that:
* the bottoms lie in `Y`;
* the walls lie in `Y` together with the cells of smaller faces;
* the free parts (over the open face, strictly above the bottom) miss `Y`.

Then `Y ∪ ⋃ cells ↘ Y`.

## Main definitions

* `TopComb.openHull s`: `conv s` minus the hulls of the proper subsets of `s`.
* `TopComb.cell β γ s`, `TopComb.cellKept β γ s`.

## Main results

* `TopComb.isCollapseCell_cell`: cells over affinely independent faces are collapse cells.
* `TopComb.collapses_prismComplex`.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **open face** of a finite set: its hull minus the hulls of its proper subsets. -/
def openHull (s : Finset F) : Set F :=
  convexHull ℝ (s : Set F) \ ⋃ (t : Finset F) (_ : t ⊂ s), convexHull ℝ (t : Set F)

/-- The prism **cell** over `conv s` between `β` and `γ`. -/
def cell (β γ : F →ᵃ[ℝ] ℝ) (s : Finset F) : Set (F × ℝ) :=
  {q | q.1 ∈ convexHull ℝ (s : Set F) ∧ β q.1 ≤ q.2 ∧ q.2 ≤ γ q.1}

/-- Its **kept part**: the bottom and the part over the boundary of `s`. -/
def cellKept (β γ : F →ᵃ[ℝ] ℝ) (s : Finset F) : Set (F × ℝ) :=
  {q | q ∈ cell β γ s ∧ (q.2 = β q.1 ∨ q.1 ∉ openHull s)}

theorem openFace_subset (s : Finset F) : openHull s ⊆ convexHull ℝ (s : Set F) :=
  sdiff_subset

theorem not_mem_openFace_iff {s : Finset F} {y : F} (hy : y ∈ convexHull ℝ (s : Set F)) :
    y ∉ openHull s ↔ ∃ t : Finset F, t ⊂ s ∧ y ∈ convexHull ℝ (t : Set F) := by
  simp only [openHull, mem_sdiff, hy, true_and, not_not, mem_iUnion, exists_prop]

/-! ### An enumeration of a face -/

section Enum

variable {s : Finset F} {k : ℕ} (hk : s.card = k + 1)

/-- An enumeration `Fin (k+1) → F` of `s`. -/
def enum : Fin (k + 1) → F :=
  fun i => (s.equivFin.symm (Fin.cast hk.symm i) : F)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
include hk in
theorem enum_mem (i : Fin (k + 1)) : enum hk i ∈ s :=
  (s.equivFin.symm _).2

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
include hk in
theorem exists_enum_eq {v : F} (hv : v ∈ s) : ∃ i, enum hk i = v :=
  ⟨Fin.cast hk (s.equivFin ⟨v, hv⟩), by simp [enum]⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
include hk in
theorem range_enum : range (enum hk) = s := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact enum_mem hk i
  · intro hy
    exact exists_enum_eq hk hy

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
include hk in
theorem enum_injective : Function.Injective (enum hk) := by
  intro i j h
  have := Subtype.ext h
  simpa using this

include hk in
theorem affineIndependent_enum (hs : AffineIndependent ℝ ((↑) : s → F)) :
    AffineIndependent ℝ (enum hk) := by
  let e : Fin (k + 1) ≃ s := (finCongr hk.symm).trans s.equivFin.symm
  have : enum hk = ((↑) : s → F) ∘ e := by
    funext i
    simp [enum, e, finCongr]
  rw [this]
  exact (affineIndependent_equiv e).2 hs

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
open Classical in
include hk in
/-- The face of the enumeration opposite `i` is spanned by `s.erase (enum i)`. -/
theorem image_enum_erase (i : Fin (k + 1)) :
    enum hk '' ↑(Finset.univ.erase i) = ↑(s.erase (enum hk i)) := by
  ext y
  simp only [Set.mem_image, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
    Set.mem_singleton_iff, true_and]
  constructor
  · rintro ⟨j, hji, rfl⟩
    exact ⟨enum_mem hk j, fun h => hji (enum_injective hk h)⟩
  · rintro ⟨hy, hyi⟩
    obtain ⟨j, rfl⟩ := exists_enum_eq hk hy
    exact ⟨j, fun h => hyi (by rw [h]), rfl⟩

end Enum

/-- **Enumerating a prism cell.** For an affinely independent nonempty `s`, an affinely independent
enumeration `p` of `s` turns `cell β γ s` and `cellKept β γ s` into the geometric prism
`geomPrism p β γ` and its kept part, and carries points of the model simplex with positive
coordinates into the open face of `s`. (The common preparation of `isCollapseCell_cell`,
`exists_prism_image_cell` and `L20Contact.isCellR_cell`.) -/
theorem exists_enum_cell {s : Finset F} (hs : AffineIndependent ℝ ((↑) : s → F))
    (hne : s.Nonempty) (β γ : F →ᵃ[ℝ] ℝ) :
    ∃ (k : ℕ) (p : Fin (k + 1) → F), AffineIndependent ℝ p ∧
      convexHull ℝ (range p) = convexHull ℝ (s : Set F) ∧ geomPrism p β γ = cell β γ s ∧
      geomKept p β γ = cellKept β γ s ∧
      ∀ x ∈ modelSimplex k, (∀ i, 0 < x i) → simplexBaryMap p x ∈ openHull s := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by have := hne.card_pos; omega⟩
  set p := enum hk
  have hp : AffineIndependent ℝ p := affineIndependent_enum hk hs
  have hrange : convexHull ℝ (range p) = convexHull ℝ (s : Set F) := by rw [range_enum hk]
  have hcell : geomPrism p β γ = cell β γ s := by
    ext q
    rw [mem_geomPrism, hrange]
    rfl
  -- open face ↔ positive barycentric coordinates
  have hopen : ∀ x ∈ modelSimplex k, (∀ i, 0 < x i) → simplexBaryMap p x ∈ openHull s := by
    intro x hx hpos
    refine ⟨hrange ▸ (simplexBaryMap_image_modelSimplex p ▸ mem_image_of_mem _ hx), ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro t hts hyt
    -- `t ⊆ s.erase v` for some `v ∈ s \ t`
    obtain ⟨v, hvs, hvt⟩ := Finset.exists_of_ssubset hts
    obtain ⟨i, rfl⟩ := exists_enum_eq hk hvs
    have hsub : (t : Set F) ⊆ ↑(s.erase (p i)) := by
      intro y hy
      exact Finset.mem_erase.2 ⟨fun h => hvt (by have h' : enum hk i = y := h.symm; rw [h']; exact hy), hts.1 hy⟩
    have := convexHull_mono hsub hyt
    rw [← image_enum_erase hk i] at this
    refine not_mem_convexHull_image_of_pos hp hx hpos ?_ this
    intro h
    have hi := Finset.mem_univ i
    rw [← h] at hi
    exact Finset.notMem_erase i _ hi
  have hkept : geomKept p β γ = cellKept β γ s := by
    ext q
    rw [mem_geomKept hp]
    constructor
    · rintro ⟨hq, h | ⟨i, hi⟩⟩
      · exact ⟨hcell ▸ hq, Or.inl h⟩
      · refine ⟨hcell ▸ hq, Or.inr ?_⟩
        rw [not_mem_openFace_iff (hcell ▸ hq).1]
        refine ⟨s.erase (p i), Finset.erase_ssubset (enum_mem hk i), ?_⟩
        rw [← image_enum_erase hk i, convexHull_image_eq]
        obtain ⟨x, ⟨hx, hxi⟩, hxq⟩ := hi
        refine ⟨x, ⟨hx, fun j hj => ?_⟩, hxq⟩
        have hji : j = i := by
          by_contra hji
          exact hj (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
        rw [hji]
        exact hxi
    · rintro ⟨hq, h | h⟩
      · exact ⟨hcell.symm ▸ hq, Or.inl h⟩
      · refine ⟨hcell.symm ▸ hq, Or.inr ?_⟩
        rw [not_mem_openFace_iff hq.1] at h
        obtain ⟨t, hts, hyt⟩ := h
        obtain ⟨v, hvs, hvt⟩ := Finset.exists_of_ssubset hts
        obtain ⟨i, rfl⟩ := exists_enum_eq hk hvs
        have hsub : (t : Set F) ⊆ ↑(s.erase (p i)) := fun y hy =>
          Finset.mem_erase.2 ⟨fun h => hvt (by have h' : enum hk i = y := h.symm; rw [h']; exact hy), hts.1 hy⟩
        have := convexHull_mono hsub hyt
        rw [← image_enum_erase hk i, convexHull_image_eq] at this
        obtain ⟨x, ⟨hx, hxS⟩, hxq⟩ := this
        exact ⟨i, x, ⟨hx, hxS i (Finset.notMem_erase i _)⟩, hxq⟩
  exact ⟨k, p, hp, hrange, hcell, hkept, hopen⟩

/-- **Cells over affinely independent faces are collapse cells.** -/
theorem isCollapseCell_cell [FiniteDimensional ℝ F] {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) (hne : s.Nonempty) {β γ : F →ᵃ[ℝ] ℝ}
    (hle : ∀ y ∈ convexHull ℝ (s : Set F), β y ≤ γ y) (hlt : ∀ y ∈ openHull s, β y < γ y) :
    IsCollapseCell (cell β γ s) (cellKept β γ s) := by
  obtain ⟨k, p, hp, hrange, hcell, hkept, hopen⟩ := exists_enum_cell hs hne β γ
  rw [← hcell, ← hkept]
  refine isCollapseCell_geomPrism hp (fun y hy => hle y (hrange ▸ hy)) ?_
  intro x hx hpos
  exact hlt _ (hopen x hx hpos)

/-- **Prismwise collapse over a triangulated base.** -/
theorem collapses_prismComplex [FiniteDimensional ℝ F] (L : Geometry.SimplicialComplex ℝ F)
    (A : Set (Finset F)) (hAfin : A.Finite) (hA : A ⊆ L.faces) (β γ : Finset F → F →ᵃ[ℝ] ℝ)
    {Y : Set (F × ℝ)} (hY : IsClosed Y)
    (hle : ∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), β s y ≤ γ s y)
    (hlt : ∀ s ∈ A, ∀ y ∈ openHull s, β s y < γ s y)
    (hbot : ∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), (y, β s y) ∈ Y)
    (hwall : ∀ s ∈ A, ∀ q ∈ cell (β s) (γ s) s, q.1 ∉ openHull s →
      q ∈ Y ∪ ⋃ (s' ∈ A) (_ : s'.card < s.card), cell (β s') (γ s') s')
    (hfree : ∀ s ∈ A, ∀ q ∈ cell (β s) (γ s) s, q.1 ∈ openHull s → β s q.1 < q.2 → q ∉ Y) :
    Collapses (Y ∪ ⋃ s ∈ A, cell (β s) (γ s) s) Y := by
  classical
  have : Finite A := hAfin.to_subtype
  let C : A → Set (F × ℝ) := fun s => cell (β s) (γ s) s
  let K : A → Set (F × ℝ) := fun s => cellKept (β s) (γ s) s
  have hC : ∀ s : A, IsCollapseCell (C s) (K s) := fun s =>
    isCollapseCell_cell (L.indep (hA s.2)) (L.nonempty_of_mem_faces (hA s.2)) (hle s s.2)
      (hlt s s.2)
  have h := collapses_iUnion_cells C K (fun s => (s : Finset F).card) hC hY ?_ ?_ ?_
  · convert h using 2
    ext q
    simp only [mem_iUnion, exists_prop, Subtype.exists, C]
  · -- (h1) kept parts
    rintro s q ⟨hq, h | h⟩
    · left
      rw [show q = (q.1, β s q.1) from Prod.ext rfl h]
      exact hbot s s.2 q.1 hq.1
    · rcases hwall s s.2 q hq h with hqY | hq'
      · exact Or.inl hqY
      · right
        obtain ⟨s', hs', hcard, hqs'⟩ := by simpa only [mem_iUnion, exists_prop] using hq'
        exact mem_iUnion₂.2 ⟨⟨s', hs'⟩, hcard, hqs'⟩
  · -- (h2) free parts miss the other cells of no larger dimension
    rintro s s' hne hcard
    refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨⟨hqC, hqK⟩, hqC'⟩ => ?_
    have hopen : q.1 ∈ openHull s := by
      by_contra h
      exact hqK ⟨hqC, Or.inr h⟩
    have hinter := L.inter_subset_convexHull (hA s.2) (hA s'.2) ⟨hqC.1, hqC'.1⟩
    rw [← Finset.coe_inter] at hinter
    have hss : s.1 ∩ s'.1 ⊂ s.1 := by
      refine Finset.inter_subset_left.ssubset_of_ne fun heq => hne ?_
      have hsub : s.1 ⊆ s'.1 := heq ▸ Finset.inter_subset_right
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard).symm
    exact (not_mem_openFace_iff hqC.1).2 ⟨_, hss, hinter⟩ hopen
  · -- (h3) free parts miss `Y`
    rintro s
    refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨⟨hqC, hqK⟩, hqY⟩ => ?_
    have hopen : q.1 ∈ openHull s := by
      by_contra h
      exact hqK ⟨hqC, Or.inr h⟩
    have hlt' : β s q.1 < q.2 := lt_of_le_of_ne hqC.2.1 fun h => hqK ⟨hqC, Or.inl h.symm⟩
    exact hfree s s.2 q hqC hopen hlt' hqY

end TopComb
