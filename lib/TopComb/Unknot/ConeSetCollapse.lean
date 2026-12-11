module

public import TopComb.Unknot.CollapseImage
public import TopComb.Unknot.ConeCollapse
public import TopComb.PLMfd.ConeGauge

@[expose] public section

/-!
# A cone collapses onto its apex, also after an injective PL map

**Main results.**
* `TopComb.collapses_coneSet`: if `L` is a nonempty compact polyhedron seen injectively from `a`
  (`TopComb.IsConeInjective`), then `coneSet a L ↘ {a}` (polyhedral collapse by model prisms,
  `TopComb.Collapses`).
* `TopComb.collapses_image_coneSet`: if moreover `κ` is piecewise affine and injective on the cone,
  then `κ (coneSet a L) ↘ {κ a}`.

**Proof.** Triangulate `L` by a finite complex `M`. The cone is the union of the simplices
`conv (insert a τ)`, `τ ∈ M`; the apex is off the affine span of every `τ`
(`TopComb.IsConeInjective.notMem_affineSpan`), so these are simplices. Each collapses from its face
`conv τ` onto the facets through `a` (`TopComb.isCollapseCell_cone`). They are removed in order of
decreasing `#τ` (`TopComb.collapses_iUnion_cells`). The free part of `conv (insert a τ)` consists of
points `t y + (1 - t) a` with `t > 0` and `y` in the open face of `τ`; by cone-injectivity such a
point lies in `conv (insert a σ)` only if `y ∈ conv σ`, so `τ ⊆ σ`. The image statement follows
from the invariance of collapses under injective piecewise-affine maps
(`TopComb.Collapses.image`).

For the cones of cone-building this replaces the simplicial route through Zeeman's conical
subdivisions (Lemma 21).

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. III.
-/

noncomputable section

open Set Finset
open scoped Classical

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace ConeSetCollapse

omit [FiniteDimensional ℝ E] in
/-- The apex of an injective cone is not on the base. -/
theorem notMem_of_isConeInjective {a : E} {L : Set E} (hi : IsConeInjective a L) : a ∉ L := by
  intro ha
  rcases hi a ha a ha 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩ (by simp) with h | h
  · exact one_ne_zero h.1
  · exact one_ne_zero h.1

omit [FiniteDimensional ℝ E] in
/-- The apex lies in the kept part of a cone over a nonempty face. -/
theorem apex_mem_coneKept {a : E} {τ : Finset E} (hne : τ.Nonempty) :
    a ∈ coneKept a τ := by
  obtain ⟨v, hv⟩ := hne
  exact mem_iUnion₂.2 ⟨v, hv, subset_convexHull ℝ _ (mem_insert _ _)⟩

omit [FiniteDimensional ℝ E] in
/-- A free point of the cone on `τ` is `t y + (1 - t) a` with `t > 0` and `y` in the open face
of `τ`. -/
theorem exists_of_mem_diff_coneKept {a : E} {τ : Finset E} (hne : τ.Nonempty)
    {z : E} (hz : z ∈ convexHull ℝ (insert a (τ : Set E))) (hzk : z ∉ coneKept a τ) :
    ∃ y ∈ openHull τ, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z = t • y + (1 - t) • a := by
  rw [← Finset.coe_insert, convexHull_insert_eq_coneSet hne] at hz
  obtain ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩ := hz
  have hcomb : ∀ v, y ∈ convexHull ℝ ((τ.erase v : Finset E) : Set E) →
      t • y + (1 - t) • a ∈ coneKept a τ → False := fun _ _ h => hzk h
  rcases ht0.lt_or_eq with ht0 | rfl
  · refine ⟨y, ?_, t, ht0, ht1, rfl⟩
    by_contra hyo
    obtain ⟨t', hts, hyt⟩ := (not_mem_openFace_iff hy).1 hyo
    obtain ⟨v, hvτ, hvt'⟩ := Finset.exists_of_ssubset hts
    have ht'e : (t' : Set E) ⊆ ((τ.erase v : Finset E) : Set E) := fun w hw =>
      Finset.mem_erase.2 ⟨fun h => hvt' (h ▸ hw), hts.1 hw⟩
    have hy' : y ∈ convexHull ℝ (insert a ((τ.erase v : Finset E) : Set E)) :=
      convexHull_mono (subset_insert _ _) (convexHull_mono ht'e hyt)
    have ha' : a ∈ convexHull ℝ (insert a ((τ.erase v : Finset E) : Set E)) :=
      subset_convexHull ℝ _ (mem_insert _ _)
    exact hzk (mem_iUnion₂.2 ⟨v, hvτ, (convex_convexHull ℝ _) hy' ha' ht0.le
      (sub_nonneg.2 ht1) (add_sub_cancel t 1)⟩)
  · exact absurd (by simpa using apex_mem_coneKept (a := a) hne) hzk

end ConeSetCollapse

open ConeSetCollapse in
/-- **A cone collapses onto its apex.** If `L` is a nonempty compact polyhedron seen injectively
from `a`, then `coneSet a L ↘ {a}`. -/
theorem collapses_coneSet {a : E} {L : Set E} (hL : IsCompactPolyhedron L) (hne : L.Nonempty)
    (hi : IsConeInjective a L) : Collapses (coneSet a L) {a} := by
  obtain ⟨M, hMf, hML⟩ := hL
  have : Finite M.faces := hMf.to_subtype
  have haL := notMem_of_isConeInjective hi
  have hconvL : ∀ τ ∈ M.faces, convexHull ℝ (τ : Set E) ⊆ L := fun τ hτ =>
    hML ▸ Geometry.SimplicialComplex.convexHull_subset_space hτ
  let C : M.faces → Set E := fun τ => convexHull ℝ (insert a ((τ : Finset E) : Set E))
  let K : M.faces → Set E := fun τ => coneKept a τ
  have hCcone : ∀ τ : M.faces, C τ = coneSet a (convexHull ℝ ((τ : Finset E) : Set E)) :=
    fun τ => by
      simp only [C]
      rw [← Finset.coe_insert, convexHull_insert_eq_coneSet (M.nonempty_of_mem_faces τ.2)]
  have hcell : ∀ τ : M.faces, IsCollapseCell (C τ) (K τ) := by
    intro τ
    have hτne := M.nonempty_of_mem_faces τ.2
    have haτ : a ∉ (τ : Finset E) := fun h =>
      haL (hconvL τ τ.2 (subset_convexHull ℝ _ h))
    have hspan := hi.notMem_affineSpan (M.indep τ.2) hτne (hconvL τ τ.2)
    have hind : AffineIndependent ℝ ((↑) : ↥(insert a (τ : Finset E)) → E) := by
      have h : AffineIndepOn ℝ id (insert a ((τ : Finset E) : Set E)) :=
        AffineIndepOn.id_insert (M.indep τ.2) hspan
      rw [← Finset.coe_insert] at h
      exact h
    exact isCollapseCell_cone haτ hτne hind
  have hmain := collapses_iUnion_cells C K (fun τ => (τ : Finset E).card) hcell
    isClosed_singleton
    (fun τ => by
      intro z hz
      obtain ⟨v, hvτ, hzv⟩ := mem_iUnion₂.1 hz
      by_cases he : (τ : Finset E).erase v = ∅
      · left
        rw [he, Finset.coe_empty, insert_empty_eq, convexHull_singleton] at hzv
        exact hzv
      · right
        have hσ : (τ : Finset E).erase v ∈ M.faces :=
          M.down_closed τ.2 (Finset.erase_subset _ _) (Finset.nonempty_iff_ne_empty.2 he)
        exact mem_iUnion₂.2 ⟨⟨_, hσ⟩, Finset.card_erase_lt_of_mem hvτ, hzv⟩)
    (fun τ σ hστ hcard => by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨⟨hzC, hzK⟩, hzσ⟩
      obtain ⟨y, hyo, t, ht0, ht1, rfl⟩ :=
        exists_of_mem_diff_coneKept (M.nonempty_of_mem_faces τ.2) hzC hzK
      rw [hCcone σ] at hzσ
      obtain ⟨y', hy', t', ht', heq⟩ := hzσ
      have hyL := hconvL τ τ.2 (openFace_subset _ hyo)
      rcases hi y hyL y' (hconvL σ σ.2 hy') t ⟨ht0.le, ht1⟩ t' ht' heq with h | ⟨-, rfl⟩
      · exact ht0.ne' h.1
      · have hsub := subset_of_openFace_inter τ.2 σ.2 hyo hy'
        exact hστ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard).symm))
    (fun τ => by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨⟨-, hzK⟩, rfl⟩
      exact hzK (apex_mem_coneKept (M.nonempty_of_mem_faces τ.2)))
  have hU : ({a} : Set E) ∪ ⋃ τ, C τ = coneSet a L := by
    apply subset_antisymm
    · refine union_subset ?_ (iUnion_subset fun τ => ?_)
      · obtain ⟨y, hy⟩ := hne
        rintro z rfl
        exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · rw [hCcone τ]
        rintro z ⟨y, hy, t, ht, rfl⟩
        exact ⟨y, hconvL τ τ.2 hy, t, ht, rfl⟩
    · rintro z ⟨y, hy, t, ht, rfl⟩
      rw [← hML] at hy
      obtain ⟨τ, hτ, hyτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
      refine Or.inr (mem_iUnion.2 ⟨⟨τ, hτ⟩, ?_⟩)
      rw [hCcone]
      exact ⟨y, hyτ, t, ht, rfl⟩
  rw [← hU]
  exact hmain

/-- **The image of a cone under an injective piecewise-affine map collapses onto the image of
the apex.** -/
theorem collapses_image_coneSet {a : E} {L : Set E} (hL : IsCompactPolyhedron L)
    (hne : L.Nonempty) (hi : IsConeInjective a L) {κ : E → F}
    (hκ : TauCeti.IsPiecewiseAffineOn κ (coneSet a L)) (hinj : InjOn κ (coneSet a L)) :
    Collapses (κ '' coneSet a L) {κ a} := by
  have h := (collapses_coneSet hL hne hi).image isCompact_singleton hκ hinj
  rwa [image_singleton] at h

end TopComb
