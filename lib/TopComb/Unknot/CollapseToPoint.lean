module

public import TopComb.Unknot.SimplicialStep
public import TopComb.Unknot.ConeCollapse
public import TopComb.PLMfd.CellFrontier

@[expose] public section

/-!
# A polyhedrally collapsible set collapses onto a point

`collapses_of_polyCollapsible`: if `X` is triangulated by a collapsible complex `K`
(`PolyCollapsible X`), then `X ↘ {v}` for a vertex `v ∈ X`, in the polyhedral sense
(`Collapses`, by affine prism cells).

Route. Each intermediate complex of the simplicial collapse `K ↘ v` is a subfamily of the faces of
`K`, hence a geometric complex (`subcomplexOfFaces`). An elementary collapse deletes a free pair
`σ ⋖ τ`; then `τ = insert w σ`, `|K| = |L| ∪ conv τ` and `conv τ ∩ |L|` is the union of the
facets of `τ` through `w` (`SimplicialStep`). This is the cone collapse cell
(`isCollapseCell_cone`).
-/

noncomputable section

open Set Geometry

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The geometric complex on a subfamily of the faces of `K`. -/
def subcomplexOfFaces (K : SimplicialComplex ℝ E) (P : PreAbstractSimplicialComplex E)
    (hP : ∀ s ∈ P.faces, s ∈ K.faces) : SimplicialComplex ℝ E where
  toPreAbstractSimplicialComplex := P
  indep hs := K.indep (hP _ hs)
  inter_subset_convexHull hs ht := K.inter_subset_convexHull (hP _ hs) (hP _ ht)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- In a free pair the upper face has exactly one more vertex. -/
theorem IsFreePair.exists_insert [DecidableEq E] {P : PreAbstractSimplicialComplex E}
    {σ τ : Finset E} (h : P.IsFreePair σ τ) : ∃ w ∉ σ, τ = insert w σ := by
  obtain ⟨w, hwτ, hwσ⟩ := Finset.exists_of_ssubset h.lower_ssubset_upper
  refine ⟨w, hwσ, ?_⟩
  have hmem : insert w σ ∈ P := (P.isRelLowerSet_faces h.upper_mem).2
    (Finset.insert_subset hwτ h.lower_ssubset_upper.1) (Finset.insert_nonempty _ _)
  rcases h.eq_lower_or_eq_upper hmem (Finset.subset_insert _ _) with h1 | h1
  · exact absurd (h1 ▸ Finset.mem_insert_self w σ) hwσ
  · exact h1.symm

variable [FiniteDimensional ℝ E]

/-- **An elementary simplicial collapse is an elementary polyhedral collapse.** -/
theorem elemCollapse_space_of_elementary (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {P Q : PreAbstractSimplicialComplex E}
    (h : PreAbstractSimplicialComplex.ElementaryCollapsesTo P Q)
    (hP : ∀ s ∈ P.faces, s ∈ K.faces) (hQ : ∀ s ∈ Q.faces, s ∈ K.faces) :
    ElemCollapse (subcomplexOfFaces K P hP).space (subcomplexOfFaces K Q hQ).space := by
  classical
  obtain ⟨σ, τ, hfree, -, hmem⟩ := h.exists_pair
  have hQdel : Q = P.deletion σ := SetLike.ext fun ω => by
    rw [hmem, PreAbstractSimplicialComplex.mem_deletion]
    constructor
    · rintro ⟨hω, h1, h2⟩
      refine ⟨hω, fun hσ => ?_⟩
      rcases hfree.eq_lower_or_eq_upper hω hσ with h | h
      · exact h1 h
      · exact h2 h
    · rintro ⟨hω, hσ⟩
      exact ⟨hω, fun h => hσ (h ▸ subset_rfl), fun h => hσ (h ▸ hfree.lower_ssubset_upper.1)⟩
  subst hQdel
  set K₁ := subcomplexOfFaces K P hP
  set L₁ := subcomplexOfFaces K (P.deletion σ) hQ
  have hfree' : K₁.toPreAbstractSimplicialComplex.IsFreePair σ τ := hfree
  have hL : L₁.toPreAbstractSimplicialComplex = K₁.toPreAbstractSimplicialComplex.deletion σ :=
    rfl
  obtain ⟨w, hwσ, hτ⟩ := IsFreePair.exists_insert hfree
  have hσne : σ.Nonempty := (P.isRelLowerSet_faces hfree.lower_mem).1
  have hind : AffineIndependent ℝ ((↑) : ↥(insert w σ) → E) := by
    rw [← hτ]; exact K.indep (hP _ hfree.upper_mem)
  have hcell := isCollapseCell_cone hwσ hσne hind
  have hspace := space_eq_union_of_isFreePair hfree' hL
  have hcap := convexHull_inter_space_of_isFreePair hfree' hL
  have hLc : IsClosed L₁.space := by
    have : L₁.faces.Finite := hK.subset fun s hs => hQ s hs
    rw [SimplicialComplex.space]
    exact this.isClosed_biUnion fun s _ =>
      ((Finset.finite_toSet s).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hkept : convexHull ℝ (insert w σ : Set E) ∩ L₁.space = coneKept w σ := by
    rw [← Finset.coe_insert, ← hτ, hcap, hτ]
    ext y
    simp only [coneKept, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨x, hx, ?_⟩
      rwa [Finset.erase_insert_of_ne (by rintro rfl; exact hwσ hx), Finset.coe_insert] at hy
    · rintro ⟨x, hx, hy⟩
      refine ⟨x, hx, ?_⟩
      rwa [Finset.erase_insert_of_ne (by rintro rfl; exact hwσ hx), Finset.coe_insert]
  have := hcell.elemCollapse L₁.space hLc hkept
  rw [hspace, hτ, Finset.coe_insert]
  exact this

/-- **Simplicial collapses are polyhedral collapses.** -/
theorem collapses_space_of_collapsesTo (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {P Q : PreAbstractSimplicialComplex E}
    (h : PreAbstractSimplicialComplex.CollapsesTo P Q) :
    ∀ (hP : ∀ s ∈ P.faces, s ∈ K.faces) (hQ : ∀ s ∈ Q.faces, s ∈ K.faces),
      Collapses (subcomplexOfFaces K P hP).space (subcomplexOfFaces K Q hQ).space := by
  induction h using PreAbstractSimplicialComplex.CollapsesTo.trans_induction_on with
  | refl P => exact fun _ _ => Collapses.refl _
  | single h => exact fun hP hQ => (elemCollapse_space_of_elementary K hK h hP hQ).collapses
  | trans hKL _ ih₁ ih₂ =>
    intro hP hQ
    have hL : ∀ s ∈ _, s ∈ K.faces := fun s hs => hP s (hKL.le hs)
    exact (ih₁ hP hL).trans (ih₂ hL hQ)

/-- **The bridge** (`CollapseToPointStmt`): a polyhedrally collapsible set collapses
onto one of its points. -/
theorem collapses_of_polyCollapsible {X : Set E} (hX : PolyCollapsible X) :
    ∃ x₀ ∈ X, Collapses X {x₀} := by
  classical
  obtain ⟨K, ⟨hKf, hKX⟩, hc⟩ := hX
  obtain ⟨v, hv⟩ := PreAbstractSimplicialComplex.collapsible_iff.1 hc
  have hpt : ∀ s ∈ (PreAbstractSimplicialComplex.point v).faces, s ∈ K.faces := fun s hs =>
    hv.le hs
  have h := collapses_space_of_collapsesTo K hKf hv (fun s hs => hs) hpt
  have hptsp : (subcomplexOfFaces K _ hpt).space = {v} := by
    ext x
    simp only [SimplicialComplex.space, subcomplexOfFaces, mem_iUnion, exists_prop,
      mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, hx⟩
      rw [PreAbstractSimplicialComplex.mem_point.1 hs] at hx
      simpa using hx
    · rintro rfl
      exact ⟨{x}, PreAbstractSimplicialComplex.mem_point.2 rfl, by simp⟩
  rw [hptsp] at h
  have hspace : (subcomplexOfFaces K K.toPreAbstractSimplicialComplex fun s hs => hs).space =
      X := hKX
  rw [hspace] at h
  exact ⟨v, h.subset rfl, h⟩

end TopComb
