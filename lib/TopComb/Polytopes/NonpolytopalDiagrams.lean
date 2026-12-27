module

public import TopComb.Polytopes.SimplicialDiagrams

/-!
# A criterion for diagrams that are not Schlegel diagrams

* `TopComb.Polytopes.subset_of_two_facets`: let `R₁`, `R₂` be faces of dimension `k` of a polytope
  with a common face of dimension `k - 1`, and let `T₁`, `T₂` be two facets of a face `A` of
  dimension `k + 1`. If all vertices of `T₁` and `T₂` lie in `R₁ ∪ R₂`, then `R₁` and `R₂` are
  contained in `A`: both unions span the same affine subspace.
* `TopComb.GeometricPolyhedralComplex.cellFaceIso`: an isomorphism from the face lattice of a
  diagram to the face lattice of a polytope restricts to the face lattices of the cells; it
  preserves dimensions, facets and vertices.
* `TopComb.GeometricPolyhedralComplex.not_nonempty_latticeIso_of_two_facets`: **if a diagram has
  cells `R₁`, `R₂`, `T₁`, `T₂`, `A` of this kind and `R₁` is not contained in `A`, then its face
  lattice is not the face lattice of a polytope.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 5.10.
* C. Schulz, *An invertible 3-diagram with 8 vertices*, Discrete Math. 28 (1979).
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Two pairs of faces with the same affine hull.** -/
theorem subset_of_two_facets {P R₁ R₂ L A T₁ T₂ : Set E} {k : ℕ} (hP : IsPolytope P)
    (hA : IsFace P A) (h₁ : R₁ ⊆ P) (h₂ : R₂ ⊆ P) (hd₁ : affineDim R₁ = k)
    (hd₂ : affineDim R₂ = k) (hL₁ : L ⊆ R₁) (hL₂ : L ⊆ R₂) (hL : L.Nonempty)
    (hdL : affineDim L + 1 = k) (hdA : affineDim A = k + 1) (hT₁ : IsFacet A T₁)
    (hT₂ : IsFacet A T₂) (hT : T₁ ≠ T₂) (hv₁ : T₁.extremePoints ℝ ⊆ R₁ ∪ R₂)
    (hv₂ : T₂.extremePoints ℝ ⊆ R₁ ∪ R₂) : R₁ ∪ R₂ ⊆ A := by
  have hAP := hP.of_isFace hA
  have hsub : ∀ {T : Set E}, IsFacet A T → T.extremePoints ℝ ⊆ R₁ ∪ R₂ →
      T ⊆ affineSpan ℝ (R₁ ∪ R₂) := by
    intro T hT hv
    rw [hT.1.eq_convexHull_extremePoints hAP]
    refine convexHull_min (fun x hx => subset_affineSpan ℝ _ (hv ?_))
      (affineSpan ℝ (R₁ ∪ R₂)).convex
    exact inter_extremePoints_subset_extremePoints_of_subset hT.1.subset ⟨hx.2, hx.1⟩
  -- the dimension of the hull of the first pair
  have h3 : Module.finrank ℝ (affineSpan ℝ (R₁ ∪ R₂)).direction ≤ k + 1 := by
    obtain ⟨p, hp⟩ := hL
    rw [AffineSubspace.span_union, AffineSubspace.direction_sup
      (subset_affineSpan ℝ _ (hL₁ hp)) (subset_affineSpan ℝ _ (hL₂ hp)), vsub_self,
      Submodule.span_zero_singleton, sup_bot_eq]
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (affineSpan ℝ R₁).direction
      (affineSpan ℝ R₂).direction
    have h5 : (affineSpan ℝ L).direction ≤ (affineSpan ℝ R₁).direction ⊓
        (affineSpan ℝ R₂).direction :=
      le_inf (AffineSubspace.direction_le (affineSpan_mono ℝ hL₁))
        (AffineSubspace.direction_le (affineSpan_mono ℝ hL₂))
    have h6 := Submodule.finrank_mono h5
    rw [← affineDim_eq_finrank_direction_affineSpan, ← affineDim_eq_finrank_direction_affineSpan]
      at h4
    rw [← affineDim_eq_finrank_direction_affineSpan] at h6
    omega
  -- the second pair spans the affine hull of `A`
  obtain ⟨p, hp, hpT⟩ : ∃ p ∈ T₂, p ∉ T₁ := by
    by_contra! hcon
    exact hT (hT₂.eq_of_subset hAP hT₁.1 hT₁.2.2.1 hcon).symm
  have h4 : affineSpan ℝ (insert p T₁) = affineSpan ℝ A :=
    affineSpan_insert_facet hT₁ (hT₂.1.subset hp) hpT
  have h5 : affineSpan ℝ A ≤ affineSpan ℝ (R₁ ∪ R₂) := by
    rw [← h4]
    refine affineSpan_le.2 (insert_subset (hsub hT₂ hv₂ hp) (hsub hT₁ hv₁))
  have h6 : affineSpan ℝ A = affineSpan ℝ (R₁ ∪ R₂) := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      ((affineSpan_nonempty ℝ).2 (hT₁.2.1.mono hT₁.1.subset)) h5
    refine Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le h5) ?_
    rw [← affineDim_eq_finrank_direction_affineSpan (P := A), hdA]
    exact h3
  intro x hx
  rw [← inter_affineSpan_eq hA, h6]
  exact ⟨union_subset h₁ h₂ hx, subset_affineSpan ℝ _ hx⟩

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

open DiagramLattice

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Γ : GeometricPolyhedralComplex E} {P : Set V}

/-- A cell of a complex as an element of the face lattice of a diagram. -/
def cellElement {G : Set E} (hG : G ∈ Γ.cells) : DiagramLattice Γ := ofFace (.ofCell ⟨G, hG⟩)

theorem cellElement_le_iff {G H : Set E} (hG : G ∈ Γ.cells) (hH : H ∈ Γ.cells) :
    cellElement hG ≤ cellElement hH ↔ G ⊆ H := Iff.rfl

section LatticeIso

variable [FiniteDimensional ℝ V] (hP : IsPolytope P) (φ : DiagramLattice Γ ≃o FaceLattice P)
  {G T : Set E} (hG : G ∈ Γ.cells) (hT : T ∈ Γ.cells)

/-- **An isomorphism from the face lattice of a diagram to the face lattice of a polytope**
restricts to an isomorphism from the face lattice of a cell to the face lattice of the corresponding
face. -/
def cellFaceIso : FaceLattice G ≃o FaceLattice (φ (cellElement hG)).1 :=
  (iicOfFaceIso (.ofCell ⟨G, hG⟩)).symm.trans
    ((orderIsoIic φ (cellElement hG)).trans (iicFaceOrderIso hP _))

theorem coe_cellFaceIso (h : IsFace G T) :
    (cellFaceIso hP φ hG ⟨T, h⟩).1 = (φ (cellElement hT)).1 := rfl

omit [FiniteDimensional ℝ V] in
theorem cellElement_nonempty : (φ (cellElement hG)).1.Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  have h1 : φ (cellElement hG) = φ ⊥ := by
    rw [φ.map_bot]
    exact Subtype.ext h
  have h2 : cellElement hG = ofFace ⊥ := φ.injective h1
  exact (Γ.nonempty hG).ne_empty (congrArg Subtype.val (DiagramLattice.ofFace.inj h2))

variable [FiniteDimensional ℝ E]

include hP in
/-- The isomorphism preserves the dimensions of the cells. -/
theorem affineDim_cellElement : affineDim (φ (cellElement hG)).1 = affineDim G :=
  (affineDim_eq_of_orderIso (Γ.isPolytope hG) (hP.of_isFace (φ (cellElement hG)).2)
    (cellFaceIso hP φ hG)).symm

include hP in
/-- The isomorphism maps the facets of a cell to facets. -/
theorem isFacet_cellElement (h : IsFacet G T) :
    IsFacet (φ (cellElement hG)).1 (φ (cellElement hT)).1 := by
  have := (isFacet_orderIso_iff (Γ.isPolytope hG) (hP.of_isFace (φ (cellElement hG)).2)
    (cellFaceIso hP φ hG) ⟨T, h.1⟩).2 h
  rwa [coe_cellFaceIso hP φ hG hT] at this

include hP in
/-- **The vertices of the face of a cell** correspond to the vertices of the cell. -/
theorem exists_vertex_of_mem_extremePoints {w : V}
    (hw : w ∈ (φ (cellElement hG)).1.extremePoints ℝ) :
    ∃ (v : E) (hv : {v} ∈ Γ.cells), v ∈ G ∧ (φ (cellElement hv)).1 = {w} := by
  have hG' := Γ.isPolytope hG
  have hφ := hP.of_isFace (φ (cellElement hG)).2
  let e := cellFaceIso hP φ hG
  have h1 : IsAtom (e.symm ⟨{w}, (isFace_singleton_iff hφ).2 hw⟩) :=
    (e.symm.isAtom_iff _).2 ((isAtom_iff hφ).2 ⟨w, hw, rfl⟩)
  obtain ⟨v, hv, hve⟩ := (isAtom_iff hG').1 h1
  have hvG := (isFace_singleton_iff hG').2 hv
  refine ⟨v, Γ.mem_of_isFace hG hvG (singleton_nonempty v), hvG.subset rfl, ?_⟩
  rw [← coe_cellFaceIso hP φ hG _ hvG]
  have h2 : (⟨{v}, hvG⟩ : FaceLattice G) = e.symm ⟨{w}, (isFace_singleton_iff hφ).2 hw⟩ :=
    Subtype.ext hve.symm
  rw [h2]
  exact congrArg Subtype.val (e.apply_symm_apply _)

end LatticeIso

/-- **A criterion for diagrams that are not combinatorially equivalent to Schlegel diagrams.** Let
`R₁`, `R₂` be cells of dimension `k` that contain a common cell of dimension `k - 1`, and let `T₁`,
`T₂` be two facets of a cell `A` of dimension `k + 1`. If all vertices of `T₁` and `T₂` lie in
`R₁ ∪ R₂` and `R₁` is not contained in `A`, then there is no polytope with the face lattice of the
diagram. -/
theorem not_nonempty_latticeIso_of_two_facets [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {R₁ R₂ L A T₁ T₂ : Set E} {k : ℕ} (hP : IsPolytope P) (h₁ : R₁ ∈ Γ.cells) (h₂ : R₂ ∈ Γ.cells)
    (hL : L ∈ Γ.cells) (hA : A ∈ Γ.cells) (hd₁ : affineDim R₁ = k) (hd₂ : affineDim R₂ = k)
    (hL₁ : L ⊆ R₁) (hL₂ : L ⊆ R₂) (hdL : affineDim L + 1 = k) (hdA : affineDim A = k + 1)
    (hT₁ : IsFacet A T₁) (hT₂ : IsFacet A T₂) (hT : T₁ ≠ T₂)
    (hv₁ : ∀ v ∈ T₁, {v} ∈ Γ.cells → v ∈ R₁ ∪ R₂) (hv₂ : ∀ v ∈ T₂, {v} ∈ Γ.cells → v ∈ R₁ ∪ R₂)
    (hRA : ¬ R₁ ⊆ A) : ¬ Nonempty (DiagramLattice Γ ≃o FaceLattice P) := by
  rintro ⟨φ⟩
  have hT₁Γ := Γ.mem_of_isFace hA hT₁.1 hT₁.2.1
  have hT₂Γ := Γ.mem_of_isFace hA hT₂.1 hT₂.2.1
  have hmono : ∀ {G H : Set E} (hG : G ∈ Γ.cells) (hH : H ∈ Γ.cells), G ⊆ H →
      (φ (cellElement hG)).1 ⊆ (φ (cellElement hH)).1 := fun hG hH h =>
    φ.monotone ((cellElement_le_iff hG hH).2 h)
  have key : ∀ {T : Set E} (hT : T ∈ Γ.cells), (∀ v ∈ T, {v} ∈ Γ.cells → v ∈ R₁ ∪ R₂) →
      (φ (cellElement hT)).1.extremePoints ℝ ⊆
        (φ (cellElement h₁)).1 ∪ (φ (cellElement h₂)).1 := by
    intro T hT hv w hw
    obtain ⟨v, hvΓ, hvT, hvw⟩ := exists_vertex_of_mem_extremePoints hP φ hT hw
    refine (hv v hvT hvΓ).imp (fun h => ?_) fun h => ?_
    · exact hmono hvΓ h₁ (singleton_subset_iff.2 h) (hvw.symm.subset rfl)
    · exact hmono hvΓ h₂ (singleton_subset_iff.2 h) (hvw.symm.subset rfl)
  have h3 := subset_of_two_facets hP (φ (cellElement hA)).2 (φ (cellElement h₁)).2.subset
    (φ (cellElement h₂)).2.subset ((affineDim_cellElement hP φ h₁).trans hd₁)
    ((affineDim_cellElement hP φ h₂).trans hd₂) (hmono hL h₁ hL₁) (hmono hL h₂ hL₂)
    (cellElement_nonempty φ hL) (by rw [affineDim_cellElement hP φ hL, hdL])
    ((affineDim_cellElement hP φ hA).trans hdA) (isFacet_cellElement hP φ hA hT₁Γ hT₁)
    (isFacet_cellElement hP φ hA hT₂Γ hT₂) (fun h => hT ?_) (key hT₁Γ hv₁) (key hT₂Γ hv₂)
  · exact hRA ((cellElement_le_iff h₁ hA).1 (φ.le_iff_le.1 (subset_union_left.trans h3)))
  · have h4 : cellElement hT₁Γ = cellElement hT₂Γ := φ.injective (Subtype.ext h)
    exact congrArg Subtype.val (DiagramLattice.ofFace.inj h4)

end TopComb.GeometricPolyhedralComplex
