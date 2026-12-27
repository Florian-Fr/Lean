module

public import TopComb.Polytopes.DiagramRidges
public import TopComb.Polytopes.SchlegelCriteria

/-!
# The face lattice of a diagram

* `TopComb.GeometricPolyhedralComplex.DiagramLattice Γ`: **the face poset of a diagram with two
  elements added**: an element `base` for the underlying polytope, above exactly those cells that
  lie in the relative boundary, and a greatest element `top`. For diagrams of positive dimension
  the cells below `base` are the faces of the underlying polytope
  (`TopComb.GeometricPolyhedralComplex.IsDiagram.face_le_base_iff`).
* `TopComb.Polytopes.schlegelLatticeIso`: **the face lattice of a polytope `P` is reconstructed from
  its Schlegel diagram**: it is isomorphic to this poset, the facet `F` corresponds to `base`.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.combinatoriallyEquivalent_iff_lattice`: two diagrams
  are combinatorially equivalent if and only if there is an isomorphism of these posets that maps
  `base` to `base`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Sections 5.2 and 5.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes OrderDual

namespace TopComb.GeometricPolyhedralComplex

/-- **The face lattice of a diagram**: the elements of the face poset (the empty set and the cells),
an element `base` for the underlying polytope and a greatest element `top`. -/
inductive DiagramLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : GeometricPolyhedralComplex E) : Type _
  /-- An element of the face poset. -/
  | ofFace (G : Γ.FacePoset) : DiagramLattice Γ
  /-- The underlying polytope as an additional element. -/
  | base : DiagramLattice Γ
  /-- The greatest element. -/
  | top : DiagramLattice Γ

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Γ : GeometricPolyhedralComplex E} {Δ : GeometricPolyhedralComplex V} {d : ℕ}

namespace DiagramLattice

/-- The order: inclusion for the elements of the face poset; the elements below `base` are those in
the relative boundary of the underlying set. -/
protected def le : DiagramLattice Γ → DiagramLattice Γ → Prop
  | ofFace G, ofFace H => G ≤ H
  | ofFace G, base => G.1 ⊆ ⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)
  | base, base => True
  | _, top => True
  | base, ofFace _ => False
  | top, ofFace _ => False
  | top, base => False

instance instPartialOrder : PartialOrder (DiagramLattice Γ) where
  le := DiagramLattice.le
  le_refl x := by
    cases x with
    | ofFace G => exact le_refl G
    | base => trivial
    | top => trivial
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;>
      first
      | trivial
      | exact le_trans (α := Γ.FacePoset) hxy hyz
      | exact Subset.trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;>
      first
      | rfl
      | trivial
      | exact congrArg ofFace (le_antisymm (α := Γ.FacePoset) hxy hyx)

@[simp] theorem face_le_face {G H : Γ.FacePoset} : ofFace G ≤ ofFace H ↔ G ≤ H := Iff.rfl

theorem face_le_base {G : Γ.FacePoset} :
    ofFace G ≤ base ↔ G.1 ⊆ ⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells) := Iff.rfl

@[simp] theorem not_base_le_face {G : Γ.FacePoset} : ¬ base ≤ ofFace G := id

@[simp] theorem not_top_le_face {G : Γ.FacePoset} : ¬ top ≤ ofFace G := id

@[simp] theorem not_top_le_base : ¬ (top : DiagramLattice Γ) ≤ base := id

instance instBoundedOrder : BoundedOrder (DiagramLattice Γ) where
  top := top
  le_top x := by cases x <;> trivial
  bot := ofFace ⊥
  bot_le x := by
    cases x with
    | ofFace G => exact bot_le (α := Γ.FacePoset)
    | base => exact empty_subset _
    | top => trivial

theorem top_eq : (⊤ : DiagramLattice Γ) = top := rfl

theorem bot_eq : (⊥ : DiagramLattice Γ) = ofFace ⊥ := rfl

@[simp] theorem face_ne_top (G : Γ.FacePoset) : ofFace G ≠ ⊤ := fun h => nomatch h

@[simp] theorem base_ne_top : (base : DiagramLattice Γ) ≠ ⊤ := fun h => nomatch h

/-- The base is a coatom. -/
theorem isCoatom_base : IsCoatom (base : DiagramLattice Γ) := by
  refine ⟨base_ne_top, fun x hx => ?_⟩
  cases x with
  | ofFace G => exact (hx.1 : False).elim
  | base => exact (hx.2 trivial).elim
  | top => rfl

/-- The poset of a finite complex is finite. -/
theorem finite (h : Γ.cells.Finite) : Finite (DiagramLattice Γ) := by
  have := FacePoset.finite h
  refine Finite.of_surjective (fun x : Option (Option Γ.FacePoset) =>
    x.elim top fun y => y.elim base ofFace) fun x => ?_
  cases x with
  | ofFace G => exact ⟨some (some G), rfl⟩
  | base => exact ⟨some none, rfl⟩
  | top => exact ⟨none, rfl⟩

end DiagramLattice

open DiagramLattice

section

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- **In a diagram of positive dimension a cell is below the base if and only if it is a face of the
underlying polytope.** -/
theorem IsDiagram.face_le_base_iff (h : Γ.IsDiagram d) (hd : 1 ≤ d) {G : Γ.FacePoset} :
    ofFace G ≤ base ↔ IsFace (⋃₀ Γ.cells) G.1 := by
  rw [face_le_base]
  rcases G.2 with hG | hG
  · rw [hG]
    exact iff_of_true (empty_subset _) (isFace_empty _)
  · constructor
    · exact fun hG' => (h.mem_cells_and_subset_iff.1 ⟨hG, hG'⟩).1
    · exact fun hG' => (h.mem_cells_and_subset_iff.2 ⟨hG', Γ.nonempty hG, fun h' =>
        h.sUnion_notMem hd (h' ▸ hG)⟩).2

/-- A `d`-diagram has the dimension `d` as a complex. -/
theorem IsDiagram.dim_eq (h : Γ.IsDiagram d) : Γ.dim = d := by
  refine (dim_le fun C hC => ?_).antisymm ?_
  · exact h.affineDim_eq ▸ affineDim_mono (subset_sUnion_of_mem hC)
  · obtain ⟨C, hC⟩ := h.nonempty
    obtain ⟨D, hD, -, rfl⟩ :=
      exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq hC
    exact affineDim_le_dim hD

/-- **Isomorphisms of the face posets of diagrams preserve the cells in the boundary.** -/
theorem IsDiagram.subset_boundary_orderIso (hΓ : Γ.IsDiagram d) (hΔ : Δ.IsDiagram d)
    (e : Γ.FacePoset ≃o Δ.FacePoset) (G : Γ.FacePoset)
    (hG : G.1 ⊆ ⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)) :
    (e G).1 ⊆ ⋃₀ Δ.cells \ intrinsicInterior ℝ (⋃₀ Δ.cells) := by
  rcases G.2 with h0 | hGΓ
  · have h1 : G = ⊥ := Subtype.ext h0
    rw [h1, e.map_bot]
    exact empty_subset _
  let e' := FacePoset.cellsCongr e
  have hGe : (e G).1 = (e' ⟨G.1, hGΓ⟩).1 := rfl
  obtain ⟨R, hR, hGR, hdR, hR1⟩ := (hΓ.subset_boundary_iff hGΓ).1 hG
  rw [hGe]
  refine (hΔ.subset_boundary_iff (e' ⟨G.1, hGΓ⟩).2).2 ⟨(e' ⟨R, hR⟩).1, (e' ⟨R, hR⟩).2,
    e'.monotone (a := ⟨G.1, hGΓ⟩) (b := ⟨R, hR⟩) hGR, by rw [affineDim_orderIso e']; exact hdR,
    fun C hC D hD hRC hRD hdC hdD => ?_⟩
  have h1 := hR1 _ (e'.symm ⟨C, hC⟩).2 _ (e'.symm ⟨D, hD⟩).2
    (e'.le_symm_apply.2 (show e' ⟨R, hR⟩ ≤ ⟨C, hC⟩ from hRC))
    (e'.le_symm_apply.2 (show e' ⟨R, hR⟩ ≤ ⟨D, hD⟩ from hRD))
    (by rw [affineDim_orderIso e'.symm]; exact hdC) (by rw [affineDim_orderIso e'.symm]; exact hdD)
  exact congrArg Subtype.val (e'.symm.injective (Subtype.ext h1))

/-- **Isomorphisms of the face posets of diagrams extend to the face lattices.** -/
def IsDiagram.latticeCongr (hΓ : Γ.IsDiagram d) (hΔ : Δ.IsDiagram d)
    (e : Γ.FacePoset ≃o Δ.FacePoset) : DiagramLattice Γ ≃o DiagramLattice Δ where
  toFun
    | ofFace G => ofFace (e G)
    | base => base
    | top => top
  invFun
    | ofFace G => ofFace (e.symm G)
    | base => base
    | top => top
  left_inv x := by
    cases x with
    | ofFace G => exact congrArg ofFace (e.symm_apply_apply G)
    | base => rfl
    | top => rfl
  right_inv x := by
    cases x with
    | ofFace G => exact congrArg ofFace (e.apply_symm_apply G)
    | base => rfl
    | top => rfl
  map_rel_iff' {x y} := by
    cases x with
    | ofFace G =>
      cases y with
      | ofFace H => exact e.le_iff_le
      | base =>
        refine ⟨fun h => ?_, fun h => hΓ.subset_boundary_orderIso hΔ e G h⟩
        have h1 := hΔ.subset_boundary_orderIso hΓ e.symm (e G) h
        rwa [e.symm_apply_apply] at h1
      | top => exact Iff.rfl
    | base => cases y <;> exact Iff.rfl
    | top => cases y <;> exact Iff.rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- An isomorphism of the face lattices that maps the base to the base restricts to the face
posets. -/
theorem exists_facePoset_orderIso (φ : DiagramLattice Γ ≃o DiagramLattice Δ) (hφ : φ base = base) :
    ∃ e : Γ.FacePoset ≃o Δ.FacePoset, ∀ G, φ (ofFace G) = ofFace (e G) := by
  have key : ∀ {Γ' : GeometricPolyhedralComplex E} {Δ' : GeometricPolyhedralComplex V}
      (ψ : DiagramLattice Γ' ≃o DiagramLattice Δ'), ψ base = base →
      ∀ G, ∃ H, ψ (ofFace G) = ofFace H := by
    intro Γ' Δ' ψ hψ G
    cases hG : ψ (ofFace G) with
    | ofFace H => exact ⟨H, rfl⟩
    | base => exact absurd (ψ.injective (hG.trans hψ.symm)) (fun h => nomatch h)
    | top => exact absurd (ψ.injective (hG.trans ψ.map_top.symm)) (fun h => nomatch h)
  have key' : ∀ H, ∃ G, φ.symm (ofFace H) = ofFace G := by
    intro H
    cases hG : φ.symm (ofFace H) with
    | ofFace G => exact ⟨G, rfl⟩
    | base =>
      have := (φ.symm_apply_eq.1 hG).trans hφ
      exact nomatch this
    | top =>
      have := (φ.symm_apply_eq.1 hG).trans φ.map_top
      exact nomatch this
  choose e he using key φ hφ
  choose e' he' using key'
  refine ⟨⟨⟨e, e', fun G => ?_, fun H => ?_⟩, fun {G H} => ?_⟩, he⟩
  · have := he' (e G)
    rw [← he, φ.symm_apply_apply] at this
    exact (DiagramLattice.ofFace.inj this).symm
  · have := he (e' H)
    rw [← he', φ.apply_symm_apply] at this
    exact (DiagramLattice.ofFace.inj this).symm
  · change e G ≤ e H ↔ G ≤ H
    rw [← face_le_face, ← he, ← he, φ.le_iff_le, face_le_face]

/-- **Combinatorial equivalence of diagrams** is an isomorphism of the face lattices that maps the
base to the base. -/
theorem IsDiagram.combinatoriallyEquivalent_iff_lattice (hΓ : Γ.IsDiagram d) (hΔ : Δ.IsDiagram d) :
    Γ.CombinatoriallyEquivalent Δ ↔
      ∃ φ : DiagramLattice Γ ≃o DiagramLattice Δ, φ base = base :=
  ⟨fun ⟨e⟩ => ⟨hΓ.latticeCongr hΔ e, rfl⟩, fun ⟨φ, hφ⟩ =>
    ⟨(exists_facePoset_orderIso φ hφ).choose⟩⟩

end

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

open GeometricPolyhedralComplex DiagramLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F : Set E} {y : E} (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y)

/-- The face of `P` that corresponds to an element of the face lattice of the Schlegel diagram. -/
noncomputable def schlegelLatticeFun : DiagramLattice (schlegelDiagram hP hF hy) → FaceLattice P
  | ofFace G => ⟨((FacePoset.congr (schlegelOrderIso hP hF hy)).symm G).1, by
      rcases ((FacePoset.congr (schlegelOrderIso hP hF hy)).symm G).2 with h | h
      · rw [h]
        exact isFace_empty P
      · exact h.1⟩
  | base => ⟨F, hF.1⟩
  | top => ⊤

/-- **Reconstruction of the face lattice** (G. M. Ziegler, *Lectures on Polytopes*, Section 5.2):
the face lattice of `P` is isomorphic to the face lattice of the Schlegel diagram. The facet `F`
corresponds to the base. -/
noncomputable def schlegelLatticeIso :
    DiagramLattice (schlegelDiagram hP hF hy) ≃o FaceLattice P := by
  let e := FacePoset.congr (schlegelOrderIso hP hF hy)
  have hU := sUnion_cells_schlegelDiagram hP hF hy
  have hFne : (⟨F, hF.1⟩ : FaceLattice P) ≠ ⊤ := fun h => hF.2.2.1 (congrArg Subtype.val h)
  -- the elements of the smaller poset are not above `F`
  have hnot : ∀ G : (deletedFaceComplex hP hF).FacePoset, ¬ F ⊆ G.1 := by
    intro G h
    rcases G.2 with h0 | hG
    · exact hF.2.1.ne_empty (subset_empty_iff.1 (h0 ▸ h))
    · exact hG.2.2.2 (hF.eq_of_subset hP hG.1 hG.2.2.1 h).symm
  have hle : ∀ x z, schlegelLatticeFun hP hF hy x ≤ schlegelLatticeFun hP hF hy z ↔ x ≤ z := by
    intro x z
    cases x with
    | ofFace G =>
      cases z with
      | ofFace H => exact e.symm.le_iff_le
      | base =>
        change (e.symm G).1 ⊆ F ↔ G.1 ⊆ _
        rw [hU]
        obtain ⟨G, rfl⟩ := e.surjective G
        rw [e.symm_apply_apply]
        rcases G.2 with h0 | hG
        · have h1 : G = ⊥ := Subtype.ext h0
          rw [h1, e.map_bot]
          exact iff_of_true (empty_subset _) (empty_subset _)
        · have h1 : e G = .ofCell (schlegelOrderIso hP hF hy ⟨G.1, hG⟩) :=
            FacePoset.congr_ofCell _ ⟨G.1, hG⟩
          rw [h1]
          exact ((exists_isSchlegelFunction hP hF hy).2 ⟨G.1, hG⟩).symm
      | top => exact iff_of_true le_top trivial
    | base =>
      cases z with
      | ofFace H => exact iff_of_false (hnot (e.symm H)) not_base_le_face
      | base => exact iff_of_true le_rfl le_rfl
      | top => exact iff_of_true le_top trivial
    | top =>
      cases z with
      | ofFace H =>
        exact iff_of_false (fun h => hnot (e.symm H) (hF.1.subset.trans h)) not_top_le_face
      | base => exact iff_of_false (fun h => hFne (top_le_iff.1 h)) not_top_le_base
      | top => exact iff_of_true le_rfl le_rfl
  refine RelIso.ofSurjective (OrderEmbedding.ofMapLEIff _ hle) fun G => ?_
  by_cases hGP : G = ⊤
  · exact ⟨top, hGP.symm⟩
  by_cases hGF : G.1 = F
  · exact ⟨base, Subtype.ext hGF.symm⟩
  · have hG : G.1 = ∅ ∨ G.1 ∈ (deletedFaceComplex hP hF).cells :=
      G.1.eq_empty_or_nonempty.imp_right fun hne =>
        ⟨G.2, hne, fun h => hGP (Subtype.ext h), hGF⟩
    refine ⟨ofFace (e ⟨G.1, hG⟩), Subtype.ext ?_⟩
    change (e.symm (e ⟨G.1, hG⟩)).1 = G.1
    rw [e.symm_apply_apply]

theorem schlegelLatticeIso_apply (x : DiagramLattice (schlegelDiagram hP hF hy)) :
    schlegelLatticeIso hP hF hy x = schlegelLatticeFun hP hF hy x := rfl

@[simp] theorem coe_schlegelLatticeIso_base :
    (schlegelLatticeIso hP hF hy base).1 = F := rfl

/-- The image of a face `G ≠ P, F` corresponds to `G`. -/
theorem coe_schlegelLatticeIso_face (G : (deletedFaceComplex hP hF).cells) :
    (schlegelLatticeIso hP hF hy (ofFace (.ofCell (schlegelOrderIso hP hF hy G)))).1 = G.1 := by
  change ((FacePoset.congr (schlegelOrderIso hP hF hy)).symm _).1 = G.1
  rw [← FacePoset.congr_ofCell, OrderIso.symm_apply_apply]
  rfl

end TopComb.Polytopes
