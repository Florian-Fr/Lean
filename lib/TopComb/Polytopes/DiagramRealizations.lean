module

public import TopComb.Polytopes.DiagramLattices
public import TopComb.Polytopes.CombinatorialPolarity

/-!
# Diagrams with a prescribed face lattice

* `TopComb.GeometricPolyhedralComplex.IsSchlegel.exists_latticeIso`: the face lattice of a Schlegel
  diagram in `E` is the face lattice of a polytope in `E × ℝ`.
* `TopComb.GeometricPolyhedralComplex.exists_isSchlegel_of_isFacet`: **for a polytope `P` of
  dimension at most `dim E + 1` and a facet `F` there is a Schlegel diagram in `E`** with the face
  lattice of `P` and the base `F`.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.isCombinatoriallySchlegel_iff`: **a diagram in `E`
  is combinatorially equivalent to a Schlegel diagram if and only if its face lattice is the face
  lattice of a polytope** in `E × ℝ`.
* `TopComb.GeometricPolyhedralComplex.IsInvertible`: every coatom of the face lattice is the base of
  a diagram. **Diagrams that are combinatorially equivalent to Schlegel diagrams are invertible**
  (`TopComb.GeometricPolyhedralComplex.IsCombinatoriallySchlegel.isInvertible`).
* `TopComb.GeometricPolyhedralComplex.HasPolarDiagram`: there is a diagram with the opposite face
  lattice, based at a vertex. **Diagrams that are combinatorially equivalent to Schlegel diagrams
  have polar diagrams, for every vertex**
  (`TopComb.GeometricPolyhedralComplex.IsCombinatoriallySchlegel.exists_polar`).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Sections 5.2 and 5.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes OrderDual

namespace TopComb.GeometricPolyhedralComplex

open DiagramLattice

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Γ : GeometricPolyhedralComplex E} {Δ : GeometricPolyhedralComplex V} {P F : Set V} {d d' : ℕ}

/-- Combinatorially equivalent diagrams have the same dimension. -/
theorem IsDiagram.eq_of_combinatoriallyEquivalent (hΓ : Γ.IsDiagram d) (hΔ : Δ.IsDiagram d')
    (h : Γ.CombinatoriallyEquivalent Δ) : d = d' := by
  rw [← hΓ.dim_eq, ← hΔ.dim_eq, h.dim_eq]

/-- An affine map that is injective on a subset of dimension at most `dim E`. -/
theorem _root_.TopComb.Polytopes.exists_affineMap_injOn {S : Set V}
    (h : affineDim S ≤ Module.finrank ℝ E) : ∃ A : V →ᵃ[ℝ] E, InjOn A S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨AffineMap.const ℝ V 0, injOn_empty _⟩
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.1 h
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨g.toAffineMap, fun x hx z hz hxz => ?_⟩
  have h1 : x - z ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hx hz
  have h2 : f ⟨x - z, h1⟩ = g (x - z) := by rw [← hg]; rfl
  have h3 : f ⟨x - z, h1⟩ = 0 := by
    rw [h2, map_sub, sub_eq_zero]
    exact hxz
  exact sub_eq_zero.1 (congrArg Subtype.val ((map_eq_zero_iff f hf).1 h3))

/-- **The face lattice of a Schlegel diagram** in `E` is the face lattice of a polytope in `E × ℝ`,
and the base corresponds to a facet. -/
theorem IsSchlegel.exists_latticeIso (h : Γ.IsSchlegel) :
    ∃ P : Set (E × ℝ), IsPolytope P ∧ affineDim P = affineDim (⋃₀ Γ.cells) + 1 ∧
      ∃ φ : DiagramLattice Γ ≃o FaceLattice P, IsFacet P (φ base).1 := by
  obtain ⟨P, F, y, hP, hF, hy, hcells⟩ := id h
  have hinj : Function.Injective (LinearMap.inl ℝ E ℝ).toAffineMap := fun x x' h =>
    congrArg Prod.fst h
  have hpres := Γ.preservesFaces_affineMap (A := (LinearMap.inl ℝ E ℝ).toAffineMap) hinj.injOn
  have h1 : Γ.map _ hpres = schlegelDiagram hP hF hy := cells_injective hcells.symm
  have h2 : Γ.CombinatoriallyEquivalent (schlegelDiagram hP hF hy) :=
    h1 ▸ combinatoriallyEquivalent_iff.2 ⟨mapOrderIso hpres⟩
  obtain ⟨m, hm⟩ : ∃ m, affineDim P = m + 1 := ⟨_, hF.2.2.2.symm⟩
  have h3 := isDiagram_schlegelDiagram hP hF hy hm
  have h4 := h.isDiagram.eq_of_combinatoriallyEquivalent h3 h2
  subst h4
  obtain ⟨φ, hφ⟩ := (h.isDiagram.combinatoriallyEquivalent_iff_lattice h3).1 h2
  refine ⟨P, hP, hm, φ.trans (schlegelLatticeIso hP hF hy), ?_⟩
  rw [OrderIso.trans_apply, hφ]
  exact hF

/-- **A Schlegel diagram with a prescribed face lattice.** Let `P` be a polytope in any space with
the facet `F` and of dimension at most `dim E + 1`. There is a Schlegel diagram in `E` whose face
lattice is isomorphic to the face lattice of `P` such that the base corresponds to `F`. -/
theorem exists_isSchlegel_of_isFacet (hP : IsPolytope P) (hF : IsFacet P F)
    (hd : affineDim P ≤ Module.finrank ℝ E + 1) :
    ∃ Δ : GeometricPolyhedralComplex E, Δ.IsSchlegel ∧ affineDim (⋃₀ Δ.cells) + 1 = affineDim P ∧
      ∃ φ : DiagramLattice Δ ≃o FaceLattice P, (φ base).1 = F := by
  obtain ⟨x, hx⟩ := hF.2.1.intrinsicInterior (hF.1.convex hP.convex)
  obtain ⟨y, -, hy⟩ := exists_isBeyond hP hF.1 hx Filter.univ_mem
  have hdF := hF.2.2.2
  obtain ⟨A, hA⟩ := exists_affineMap_injOn (E := E) (S := F) (by omega)
  have hU := sUnion_cells_schlegelDiagram hP hF hy
  have hA' : InjOn A (⋃₀ (schlegelDiagram hP hF hy).cells) := hU.symm ▸ hA
  have hconv : Convex ℝ (⋃₀ (schlegelDiagram hP hF hy).cells) := hU.symm ▸ hF.1.convex hP.convex
  have hpres := (schlegelDiagram hP hF hy).preservesFaces_affineMap hA'
  have hS : ((schlegelDiagram hP hF hy).map A hpres).IsSchlegel :=
    (isSchlegel_iff_of_image hA' hconv rfl).1 (isSchlegel_schlegelDiagram hP hF hy)
  have h2 : ((schlegelDiagram hP hF hy).map A hpres).CombinatoriallyEquivalent
      (schlegelDiagram hP hF hy) :=
    combinatoriallyEquivalent_iff.2 ⟨(mapOrderIso hpres).symm⟩
  have h3 := isDiagram_schlegelDiagram hP hF hy hdF.symm
  have h4 := hS.isDiagram.eq_of_combinatoriallyEquivalent h3 h2
  have h5 : IsDiagram _ (affineDim F) := h4 ▸ hS.isDiagram
  obtain ⟨φ, hφ⟩ := (h5.combinatoriallyEquivalent_iff_lattice h3).1 h2
  refine ⟨_, hS, h4 ▸ hdF, φ.trans (schlegelLatticeIso hP hF hy), ?_⟩
  rw [OrderIso.trans_apply, hφ]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The facets of a polytope with the face lattice of a complex are the images of the coatoms. -/
theorem isFacet_latticeIso (hP : IsPolytope P) (hd : 1 ≤ affineDim P)
    (φ : DiagramLattice Γ ≃o FaceLattice P) {c : DiagramLattice Γ} (hc : IsCoatom c) :
    IsFacet P (φ c).1 := (isCoatom_iff_isFacet hP hd).1 ((φ.isCoatom_iff c).2 hc)

/-- If the face lattice of a complex is the face lattice of a polytope of dimension at most
`dim E + 1`, then the complex is combinatorially equivalent to a Schlegel diagram. -/
theorem isCombinatoriallySchlegel_of_latticeIso (hP : IsPolytope P) (hd : 1 ≤ affineDim P)
    (hd' : affineDim P ≤ Module.finrank ℝ E + 1) (φ : DiagramLattice Γ ≃o FaceLattice P) :
    Γ.IsCombinatoriallySchlegel := by
  obtain ⟨Δ, hΔ, -, ψ, hψ⟩ :=
    exists_isSchlegel_of_isFacet (E := E) hP (isFacet_latticeIso hP hd φ isCoatom_base) hd'
  have h1 : (φ.trans ψ.symm) base = base := by
    rw [OrderIso.trans_apply, OrderIso.symm_apply_eq]
    exact Subtype.ext hψ.symm
  obtain ⟨e, -⟩ := exists_facePoset_orderIso _ h1
  exact ⟨Δ, hΔ, ⟨e⟩⟩

/-- **The combinatorial criterion**: a diagram in `E` is combinatorially equivalent to a Schlegel
diagram if and only if its face lattice is isomorphic to the face lattice of a polytope in `E × ℝ`
(G. M. Ziegler, *Lectures on Polytopes*, Sections 5.2 and 5.3). -/
theorem IsDiagram.isCombinatoriallySchlegel_iff (h : Γ.IsDiagram d) :
    Γ.IsCombinatoriallySchlegel ↔ ∃ P : Set (E × ℝ), IsPolytope P ∧ affineDim P = d + 1 ∧
      Nonempty (DiagramLattice Γ ≃o FaceLattice P) := by
  constructor
  · rintro ⟨Δ, hΔ, hΓΔ⟩
    have hd := h.eq_of_combinatoriallyEquivalent hΔ.isDiagram hΓΔ
    obtain ⟨φ, -⟩ :=
      (h.combinatoriallyEquivalent_iff_lattice (hd ▸ hΔ.isDiagram : Δ.IsDiagram d)).1 hΓΔ
    obtain ⟨P, hP, hdP, ψ, -⟩ := hΔ.exists_latticeIso
    exact ⟨P, hP, by omega, ⟨φ.trans ψ⟩⟩
  · rintro ⟨P, hP, hdP, ⟨φ⟩⟩
    refine isCombinatoriallySchlegel_of_latticeIso hP (by omega) ?_ φ
    have h1 : affineDim (⋃₀ Γ.cells) ≤ Module.finrank ℝ E := Submodule.finrank_le _
    have := h.affineDim_eq
    omega

/-! ### Invertible diagrams and polar diagrams -/

/-- **An invertible complex**: for every coatom `c` of the face lattice there is a diagram in the
same space with an isomorphic face lattice in which `c` is the base. -/
def IsInvertible (Γ : GeometricPolyhedralComplex E) : Prop :=
  ∀ c : DiagramLattice Γ, IsCoatom c → ∃ (Δ : GeometricPolyhedralComplex E) (d : ℕ),
    Δ.IsDiagram d ∧ ∃ φ : DiagramLattice Δ ≃o DiagramLattice Γ, φ base = c

/-- **A complex with a polar diagram**: there is a diagram in the same space whose face lattice is
the opposite of the face lattice of `Γ`, and whose base corresponds to an atom, that is, to a vertex
of `Γ`. -/
def HasPolarDiagram (Γ : GeometricPolyhedralComplex E) : Prop :=
  ∃ (Δ : GeometricPolyhedralComplex E) (d : ℕ), Δ.IsDiagram d ∧
    ∃ (φ : DiagramLattice Δ ≃o (DiagramLattice Γ)ᵒᵈ) (a : DiagramLattice Γ),
      IsAtom a ∧ φ base = toDual a

/-- The face lattice of a complex in `E` that is combinatorially equivalent to a Schlegel diagram:
a polytope with this face lattice, of positive dimension at most `dim E + 1`. -/
theorem IsCombinatoriallySchlegel.exists_latticeIso (hΓ : Γ.IsDiagram d)
    (h : Γ.IsCombinatoriallySchlegel) : ∃ P : Set (E × ℝ), IsPolytope P ∧ affineDim P = d + 1 ∧
      d ≤ Module.finrank ℝ E ∧ Nonempty (DiagramLattice Γ ≃o FaceLattice P) := by
  obtain ⟨P, hP, hd, h1⟩ := hΓ.isCombinatoriallySchlegel_iff.1 h
  exact ⟨P, hP, hd, hΓ.affineDim_eq ▸ Submodule.finrank_le _, h1⟩

/-- For every coatom `c` of the face lattice of a diagram that is combinatorially equivalent to a
Schlegel diagram there is a Schlegel diagram with the same face lattice and the base `c`. -/
theorem IsCombinatoriallySchlegel.exists_base (hΓ : Γ.IsDiagram d)
    (h : Γ.IsCombinatoriallySchlegel) {c : DiagramLattice Γ} (hc : IsCoatom c) :
    ∃ Δ : GeometricPolyhedralComplex E, Δ.IsSchlegel ∧ Δ.IsDiagram d ∧
      ∃ φ : DiagramLattice Δ ≃o DiagramLattice Γ, φ base = c := by
  obtain ⟨P, hP, hdP, hd, ⟨φ⟩⟩ := h.exists_latticeIso hΓ
  obtain ⟨Δ, hΔ, hdΔ, ψ, hψ⟩ :=
    exists_isSchlegel_of_isFacet (E := E) hP (isFacet_latticeIso hP (by omega) φ hc) (by omega)
  have h1 : affineDim (⋃₀ Δ.cells) = d := by omega
  refine ⟨Δ, hΔ, h1 ▸ hΔ.isDiagram, ψ.trans φ.symm, ?_⟩
  rw [OrderIso.trans_apply, OrderIso.symm_apply_eq]
  exact Subtype.ext hψ

/-- **Diagrams that are combinatorially equivalent to Schlegel diagrams are invertible** (G. M.
Ziegler, *Lectures on Polytopes*, Section 5.3). -/
theorem IsCombinatoriallySchlegel.isInvertible (hΓ : Γ.IsDiagram d)
    (h : Γ.IsCombinatoriallySchlegel) : Γ.IsInvertible := fun _ hc =>
  let ⟨Δ, _, h1, h2⟩ := h.exists_base hΓ hc
  ⟨Δ, d, h1, h2⟩

/-- **Every Schlegel diagram is invertible.** -/
theorem IsSchlegel.isInvertible (h : Γ.IsSchlegel) : Γ.IsInvertible :=
  h.isCombinatoriallySchlegel.isInvertible h.isDiagram

/-- For every atom `a` of the face lattice of a diagram that is combinatorially equivalent to a
Schlegel diagram there is a Schlegel diagram with the opposite face lattice and the base `a`. -/
theorem IsCombinatoriallySchlegel.exists_polar (hΓ : Γ.IsDiagram d)
    (h : Γ.IsCombinatoriallySchlegel) {a : DiagramLattice Γ} (ha : IsAtom a) :
    ∃ Δ : GeometricPolyhedralComplex E, Δ.IsSchlegel ∧ Δ.IsDiagram d ∧
      ∃ φ : DiagramLattice Δ ≃o (DiagramLattice Γ)ᵒᵈ, φ base = toDual a := by
  obtain ⟨P, hP, hdP, hd, ⟨φ⟩⟩ := h.exists_latticeIso hΓ
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hdP
  obtain ⟨Q, hQ, -, hdQ, ⟨e⟩⟩ := exists_isCombinatoriallyPolar hP hne
  have hF : IsFacet Q (ofDual (e (φ a))).1 :=
    (isFacet_orderIso_dual_iff hP hQ (by omega) e _).2
      ((isAtom_iff hP).1 ((φ.isAtom_iff a).2 ha))
  obtain ⟨Δ, hΔ, hdΔ, ψ, hψ⟩ := exists_isSchlegel_of_isFacet (E := E) hQ hF (by omega)
  have h1 : affineDim (⋃₀ Δ.cells) = d := by omega
  refine ⟨Δ, hΔ, h1 ▸ hΔ.isDiagram,
    ψ.trans ((OrderIso.dualDual _).trans (φ.trans e).symm.dual), ?_⟩
  have h2 : ψ base = ofDual (e (φ a)) := Subtype.ext hψ
  rw [OrderIso.trans_apply, h2]
  exact congrArg toDual ((φ.trans e).symm_apply_apply a)

omit [FiniteDimensional ℝ E] in
/-- The vertices of a complex are atoms of the face lattice. -/
theorem isAtom_ofFace_singleton {v : E} (hv : {v} ∈ Γ.cells) :
    IsAtom (ofFace (.ofCell ⟨{v}, hv⟩) : DiagramLattice Γ) := by
  refine ⟨fun h' => ?_, fun x hx => ?_⟩
  · have := congrArg Subtype.val (DiagramLattice.ofFace.inj h')
    exact (singleton_nonempty v).ne_empty this
  · cases x with
    | ofFace G =>
      have h1 : G.1 ⊆ {v} := hx.1
      rcases subset_singleton_iff_eq.1 h1 with h2 | h2
      · exact congrArg ofFace (Subtype.ext h2)
      · exact (hx.2 (show ({v} : Set E) ⊆ G.1 from h2.symm.subset)).elim
    | base => exact (hx.1 : False).elim
    | top => exact (hx.1 : False).elim

/-- Every cell of a complex contains a vertex of the complex. -/
theorem exists_singleton_mem_cells {C : Set E} (hC : C ∈ Γ.cells) : ∃ v ∈ C, {v} ∈ Γ.cells := by
  obtain ⟨v, hv, hvC⟩ := exists_extremePoint_mem (Γ.isPolytope hC) (isFace_self C) (Γ.nonempty hC)
  exact ⟨v, hvC, Γ.mem_of_isFace hC ((isFace_singleton_iff (Γ.isPolytope hC)).2 hv)
    (singleton_nonempty v)⟩

/-- A diagram has a vertex. -/
theorem IsDiagram.exists_isAtom (h : Γ.IsDiagram d) : ∃ a : DiagramLattice Γ, IsAtom a := by
  obtain ⟨C, hC⟩ := h.nonempty
  obtain ⟨v, -, hv⟩ := exists_singleton_mem_cells hC
  exact ⟨_, isAtom_ofFace_singleton hv⟩

/-- **Diagrams that are combinatorially equivalent to Schlegel diagrams have polar diagrams** (G. M.
Ziegler, *Lectures on Polytopes*, Section 5.3). -/
theorem IsCombinatoriallySchlegel.hasPolarDiagram (hΓ : Γ.IsDiagram d)
    (h : Γ.IsCombinatoriallySchlegel) : Γ.HasPolarDiagram := by
  obtain ⟨a, ha⟩ := hΓ.exists_isAtom
  obtain ⟨Δ, -, h1, φ, hφ⟩ := h.exists_polar hΓ ha
  exact ⟨Δ, d, h1, φ, a, ha, hφ⟩

/-- **Every Schlegel diagram has a polar diagram.** -/
theorem IsSchlegel.hasPolarDiagram (h : Γ.IsSchlegel) : Γ.HasPolarDiagram :=
  h.isCombinatoriallySchlegel.hasPolarDiagram h.isDiagram

end TopComb.GeometricPolyhedralComplex
