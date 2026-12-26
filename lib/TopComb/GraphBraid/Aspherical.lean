module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LocallyPathConnected
public import TopComb.GraphBraid.CubicalCovering
public import TopComb.GraphBraid.PosetComponents

/-!
# Cubical complexes with flag links are aspherical

A cubical complex with flag links is a cubical complex of nonpositive curvature in the sense of
Gromov. Its universal covering is a simply connected cubical complex with flag links. By the
theorem of Chepoi this is the complex of the cubes of a median graph, so it is contractible.
Hence the complex is aspherical, and its fundamental group acts freely on the cubes of a median
graph. As a finite group that acts on a median graph leaves a cube invariant, the fundamental group
is torsion-free. The complexes here may have infinitely many cubes and may be locally infinite.

## Main results

* `TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.contractibleSpace_universalPoset`: the
  universal covering of a path-connected cubical complex with flag links is contractible.
* `TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.isAspherical`: **a path-connected cubical
  complex with flag links is aspherical.**
* `TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.subsingleton_homotopyGroup`: the higher
  homotopy groups of a cubical complex with flag links are trivial at every point, also if the
  complex is not path-connected.
* `TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.eq_one_of_isOfFinOrder`: **the fundamental
  group of a cubical complex with flag links is torsion-free.**
* `TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.exists_forall_smul_eq`: a finite group that
  acts on a simply connected covering of a cubical complex with flag links fixes a cell.
* `TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.exists_homeomorph_pathComponent`: the path
  components are cubical complexes with flag links.

## References

* M. Gromov, *Hyperbolic groups*, in: Essays in group theory, MSRI Publ. 8, Springer, 1987,
  75–263.
* M. R. Bridson, A. Haefliger, *Metric spaces of non-positive curvature*, Springer, 1999.
* V. Chepoi, *Graphs of some CAT(0) complexes*, Adv. in Appl. Math. 24 (2000), 125–179.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped Topology Topology.Homotopy ContinuousMap

namespace TopComb.CubeComplexes.CubicalComplex

universe u

/-! ### Simply connected coverings -/

section Covering

variable {V E : Type*} [PartialOrder E] {K : CubicalComplex V} {f : E → K.Cell}

theorem exists_eq_vertexCell_iff {C : K.Cell} : (∃ x, C = K.vertexCell x) ↔ IsMin C := by
  constructor
  · rintro ⟨x, rfl⟩ D hD
    obtain ⟨y, hy⟩ := nonempty_of_mem D.2
    obtain rfl : y = x := hD hy
    exact singleton_subset_iff.2 hy
  · intro h
    obtain ⟨x, hx⟩ := nonempty_of_mem C.2
    have h' : K.vertexCell x ≤ C := singleton_subset_iff.2 hx
    exact ⟨x, (h h').antisymm h'⟩

/-- A simply connected covering of a cubical complex with flag links is contractible. -/
theorem HasFlagLinks.contractibleSpace_of_isPosetCovering (hK : K.HasFlagLinks)
    (hf : IsPosetCovering f) [SimplyConnectedSpace (orderComplex E).Realization] :
    ContractibleSpace (orderComplex E).Realization := by
  classical
  let e := Nerve.orderComplexHomeomorphOfOrderIso (coveringCellEquiv hf)
  have hsc : SimplyConnectedSpace (CubicalComplex.covering hf).Realization :=
    e.symm.toHomotopyEquiv.simplyConnectedSpace
  have := contractibleSpace_realization (HasFlagLinks.covering hf hK)
  exact e.contractibleSpace

/-- **A finite group that acts on a simply connected covering of a cubical complex with flag links
by order automorphisms fixes a cell.** -/
theorem HasFlagLinks.exists_forall_smul_eq (hK : K.HasFlagLinks) (hf : IsPosetCovering f)
    [SimplyConnectedSpace (orderComplex E).Realization] {G : Type*} [Group G] [Finite G]
    [MulAction G E] (hle : ∀ (g : G) {a b : E}, a ≤ b → g • a ≤ g • b) :
    ∃ e : E, ∀ g : G, g • e = e := by
  classical
  have hsc : SimplyConnectedSpace (CubicalComplex.covering hf).Realization :=
    (Nerve.orderComplexHomeomorphOfOrderIso (coveringCellEquiv hf)).symm.toHomotopyEquiv
      |>.simplyConnectedSpace
  have hle' : ∀ (g : G) {a b : E}, g • a ≤ b → a ≤ g⁻¹ • b := fun g a b h => by
    simpa using hle g⁻¹ h
  have hvertex : ∀ (g : G) (e : E), (∃ x, f e = K.vertexCell x) → ∃ x, f (g • e) =
      K.vertexCell x := by
    intro g e he
    rw [exists_eq_vertexCell_iff, ← hf.isMin_iff] at he ⊢
    intro e' he'
    have h1 := hle g (he (by simpa using hle g⁻¹ he' : g⁻¹ • e' ≤ e))
    rwa [smul_inv_smul] at h1
  let act : MulAction G (CoveringVertex f) :=
    { smul := fun g v => ⟨g • v.1, hvertex g v.1 v.2⟩
      one_smul := fun v => Subtype.ext (one_smul G v.1)
      mul_smul := fun g h v => Subtype.ext (mul_smul g h v.1) }
  have hcube : ∀ (g : G) (e : E), (g • ·) '' coveringCube f e = coveringCube f (g • e) := by
    intro g e
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hle g hw
    · intro hv
      refine ⟨g⁻¹ • v, ?_, smul_inv_smul g v⟩
      have := hle g⁻¹ hv
      rwa [inv_smul_smul] at this
  have hmed := isMedianGraph_graph (HasFlagLinks.covering hf hK)
  obtain ⟨C, hC, hinv⟩ := hmed.exists_invariant_cube_of_finite (Γ := G) (by
    rintro g x y ⟨hne, e, he⟩
    refine ⟨fun h => hne (smul_left_cancel g h), g • e, ?_⟩
    rw [← hcube, he, image_pair])
  rw [← cubes_eq_cubesOf (HasFlagLinks.covering hf hK)] at hC
  obtain ⟨e, rfl⟩ := hC
  exact ⟨e, fun g => coveringCube_injective hf ((hcube g e).symm.trans (hinv g))⟩

end Covering

/-! ### Posets with a cubical universal covering -/

section Poset

variable {V S : Type*} [PartialOrder S] {K : CubicalComplex V}
  [PathConnectedSpace (orderComplex S).Realization] {s : S} {c : UniversalPoset s → K.Cell}

/-- If the universal covering of a poset `S` is a covering of a cubical complex with flag links,
then the order complex of `S` is an Eilenberg–Mac Lane space. -/
theorem HasFlagLinks.isEilenbergMacLaneSpaceOne_orderComplex (hK : K.HasFlagLinks)
    (hc : IsPosetCovering c) (x : (orderComplex S).Realization) :
    IsEilenbergMacLaneSpaceOne
      ((⟨vertex _ s⟩ : FundamentalGroupoid (orderComplex S).Realization) ⟶ ⟨vertex _ s⟩)
      (orderComplex S).Realization x :=
  have := simplyConnectedSpace_universalPoset s
  isEilenbergMacLaneSpaceOne_of_contractible_arrowPoset
    (fun Y => ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ Y.as)⟩)
    (hK.contractibleSpace_of_isPosetCovering hc) x

/-- If the universal covering of a poset `S` is a covering of a cubical complex with flag links,
then the fundamental group of the order complex of `S` is torsion-free. -/
theorem HasFlagLinks.eq_one_of_isOfFinOrder_orderComplex (hK : K.HasFlagLinks)
    (hc : IsPosetCovering c) {x : (orderComplex S).Realization}
    {g : FundamentalGroup (orderComplex S).Realization x} (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨φ⟩ := (hK.isEilenbergMacLaneSpaceOne_orderComplex hc x).nonempty_fundamentalGroupMulEquiv
  refine (map_eq_one_iff φ φ.injective).1 ?_
  have hφ : IsOfFinOrder (φ g) := φ.toMonoidHom.isOfFinOrder hg
  generalize φ g = h at hφ
  have : Finite (Subgroup.zpowers h) := finite_zpowers.2 hφ
  have := simplyConnectedSpace_universalPoset s
  obtain ⟨e, he⟩ := hK.exists_forall_smul_eq hc
    (G := Subgroup.zpowers h) (fun g _ _ hab => smul_le_smul_of_covariant g.1 hab)
  have h1 : h ≫ e.hom = e.hom :=
    eq_of_heq ((ArrowPoset.mk.injEq ..).mp (he ⟨h, Subgroup.mem_zpowers h⟩)).2
  exact (cancel_mono e.hom).1 (h1.trans (Category.id_comp _).symm)

end Poset

variable {V : Type u} {K : CubicalComplex V}

/-! ### Path-connected complexes -/

section PathConnected

variable [PathConnectedSpace K.Realization]

/-- **The universal covering of a path-connected cubical complex with flag links is
contractible.** -/
theorem HasFlagLinks.contractibleSpace_universalPoset (hK : K.HasFlagLinks) (C : K.Cell) :
    ContractibleSpace (orderComplex (UniversalPoset C)).Realization :=
  have := simplyConnectedSpace_universalPoset C
  hK.contractibleSpace_of_isPosetCovering (isPosetCovering_universalPoset C)

/-- **Cubical complexes with flag links are aspherical** (Gromov): all higher homotopy groups of
a path-connected cubical complex with flag links are trivial. -/
theorem HasFlagLinks.isAspherical (hK : K.HasFlagLinks) (x : K.Realization) :
    IsAspherical K.Realization x := by
  obtain ⟨C, -⟩ := (mem_orderComplex_iff'.1 (support_mem _ x)).1
  exact (hK.isEilenbergMacLaneSpaceOne_orderComplex (isPosetCovering_universalPoset C)
    x).isAspherical

end PathConnected

/-! ### General complexes -/

/-- **The path components of a cubical complex with flag links** are cubical complexes with flag
links. -/
theorem HasFlagLinks.exists_homeomorph_pathComponent (hK : K.HasFlagLinks) (x : K.Realization) :
    ∃ (W : Type u) (L : CubicalComplex W), L.HasFlagLinks ∧
      Nonempty (L.Realization ≃ₜ pathComponent x) := by
  classical
  obtain ⟨S, hl, hu, ⟨e⟩⟩ := TopComb.exists_homeomorph_pathComponent x
  have hf := isPosetCovering_subtypeVal hl hu
  exact ⟨_, CubicalComplex.covering hf, HasFlagLinks.covering hf hK,
    ⟨(Nerve.orderComplexHomeomorphOfOrderIso (coveringCellEquiv hf)).symm.trans e⟩⟩

/-- The path components of a cubical complex with flag links are aspherical. -/
theorem HasFlagLinks.isAspherical_pathComponent (hK : K.HasFlagLinks) (x : K.Realization) :
    IsAspherical (pathComponent x) ⟨x, mem_pathComponent_self x⟩ := by
  obtain ⟨W, L, hL, ⟨e⟩⟩ := hK.exists_homeomorph_pathComponent x
  have : PathConnectedSpace (pathComponent x) :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  have : PathConnectedSpace L.Realization := e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact (hL.isAspherical (e.symm ⟨x, mem_pathComponent_self x⟩)).of_homotopyEquiv
    e.toHomotopyEquiv _

/-- **The higher homotopy groups of a cubical complex with flag links are trivial**, at every
point. The complex may have several path components. -/
theorem HasFlagLinks.subsingleton_homotopyGroup (hK : K.HasFlagLinks) (x : K.Realization)
    (n : ℕ) : Subsingleton (π_ (n + 2) K.Realization x) :=
  (subsingleton_homotopyGroup_pathComponent_iff x n).1
    ((hK.isAspherical_pathComponent x).subsingleton_homotopyGroup n)

/-- **The fundamental group of a cubical complex with flag links is torsion-free.** -/
theorem HasFlagLinks.eq_one_of_isOfFinOrder (hK : K.HasFlagLinks) {x : K.Realization}
    {g : FundamentalGroup K.Realization x} (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨W, L, hL, ⟨e⟩⟩ := hK.exists_homeomorph_pathComponent x
  have : PathConnectedSpace (pathComponent x) :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  have : PathConnectedSpace L.Realization := e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨C, -⟩ := (mem_orderComplex_iff'.1
    (support_mem _ (e.symm ⟨x, mem_pathComponent_self x⟩))).1
  exact eq_one_of_isOfFinOrder_of_pathComponent e.symm
    (fun _ h => hL.eq_one_of_isOfFinOrder_orderComplex (isPosetCovering_universalPoset C) h) hg

end TopComb.CubeComplexes.CubicalComplex
