module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
public import TopComb.Morse.Simplicial
public import TopComb.Morse.SimplicialRealization
public import TopComb.Shelling.HomotopyType
public import TopComb.Shelling.SimplicialComplex
public import TopComb.Trisp.CWComplex
public import TopComb.Trisp.GeneralizedSpace

@[expose] public section

/-!
# The realization of a shellable complex

The results of `TopComb.Shelling.HomotopyType` for the realizations of complexes with a shelling
that is not necessarily pure:

* for abstract simplicial complexes `K` (also those which do not contain all points of the vertex
  set): `K` without the spanning simplices is a collapsible complex
  (`TopComb.collapsible_nonspanningComplex`, `TopComb.contractibleSpace_nonspanningComplex`), and
  the space of `K` is homotopy equivalent to a wedge of spheres
  (`TopComb.IsNonpureShellable.exists_homotopyEquiv_sphereWedge`,
  `TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_poly`,
  `TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_realization`);
* for the realization of a nonsingular simplicial set `X`, for instance of the nerve of an acyclic
  category, with the poset `X.N` of the nondegenerate simplices (`TopComb.nFaceLabeling X`):
  `TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_nerve`;
* for generalized simplicial complexes `K`:
  `TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_space`,
  `TopComb.FaceLabeling.IsShelling.contractibleSpace_nonspanning_space`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 12.3, pp. 212–213.
-/

universe u v w

open Set Topology CategoryTheory Opposite
open scoped ContinuousMap Simplicial

namespace TopComb

/-! ### Abstract simplicial complexes -/

section Abstract

open TauCeti.SetLike AbstractSimplicialComplex PreAbstractSimplicialComplex PosetMatching

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {I : Type w} [LinearOrder I]
  {F : I → Face K} (hF : (faceLabeling K).IsShelling F)

/-- The subcomplex of the faces of `K` that are not spanning simplices of the shelling `F`. -/
def nonspanningComplex : PreAbstractSimplicialComplex ι where
  faces := {σ | ∃ h : σ ∈ K, ⟨σ, h⟩ ∉ (faceLabeling K).spanning F}
  isRelLowerSet_faces := by
    rintro σ ⟨h, hσ⟩
    refine ⟨(K.isRelLowerSet_faces h).1, fun τ hτ hne => ?_⟩
    exact ⟨(K.isRelLowerSet_faces h).2 hτ hne, hF.isLowerSet_compl_spanning (a := ⟨σ, h⟩) hτ hσ⟩

theorem mem_nonspanningComplex {σ : Finset ι} : σ ∈ nonspanningComplex hF ↔
    ∃ h : σ ∈ K, ⟨σ, h⟩ ∉ (faceLabeling K).spanning F := Iff.rfl

theorem nonspanningComplex_le : nonspanningComplex hF ≤ K := fun _ h => h.1

/-- The faces of the subcomplex, as a subset of the poset of the faces of `K`. -/
def nonspanningFaceIso :
    Face (nonspanningComplex hF) ≃o
      (((faceLabeling K).spanning F)ᶜ : Set (Face K)) where
  toFun σ := ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
  invFun σ := ⟨σ.1.1, σ.1.2, σ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **A shellable complex without its spanning simplices is collapsible.** It collapses to every
vertex of the first simplex of the shelling. -/
theorem collapsesTo_point_nonspanningComplex [_root_.Finite I] {j₀ : I} (h₀ : ∀ i, j₀ ≤ i) {v : ι}
    (hv : v ∈ (F j₀).1) : CollapsesTo (nonspanningComplex hF) (point v) := by
  have hvK : ({v} : Finset ι) ∈ K := (K.isRelLowerSet_faces (F j₀).2).2
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  let c : Face K := ⟨{v}, hvK⟩
  have hc : c ≤ F j₀ := Finset.singleton_subset_iff.mpr hv
  have hcs := hF.notMem_spanning_of_le h₀ hc
  have : _root_.Finite (Face K) := hF.finite
  have hfin : K.faces.Finite := Set.toFinite K.faces
  obtain ⟨M, hM, hcrit⟩ := hF.exists_isAcyclic h₀ hc (Finset.card_singleton v)
  have hinv : M.IsInvariant ((faceLabeling K).spanning F)ᶜ := fun a ha => by
    refine iff_of_true (fun h => ?_) fun h => ?_
    · exact (hcrit.superset (mem_insert_of_mem _ h)).2 (up_mem_upper ha)
    · exact (hcrit.superset (mem_insert_of_mem _ h)).1 ha
  refine collapsesTo_of_critical_eq
    ((hM.comap (OrderEmbedding.subtype (· ∈ ((faceLabeling K).spanning F)ᶜ))).comap
      (nonspanningFaceIso hF).toOrderEmbedding)
    (hfin.subset (nonspanningComplex_le hF)) (point_le_iff.mpr ⟨hvK, hcs⟩) fun σ => ?_
  rw [mem_critical_comap_orderIso, hinv.mem_critical_restrict, hcrit, mem_insert_iff,
    or_iff_left (nonspanningFaceIso hF σ).2, mem_point]
  exact Subtype.ext_iff

/-- **A nonempty shellable complex without its spanning simplices is collapsible.** -/
theorem collapsible_nonspanningComplex [_root_.Finite I] [Nonempty I] :
    Collapsible (nonspanningComplex hF) := by
  obtain ⟨j₀, h₀⟩ := Finite.exists_min (id : I → I)
  obtain ⟨v, hv⟩ := (faceLabeling K).vert_nonempty (F j₀)
  exact collapsible_iff.mpr ⟨v, collapsesTo_point_nonspanningComplex hF h₀ hv⟩

/-- The space of a nonempty shellable complex without its spanning simplices is contractible. -/
theorem contractibleSpace_nonspanningComplex [_root_.Finite I] [Nonempty I] :
    ContractibleSpace (Nerve.Poly (nonspanningComplex hF)) :=
  (collapsible_nonspanningComplex hF).contractibleSpace (PreAbstractSimplicialComplex.le_top _)

include hF in
/-- **The homotopy type of a shellable complex.** The space of a nonempty abstract simplicial
complex with a shelling, not necessarily pure, is homotopy equivalent to the wedge of the spheres
`S^{dim σ}` for the spanning simplices `σ`. -/
theorem FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_poly [_root_.Finite I]
    [Nonempty I] : Nonempty (Nerve.Poly K ≃ₕ
      TopCat.sphereWedge.{u} fun σ : (faceLabeling K).spanning F => σ.1.1.card - 1) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ := realizationCWComplex (⊤ : AbstractSimplicialComplex ι)
  let e := CellPoset.polyFaceEquiv (PreAbstractSimplicialComplex.le_top K)
  have := CellPoset.isRegularCW_polySubcomplex ⊤ K
  obtain ⟨f⟩ := hF.nonempty_homotopyEquiv_sphereWedge e fun σ => by
    have := Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1
    rw [CellPoset.dim_polyFaceEquiv, vert_faceLabeling]
    omega
  exact ⟨(Homeomorph.setCongr (CellPoset.coe_polySubcomplex ⊤ K)).symm.toHomotopyEquiv.trans f⟩

/-- The homotopy type of a shellable complex, for the realization of an abstract simplicial complex
that contains all points of its vertex set. -/
theorem FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_realization [_root_.Finite I]
    [Nonempty I] {K : AbstractSimplicialComplex ι} {F : I → Face K.toPreAbstractSimplicialComplex}
    (hF : (faceLabeling K.toPreAbstractSimplicialComplex).IsShelling F) :
    Nonempty (K.Realization ≃ₕ TopCat.sphereWedge.{u} fun σ :
      (faceLabeling K.toPreAbstractSimplicialComplex).spanning F => σ.1.1.card - 1) :=
  let ⟨f⟩ := hF.nonempty_homotopyEquiv_sphereWedge_poly
  ⟨(Nerve.realizationHomeomorph K).toHomotopyEquiv.trans f⟩

/-- **Shellable complexes are wedges of spheres.** The space of a nonempty shellable complex, not
necessarily pure, is homotopy equivalent to a wedge of finitely many spheres; the dimensions of the
spheres are dimensions of maximal simplices. -/
theorem IsNonpureShellable.exists_homotopyEquiv_sphereWedge (hK : IsNonpureShellable K)
    (hne : K.faces.Nonempty) : ∃ (J : Type u) (_ : _root_.Finite J) (dim : J → ℕ),
      (∀ j, ∃ σ : Face K, IsMax σ ∧ σ.1.card = dim j + 1) ∧
        Nonempty (Nerve.Poly K ≃ₕ TopCat.sphereWedge.{u} dim) := by
  obtain ⟨t, F, hF⟩ := isNonpureShellable_iff_isShellable.mp hK
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨j, -⟩ := hF.exists_le ⟨σ, hσ⟩
  have : Nonempty (Fin t) := ⟨j⟩
  have : _root_.Finite (Face K) := hF.finite
  refine ⟨_, inferInstance, _, ?_, hF.nonempty_homotopyEquiv_sphereWedge_poly⟩
  rintro ⟨σ, i, hi, rfl⟩
  refine ⟨F i, hF.isMax_iff.mpr ⟨i, rfl⟩, ?_⟩
  have := Finset.card_pos.mpr ((faceLabeling K).vert_nonempty (F i))
  exact (Nat.sub_add_cancel this).symm

end Abstract

/-! ### Nonsingular simplicial sets -/

section Nonsingular

open GluingData

/-- The simplices of gluing data are the nondegenerate simplices of its simplicial set. -/
noncomputable def GluingData.simplicesOrderIsoN (S : GluingData.{u}) : S.Simplices ≃o S.toSSet.N :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun x : S.Simplices => SSet.N.mk (ofSimplex x.2) (ofSimplex_mem_nonDegenerate x.2))
    fun _ y => SSet.N.le_iff_exists_mono.trans (exists_congr fun f => exists_congr fun _ =>
      (Eq.congr_left (toSSet_map_ofSimplex f y.2)).trans ofSimplex_injective.eq_iff)) fun x => by
    obtain ⟨n, ⟨y, hy⟩, rfl⟩ := x.mk_surjective
    obtain ⟨s, rfl⟩ := (mem_nonDegenerate_iff y).mp hy
    exact ⟨⟨n, s⟩, rfl⟩

/-- The nondegenerate simplices of a trisp are the simplices of its gluing data. -/
noncomputable def nOrderIsoSimplices (X : SSet.{u}) [IsTrisp X] :
    X.N ≃o (gluingData X).Simplices :=
  OrderIso.symm (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun x : (gluingData X).Simplices => SSet.N.mk (val x.2) (val_mem_nonDegenerate x.2))
    fun _ y => SSet.N.le_iff_exists_mono.trans (exists_congr fun f => exists_congr fun _ =>
      (Eq.congr_left (val_face f y.2).symm).trans val_injective.eq_iff)) fun x => by
    obtain ⟨n, ⟨y, hy⟩, rfl⟩ := x.mk_surjective
    exact ⟨⟨n, ofNonDegenerate y hy⟩, rfl⟩)

variable (X : SSet.{u}) [X.Nonsingular]

/-- The nondegenerate simplices of a nonsingular simplicial set, with their sets of vertices. -/
noncomputable def nFaceLabeling : FaceLabeling X.N (X _⦋0⦌) :=
  ((gluingData_isRegular_iff X).mpr inferInstance).forget.faceLabeling.transport
    (nOrderIsoSimplices X) ⟨val, val_injective⟩

theorem vert_nFaceLabeling_symm (y : (gluingData X).Simplices) :
    (nFaceLabeling X).vert ((nOrderIsoSimplices X).symm y) =
      (Finset.univ.map ⟨vertex y.2, (gluingData_isRegular_iff X).mpr inferInstance _ y.2⟩).map
        ⟨val, val_injective⟩ :=
  congrArg (fun z => (((gluingData_isRegular_iff X).mpr inferInstance).forget.vert z).map
    ⟨val, val_injective⟩) ((nOrderIsoSimplices X).apply_symm_apply y)

/-- The vertices of a nondegenerate simplex. -/
theorem coe_vert_nFaceLabeling (x : X.N) :
    ((nFaceLabeling X).vert x : Set (X _⦋0⦌)) = range (vertexAt x.simplex) := by
  obtain ⟨y, rfl⟩ := (nOrderIsoSimplices X).symm.surjective x
  rw [vert_nFaceLabeling_symm, Finset.coe_map, Finset.coe_map, Finset.coe_univ, image_univ,
    ← range_comp]
  exact congrArg range (funext fun i => val_vertex y.2 i)

/-- A nondegenerate simplex of dimension `n` has `n + 1` vertices. -/
theorem card_vert_nFaceLabeling (x : X.N) : ((nFaceLabeling X).vert x).card = x.dim + 1 := by
  obtain ⟨y, rfl⟩ := (nOrderIsoSimplices X).symm.surjective x
  rw [vert_nFaceLabeling_symm, Finset.card_map, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- The cells of the realization of a simplicial set are the nondegenerate simplices. -/
noncomputable def nOrderIsoCellPoset : X.N ≃o CellPoset (univ : Set |X|) :=
  (simplicesOrderIsoFacePoset X).trans (CellPoset.facePosetEquiv (|X| : Type u)).symm

theorem nOrderIsoCellPoset_apply (x : X.N) :
    nOrderIsoCellPoset X x = ⟨x.dim, ⟨x.simplex, x.nonDegenerate⟩⟩ := by
  refine (CellPoset.facePosetEquiv (|X| : Type u)).symm_apply_eq.mpr (Subtype.ext ?_)
  exact (closedCell_realization (X := X) ⟨x.simplex, x.nonDegenerate⟩).symm

theorem dim_nOrderIsoCellPoset (x : X.N) :
    (nOrderIsoCellPoset X x).dim + 1 = ((nFaceLabeling X).vert x).card := by
  rw [nOrderIsoCellPoset_apply, card_vert_nFaceLabeling]

/-- **The homotopy type of a shellable complex, for simplicial sets.** If the nondegenerate
simplices of a nonsingular simplicial set `X` have a shelling, not necessarily pure, then the
realization of `X` is homotopy equivalent to the wedge of the spheres `S^{dim σ}` for the spanning
simplices `σ`. -/
theorem FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_nerve {I : Type w}
    [LinearOrder I] [_root_.Finite I] [Nonempty I] {F : I → X.N}
    (hF : (nFaceLabeling X).IsShelling F) :
    Nonempty (|X| ≃ₕ TopCat.sphereWedge.{u} fun σ : (nFaceLabeling X).spanning F => σ.1.dim) := by
  obtain ⟨f⟩ := hF.nonempty_homotopyEquiv_sphereWedge (nOrderIsoCellPoset X)
    (dim_nOrderIsoCellPoset X)
  have h : (fun σ : (nFaceLabeling X).spanning F => ((nFaceLabeling X).vert σ.1).card - 1) =
      fun σ => σ.1.dim := funext fun σ => by rw [card_vert_nFaceLabeling, Nat.add_sub_cancel]
  rw [h] at f
  exact ⟨(Homeomorph.Set.univ |X|).symm.toHomotopyEquiv.trans f⟩

end Nonsingular

/-! ### Generalized simplicial complexes -/

section Generalized

open GluingData GeneralizedComplex Convexity

variable {V : Type u} (K : GeneralizedComplex V)

instance GeneralizedComplex.nonsingular_toSSet_gluing [LinearOrder V] :
    K.gluing.toSSet.Nonsingular := nonsingular_toSSet_iff.mpr gluing_isRegular

/-- The poset of cells of the realization of a generalized simplicial complex with ordered
vertices. -/
noncomputable def GeneralizedComplex.cellOrderIsoCellPoset [LinearOrder V] :
    K.Cell ≃o CellPoset (univ : Set |K.gluing.toSSet|) :=
  (K.cellOrderIso.trans K.gluing.simplicesOrderIsoN).trans (nOrderIsoCellPoset _)

theorem GeneralizedComplex.dim_cellOrderIsoCellPoset [LinearOrder V] (σ : K.Cell) :
    (K.cellOrderIsoCellPoset σ).dim + 1 = (K.vert σ).card := by
  rw [cellOrderIsoCellPoset, OrderIso.trans_apply, nOrderIsoCellPoset_apply]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr (K.vert_nonempty σ))

/-- The space of a generalized simplicial complex with ordered vertices is the realization of a
simplicial set. -/
noncomputable def GeneralizedComplex.realizationHomeomorph [LinearOrder V] :
    |K.gluing.toSSet| ≃ₜ K.Space :=
  K.gluing.realizationHomeomorph.symm.trans (spaceHomeomorph K)

theorem GeneralizedComplex.realizationHomeomorph_toTopObjMk [LinearOrder V] {n : ℕ}
    (s : K.gluing.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    K.realizationHomeomorph (SSet.toTopObjMk (ofSimplex s) t) =
      cellPoint (cell s).1 (t.map (enumEquiv (cell s))) := by
  rw [← realizationHomeomorph_point]
  exact (congrArg (spaceHomeomorph K) (Homeomorph.symm_apply_apply _ _)).trans
    (spaceHomeomorph_point s t)

/-- The closed cells of the realization are the closed simplices of the complex. -/
theorem GeneralizedComplex.image_closedCell_cellOrderIsoCellPoset [LinearOrder V] (σ : K.Cell) :
    K.realizationHomeomorph '' (K.cellOrderIsoCellPoset σ).closedCell = range (cellPoint σ) := by
  let s := (K.cellEquivSigma σ).2
  have h : (K.cellOrderIsoCellPoset σ).closedCell = range (SSet.toTopObjMk (ofSimplex s)) :=
    (congrArg CellPoset.closedCell (nOrderIsoCellPoset_apply _ _)).trans (closedCell_realization _)
  rw [h, ← range_comp]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (K.realizationHomeomorph_toTopObjMk s t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t.map (enumEquiv (cell s)).symm, (K.realizationHomeomorph_toTopObjMk s _).trans ?_⟩
    refine congrArg (cellPoint σ) ((StdSimplex.map_map _ _ _).trans ?_)
    exact (congrArg (fun g => t.map g) (funext (enumEquiv (cell s)).apply_symm_apply)).trans
      (StdSimplex.map_id t)

variable {K} {I : Type w} [LinearOrder I] [_root_.Finite I] [Nonempty I] {F : I → K.Cell}

/-- **The homotopy type of a shellable generalized complex.** The space of a nonempty generalized
simplicial complex with a shelling, not necessarily pure, is homotopy equivalent to the wedge of the
spheres `S^{dim σ}` for the spanning simplices `σ`. -/
theorem FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_space
    (hF : K.faceLabeling.IsShelling F) : Nonempty (K.Space ≃ₕ
      TopCat.sphereWedge.{u} fun σ : K.faceLabeling.spanning F => (K.vert σ.1).card - 1) := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨f⟩ := hF.nonempty_homotopyEquiv_sphereWedge K.cellOrderIsoCellPoset
    K.dim_cellOrderIsoCellPoset
  exact ⟨(K.realizationHomeomorph.symm.trans
    (Homeomorph.Set.univ |K.gluing.toSSet|).symm).toHomotopyEquiv.trans f⟩

/-- **A shellable generalized complex without the interiors of its spanning simplices is
contractible.** The subspace is the union of the closed simplices that are not spanning. -/
theorem FaceLabeling.IsShelling.contractibleSpace_nonspanning_space
    (hF : K.faceLabeling.IsShelling F) :
    ContractibleSpace (⋃ σ ∈ (K.faceLabeling.spanning F)ᶜ, range (cellPoint σ) : Set K.Space) := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  have h := hF.contractibleSpace_nonspanningSubcomplex K.cellOrderIsoCellPoset
    K.dim_cellOrderIsoCellPoset
  have h' : K.realizationHomeomorph ''
      (hF.nonspanningSubcomplex K.cellOrderIsoCellPoset : Set |K.gluing.toSSet|) =
        ⋃ σ ∈ (K.faceLabeling.spanning F)ᶜ, range (cellPoint σ) := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun σ hσ => ?_)
    · rintro _ ⟨p, hp, rfl⟩
      obtain h | ⟨x, hx, hp⟩ := CellPoset.mem_subcomplex_iff.mp hp
      · exact h.elim
      · obtain ⟨σ, rfl⟩ := K.cellOrderIsoCellPoset.surjective x
        rw [mem_cells_nonspanningSubcomplex, OrderIso.symm_apply_apply] at hx
        refine mem_iUnion₂.mpr ⟨σ, hx, ?_⟩
        rw [← K.image_closedCell_cellOrderIsoCellPoset]
        exact mem_image_of_mem _ (RelCWComplex.openCell_subset_closedCell _ _ hp)
    · rw [← K.image_closedCell_cellOrderIsoCellPoset]
      refine image_mono (CellPoset.closedCell_subset ?_)
      rwa [mem_cells_nonspanningSubcomplex, OrderIso.symm_apply_apply]
  exact (K.realizationHomeomorph.image _).trans (Homeomorph.setCongr h') |>.symm.contractibleSpace

end Generalized

end TopComb
