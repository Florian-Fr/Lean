module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TopComb.CW.FacePosetExamples
public import TopComb.Morse.RegularComplex
public import TopComb.Morse.Simplicial
public import TopComb.Nerve.Polyhedron

@[expose] public section

/-!
# Discrete Morse theory for simplicial complexes

Let `K` be a finite simplicial complex, given as a `PreAbstractSimplicialComplex`, and `M` an
acyclic matching on its face poset `Face K`. The realization of `K` is homotopy equivalent to a CW
complex with exactly one `m`-cell for each critical face with `m + 1` vertices
(`TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_poly`).

The realization is a regular CW complex, and its poset of cells is the face poset of `K`
(`TopComb.CellPoset.faceEquiv`), so this is an instance of the theorem for regular CW complexes. If
the critical faces form a subcomplex, there is a simplicial collapse
(`TopComb.PosetMatching.collapsesTo_of_critical_eq`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 11.13, p. 189.
-/

open Set Metric Topology Topology.RelCWComplex TauCeti.SetLike
open AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

universe u

namespace CellPoset

section Subcomplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- The cells of a subcomplex `E`, as a CW complex, are the cells of `C` in `E`, with the induced
order. -/
def subcomplexCellsEquiv (E : Subcomplex C) : CellPoset (E : Set X) ≃o cells E where
  toFun x := ⟨⟨x.dim, x.cell.1⟩, x.cell.2⟩
  invFun x := ⟨x.1.dim, ⟨x.1.cell, x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    have hmeets : ∀ x y : CellPoset (E : Set X), x.Meets y ↔
        Meets (C := C) ⟨x.dim, x.cell.1⟩ ⟨y.dim, y.cell.1⟩ := fun x y => by
      simp only [Meets, openCell, closedCell, Subcomplex.openCell_eq, Subcomplex.closedCell_eq]
    constructor
    · intro h
      have key : ∀ z : CellPoset C, (h : z ≤ ⟨y.dim, y.cell.1⟩) → ∃ hz : z ∈ cells E,
          (⟨z.dim, ⟨z.cell, hz⟩⟩ : CellPoset (E : Set X)) ≤ y := by
        intro z hz
        induction (show Relation.ReflTransGen Meets z _ from hz) using
          Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨y.cell.2, le_rfl⟩
        | head h₁ h₂ ih =>
          obtain ⟨hz', hle⟩ := ih h₂
          have hzE := isLowerSet_cells E h₁.le hz'
          exact ⟨hzE, (Meets.le ((hmeets _ _).mpr h₁)).trans hle⟩
      exact (key _ h).2
    · intro h
      induction (show Relation.ReflTransGen Meets x y from h) with
      | refl => exact le_rfl
      | tail h₁ h₂ ih => exact (ih h₁).trans (Meets.le ((hmeets _ _).mp h₂))

end Subcomplex

section Realization

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

attribute [local instance] realizationCWComplex

/-- The cell of the realization of `K` for a face of `K`. -/
noncomputable def ofFace (σ : Face K.toPreAbstractSimplicialComplex) :
    CellPoset (univ : Set K.Realization) :=
  ⟨σ.1.card - 1, (realizationCellEquiv K _).symm ⟨σ, by
    have := Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1
    omega⟩⟩

/-- The open cell of a face consists of the points with this support. -/
theorem openCell_ofFace (σ : Face K.toPreAbstractSimplicialComplex) :
    (ofFace K σ).openCell = {x : K.Realization | x.1.support = σ.1} :=
  openCell_realizationCellEquiv_symm K _

/-- The closed cell of a face consists of the points whose support is contained in the face. -/
theorem closedCell_ofFace (σ : Face K.toPreAbstractSimplicialComplex) :
    (ofFace K σ).closedCell = {x : K.Realization | x.1.support ⊆ σ.1} :=
  closedCell_realizationCellEquiv_symm K _

/-- The dimension of a face is the number of its vertices minus `1`. -/
theorem dim_ofFace (σ : Face K.toPreAbstractSimplicialComplex) :
    (ofFace K σ).dim = σ.1.card - 1 := rfl

/-- The order of the cells is the inclusion of the faces. -/
theorem ofFace_le_ofFace {σ τ : Face K.toPreAbstractSimplicialComplex} :
    ofFace K σ ≤ ofFace K τ ↔ σ ≤ τ := by
  have := CW.isRegularCW_simplicialRealization K
  rw [le_iff_of_isRegularCW, closedCell_ofFace, closedCell_ofFace]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (ofFace K σ).openCell_nonempty
    rw [openCell_ofFace] at hx
    have hx : x.1.support = σ.1 := hx
    have hxτ : x.1.support ⊆ τ.1 := h (show x.1.support ⊆ σ.1 from hx.le)
    rw [hx] at hxτ
    exact hxτ
  · exact fun h x hx => Finset.Subset.trans hx h

/-- **The cells of the realization of a simplicial complex are its faces.** The poset of cells of
the realization of `K` is isomorphic to the face poset of `K`. A face with `m + 1` vertices is a
cell of dimension `m`. -/
noncomputable def faceEquiv :
    Face K.toPreAbstractSimplicialComplex ≃o CellPoset (univ : Set K.Realization) where
  toEquiv := Equiv.ofBijective (ofFace K) ⟨fun _ _ h => le_antisymm ((ofFace_le_ofFace K).mp h.le)
    ((ofFace_le_ofFace K).mp h.ge), fun ⟨n, c⟩ => by
      obtain ⟨⟨σ, h⟩, rfl⟩ := (realizationCellEquiv K n).symm.surjective c
      obtain rfl : n = σ.1.card - 1 := by omega
      exact ⟨σ, rfl⟩⟩
  map_rel_iff' := ofFace_le_ofFace K

variable (P : PreAbstractSimplicialComplex ι)

/-- The cells of the faces in `P` form a lower set. -/
theorem isLowerSet_faceEquiv_symm_mem :
    IsLowerSet {x : CellPoset (univ : Set K.Realization) | ((faceEquiv K).symm x).1 ∈ P} :=
  fun _ y h hx => (P.isRelLowerSet_faces hx).2 ((faceEquiv K).symm.monotone h)
    (K.isRelLowerSet_faces ((faceEquiv K).symm y).2).1

/-- The part of the realization of `K` that is spanned by the faces of `K` in `P`, as a subcomplex
of the realization of `K`. -/
noncomputable def polySubcomplex : Subcomplex (univ : Set K.Realization) :=
  subcomplex _ (isLowerSet_faceEquiv_symm_mem K P)

/-- A cell belongs to the subcomplex given by `P` if and only if its face belongs to `P`. -/
theorem mem_cells_polySubcomplex {x : CellPoset (univ : Set K.Realization)} :
    x ∈ cells (polySubcomplex K P) ↔ ((faceEquiv K).symm x).1 ∈ P := Iff.rfl

/-- The subcomplex given by `P` is the set of the points whose support is a face of `P`. -/
theorem coe_polySubcomplex : (polySubcomplex K P : Set K.Realization) = poly K P := by
  ext p
  rw [mem_subcomplex_iff, mem_poly]
  constructor
  · rintro (h | ⟨x, hx, hp⟩)
    · exact h.elim
    · obtain ⟨σ, rfl⟩ := (faceEquiv K).surjective x
      rw [mem_cells_polySubcomplex, OrderIso.symm_apply_apply] at hx
      have hp : p.1.support = σ.1 := (openCell_ofFace K σ).subset hp
      exact hp ▸ hx
  · intro hp
    let σ : Face K.toPreAbstractSimplicialComplex := ⟨p.1.support, support_mem K p⟩
    refine Or.inr ⟨faceEquiv K σ, ?_, (openCell_ofFace K σ).superset rfl⟩
    rw [mem_cells_polySubcomplex, OrderIso.symm_apply_apply]
    exact hp

variable {K P} (hP : P ≤ K.toPreAbstractSimplicialComplex)

/-- The cells of the realization of a subcomplex `P` of `K` are the faces of `P`. -/
noncomputable def polyFaceEquiv :
    Face P ≃o CellPoset (polySubcomplex K P : Set K.Realization) :=
  OrderIso.trans
    { toFun := fun σ => ⟨faceEquiv K ⟨σ.1, hP σ.2⟩, by
        rw [mem_cells_polySubcomplex, OrderIso.symm_apply_apply]
        exact σ.2⟩
      invFun := fun x => ⟨((faceEquiv K).symm x.1).1, x.2⟩
      left_inv := fun σ => Subtype.ext
        (congrArg (fun τ : Face K.toPreAbstractSimplicialComplex => τ.1)
          ((faceEquiv K).symm_apply_apply ⟨σ.1, hP σ.2⟩))
      right_inv := fun x => Subtype.ext ((faceEquiv K).apply_symm_apply x.1)
      map_rel_iff' := (faceEquiv K).le_iff_le }
    (subcomplexCellsEquiv (polySubcomplex K P)).symm

/-- The dimension of the cell of a face is the number of its vertices minus `1`. -/
theorem dim_polyFaceEquiv (σ : Face P) : (polyFaceEquiv hP σ).dim = σ.1.card - 1 := rfl

variable (K P) in
/-- The realization of a subcomplex is a regular CW complex. -/
theorem isRegularCW_polySubcomplex : CW.IsRegularCW (polySubcomplex K P : Set K.Realization) where
  injOn n i := (CW.isRegularCW_simplicialRealization K).injOn n i.1

end Realization

end CellPoset

open CellPoset

/-- **Discrete Morse theory for simplicial complexes.** Let `K` be a finite simplicial complex and
`M` an acyclic matching on its nonempty faces. Then the realization of `K` is homotopy equivalent to
a finite CW complex whose `m`-cells are in bijection with the critical faces with `m + 1` vertices,
for every `m`. -/
theorem PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_poly {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) {M : PosetMatching (Face K)}
    (hM : M.IsAcyclic) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧ Nonempty (Nerve.Poly K ≃ₕ W) ∧
        ∀ m, Nonempty (RelCWComplex.cell (univ : Set W) m ≃
          {σ : Face K // σ ∈ M.critical ∧ σ.1.card = m + 1}) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ := realizationCWComplex (⊤ : AbstractSimplicialComplex ι)
  have hle : K ≤ (⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.le_top K
  let e := polyFaceEquiv hle
  have := isRegularCW_polySubcomplex ⊤ K
  have : _root_.Finite (Face K) := hK.to_subtype
  have : RelCWComplex.Finite
      (polySubcomplex ⊤ K : Set (⊤ : AbstractSimplicialComplex ι).Realization) :=
    finite_of_finite_cells (.of_equiv _ (e.toEquiv.trans sigmaEquiv))
  obtain ⟨W, _, _, _, hW, ⟨f⟩, hcell⟩ :=
    (hM.comap e.symm.toOrderEmbedding).exists_cwComplex_homotopyEquiv
      fun a ha => isRegularPair_of_isRegularCW (covBy_up _ ha)
  refine ⟨W, _, ‹_›, ‹_›, hW,
    ⟨(Homeomorph.setCongr (coe_polySubcomplex ⊤ K)).symm.toHomotopyEquiv.trans f⟩, fun m => ?_⟩
  refine ⟨(hcell m).some.trans (e.symm.toEquiv.subtypeEquiv fun x => ?_)⟩
  refine and_congr (mem_critical_comap_orderIso _) ?_
  obtain ⟨σ, rfl⟩ := e.surjective x
  have := Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1
  have h : e.symm (e σ) = σ := e.symm_apply_apply σ
  change (e σ).dim = m ↔ (e.symm (e σ)).1.card = m + 1
  rw [h, dim_polyFaceEquiv]
  omega

/-- The realization form of `PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_poly`, for an
abstract simplicial complex that contains all points of its vertex set. -/
theorem PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_realization {ι : Type u}
    {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {M : PosetMatching (Face K.toPreAbstractSimplicialComplex)} (hM : M.IsAcyclic) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧ Nonempty (K.Realization ≃ₕ W) ∧
        ∀ m, Nonempty (RelCWComplex.cell (univ : Set W) m ≃
          {σ : Face K.toPreAbstractSimplicialComplex // σ ∈ M.critical ∧ σ.1.card = m + 1}) := by
  obtain ⟨W, _, _, _, hW, ⟨f⟩, hcell⟩ := hM.exists_cwComplex_homotopyEquiv_poly hK
  exact ⟨W, _, ‹_›, ‹_›, hW, ⟨(Nerve.realizationHomeomorph K).toHomotopyEquiv.trans f⟩, hcell⟩

end TopComb
