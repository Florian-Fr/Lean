module

public import TopComb.CW.FacePoset
public import TopComb.Morse.Main

@[expose] public section

/-!
# Discrete Morse theory for regular CW complexes

In a regular CW complex, for instance a polyhedral complex, each closed cell is a union of open
cells (`TopComb.CW.openCell_subset_closedCell_of_mem`). So the order of the cells is the inclusion
of the closed cells, and every pair of cells `a ⋖ b` is a regular pair. The theorems of
`TopComb.Morse.Main` hold for all acyclic matchings on the face poset `CW.FacePoset X`:

* `TopComb.CellPoset.facePosetEquiv`: the poset of cells is isomorphic to the face poset.
* `TopComb.PosetMatching.IsAcyclic.exists_cwComplex_homotopyEquiv_of_facePoset`: a finite regular CW
  complex `X` with an acyclic matching on its face poset is homotopy equivalent to a CW complex
  with one `m`-cell for each critical `m`-dimensional face.
* `TopComb.PosetMatching.IsAcyclic.collapsesTo_of_facePoset`: if the critical faces form a
  subcomplex, then `X` collapses to it.

The empty face is not an element of the face poset.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 11.13, p. 189.
-/

open Set Metric Topology Topology.RelCWComplex
open scoped ContinuousMap

namespace TopComb

universe u v

namespace PosetMatching

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] {M : PosetMatching Q}

/-- The lower elements of a matching that is transported along an isomorphism of posets. -/
theorem mem_lower_comap_orderIso (e : P ≃o Q) {x : P} :
    x ∈ (M.comap e.toOrderEmbedding).lower ↔ e x ∈ M.lower :=
  mem_lower_comap.trans (and_iff_left ⟨e.symm (M.up (e x)), e.apply_symm_apply _⟩)

/-- The critical elements of a matching that is transported along an isomorphism of posets. -/
theorem mem_critical_comap_orderIso (e : P ≃o Q) {x : P} :
    x ∈ (M.comap e.toOrderEmbedding).critical ↔ e x ∈ M.critical := by
  refine and_congr (not_congr (mem_lower_comap_orderIso e)) (not_congr ⟨?_, ?_⟩)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨e a, (mem_lower_comap_orderIso e).mp ha, (apply_up_comap ha).symm⟩
  · rintro ⟨a, ha, hax⟩
    have ha' : e.symm a ∈ (M.comap e.toOrderEmbedding).lower :=
      (mem_lower_comap_orderIso e).mpr (by rwa [e.apply_symm_apply])
    refine ⟨e.symm a, ha', e.injective ?_⟩
    refine (apply_up_comap ha').trans ?_
    rw [← hax]
    exact congrArg M.up (e.apply_symm_apply a)

end PosetMatching

namespace CellPoset

section Regular

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  [CW.IsRegularCW C]

/-- In a regular CW complex, a closed cell contains each open cell that it meets. -/
theorem Meets.openCell_subset {x y : CellPoset C} (h : x.Meets y) : x.openCell ⊆ y.closedCell := by
  obtain ⟨p, hp, hp'⟩ := h
  exact CW.openCell_subset_closedCell_of_mem hp hp'

/-- The order of the cells of a regular CW complex is the inclusion of the closed cells. -/
theorem le_iff_of_isRegularCW {x y : CellPoset C} : x ≤ y ↔ x.closedCell ⊆ y.closedCell :=
  le_iff_closedCell_subset fun _ _ h => h.openCell_subset

/-- In a regular CW complex, every pair of cells in the covering relation is a regular pair. -/
theorem isRegularPair_of_isRegularCW {a b : CellPoset C} (h : a ⋖ b) : IsRegularPair a b :=
  isRegularPair_of_covBy h (CW.IsRegularCW.injOn _ _) (CW.IsRegularCW.injOn _ _)
    fun _ h => h.openCell_subset

end Regular

section FacePoset

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [CW.IsRegularCW (univ : Set X)]

/-- **The poset of cells of a regular CW complex is its face poset.** A cell corresponds to its
closed cell. -/
noncomputable def facePosetEquiv : CellPoset (univ : Set X) ≃o CW.FacePoset X where
  toEquiv := sigmaEquiv.trans (CW.FacePoset.cellEquiv X)
  map_rel_iff' := le_iff_of_isRegularCW.symm

variable {X}

/-- The face that corresponds to a cell is its closed cell. -/
@[simp]
theorem coe_facePosetEquiv (x : CellPoset (univ : Set X)) : (facePosetEquiv X x).1 = x.closedCell :=
  rfl

/-- A cell and the corresponding face have the same dimension. -/
@[simp]
theorem dim_facePosetEquiv (x : CellPoset (univ : Set X)) : (facePosetEquiv X x).dim = x.dim :=
  CW.FacePoset.dim_mk x.cell

end FacePoset

end CellPoset

open CellPoset

namespace PosetMatching

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [CW.IsRegularCW (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
  {M : PosetMatching (CW.FacePoset X)}

/-- **Discrete Morse theory for regular CW complexes.** Let `X` be a finite regular CW complex, for
instance a polyhedral complex, and `M` an acyclic matching on its face poset. Then `X` is homotopy
equivalent to a finite CW complex whose `m`-cells are in bijection with the critical faces of
dimension `m`, for every `m`. -/
theorem IsAcyclic.exists_cwComplex_homotopyEquiv_of_facePoset (hM : M.IsAcyclic) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧ Nonempty (X ≃ₕ W) ∧
        ∀ m, Nonempty (RelCWComplex.cell (univ : Set W) m ≃
          {F : CW.FacePoset X // F ∈ M.critical ∧ F.dim = m}) := by
  obtain ⟨W, _, _, _, hW, ⟨e⟩, hcell⟩ :=
    (hM.comap (facePosetEquiv X).toOrderEmbedding).exists_cwComplex_homotopyEquiv
      fun a ha => isRegularPair_of_isRegularCW (covBy_up _ ha)
  refine ⟨W, _, ‹_›, ‹_›, hW, ⟨(Homeomorph.Set.univ X).symm.toHomotopyEquiv.trans e⟩, fun m => ?_⟩
  refine ⟨(hcell m).some.trans ((facePosetEquiv X).toEquiv.subtypeEquiv fun x => ?_)⟩
  exact and_congr (mem_critical_comap_orderIso _) (by rw [← dim_facePosetEquiv x]; rfl)

/-- **Acyclic matchings give collapses of regular CW complexes.** Let `X` be a finite regular CW
complex and `M` an acyclic matching on its face poset. If the critical faces are the closed cells of
a subcomplex `L`, then `X` collapses to `L`; in particular `L` is a strong deformation retract
(`CellPoset.CollapsesTo.deformsOnto`). -/
theorem IsAcyclic.collapsesTo_of_facePoset (hM : M.IsAcyclic) {L : Subcomplex (univ : Set X)}
    (hL : ∀ F : CW.FacePoset X, F ∈ M.critical ↔ F.1 ⊆ L) : CollapsesTo ⊤ L := by
  refine (hM.comap (facePosetEquiv X).toOrderEmbedding).collapsesTo
    (fun a ha => isRegularPair_of_isRegularCW (covBy_up _ ha)) (Set.ext fun x => ?_)
  rw [mem_critical_comap_orderIso, hL, coe_facePosetEquiv]
  refine ⟨closedCell_subset, fun h => ?_⟩
  obtain ⟨p, hp⟩ := x.openCell_nonempty
  exact (mem_cells_iff_of_mem_openCell hp).mpr (h (openCell_subset_closedCell _ _ hp))

end PosetMatching

end TopComb
