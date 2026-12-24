module

public import TopComb.Hom.Bridge
public import TopComb.Hom.CWStructure
public import TopComb.Morse.RegularComplex
public import TopComb.Morse.Wedge

/-!
# Acyclic matchings on complexes of products of simplices

Let `K : ProductComplex V W` be a complex of products of simplices, for finite `V` and `W`. Its
cells form the poset `K`, and its space `K.pointSet` is a regular CW complex with these cells. The
main theorem of discrete Morse theory applies to matchings on the poset `K` directly.

* `ProductComplex.cellPosetIso`: the poset `K` is isomorphic to the poset of the cells of the CW
  complex `K.pointSet`, and `ProductComplex.dim_cellPosetIso`: the dimensions agree.
* `ProductComplex.nonempty_homotopyEquiv_sphereBouquet`: if an acyclic matching on `K` has a
  critical vertex and all other critical cells have dimension `d`, the space is homotopy equivalent
  to a wedge of spheres of dimension `d`, one for each of these cells.
* `ProductComplex.collapsesTo`: an acyclic matching whose critical cells are the cells of a
  subcomplex `L` gives collapses of `K` to `L`.

This applies to Hom complexes, whose cells form the poset `homCells r s`.
-/

@[expose] public section

noncomputable section

open Topology Finset
open scoped ContinuousMap

namespace TopComb.ProductComplex

open CellPoset

universe u

section Cells

variable {V W : Type u} [Fintype V] [Fintype W]

/-- A cell of `K` as a cell of the CW complex `K.pointSet`. -/
def toCellPoset (K : ProductComplex V W) (η : K) : CellPoset K.pointSet :=
  ⟨dim η.1, (⟨η.1, η.2, rfl⟩ : K.Cell _)⟩

@[simp] theorem dim_toCellPoset {K : ProductComplex V W} (η : K) :
    (toCellPoset K η).dim = dim η.1 := rfl

theorem closedCell_toCellPoset {K : ProductComplex V W} (η : K) :
    (toCellPoset K η).closedCell = cellSet η.1 :=
  closedCell_eq (j := id) .id (Set.image_id _) (⟨η.1, η.2, rfl⟩ : K.Cell _)

omit [Fintype V] in
/-- The closed cells are ordered like the cells. -/
theorem cellSet_subset_cellSet_iff {η θ : V → NonemptyFinset W} : cellSet η ⊆ cellSet θ ↔ η ≤ θ :=
  ⟨fun h v w hw => (h (openCellSet_subset_cellSet _ (uniform_mem_openCellSet η))).2.2 v w
    (((uniform_mem_openCellSet η).2.2 v w).mpr hw), cellSet_mono⟩

/-- The poset of the cells of a complex of products of simplices is the poset of the cells of the CW
complex `K.pointSet`. -/
def cellPosetIso (K : ProductComplex V W) : K ≃o CellPoset K.pointSet where
  toFun := toCellPoset K
  invFun x := ⟨(show K.Cell x.dim from x.cell).1, (show K.Cell x.dim from x.cell).2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨n, η, hη, rfl⟩
    rfl
  map_rel_iff' := by
    intro η θ
    refine le_iff_of_isRegularCW.trans ?_
    change (toCellPoset K η).closedCell ⊆ (toCellPoset K θ).closedCell ↔ _
    rw [closedCell_toCellPoset, closedCell_toCellPoset, cellSet_subset_cellSet_iff]
    rfl

theorem dim_cellPosetIso {K : ProductComplex V W} (η : K) :
    (cellPosetIso K η).dim = dim η.1 := rfl

theorem dim_cellPosetIso_symm {K : ProductComplex V W} (x : CellPoset K.pointSet) :
    dim ((cellPosetIso K).symm x).1 = x.dim := by
  rw [← dim_cellPosetIso, OrderIso.apply_symm_apply]

/-- **Collapses.** Let `L` be a subcomplex of `K`. An acyclic matching on the cells of `K` whose
critical cells are the cells of `L` gives collapses of `K` to `L`. -/
theorem collapsesTo {K L : ProductComplex V W} (h : L ≤ K) {M : PosetMatching K} (hM : M.IsAcyclic)
    (hL : ∀ η : K, η ∈ M.critical ↔ η.1 ∈ L) :
    CellPoset.CollapsesTo (⊤ : RelCWComplex.Subcomplex K.pointSet) (toSubcomplex h) := by
  let e := (cellPosetIso K).symm
  refine (hM.comap e.toOrderEmbedding).collapsesTo
    (fun a ha => isRegularPair_of_isRegularCW (PosetMatching.covBy_up _ ha)) (Set.ext fun x => ?_)
  rw [PosetMatching.mem_critical_comap_orderIso, hL]
  rfl

end Cells

section Wedge

variable {V W : Type} [Fintype V] [Fintype W] {K : ProductComplex V W}

/-- **Wedges of spheres.** Let `M` be an acyclic matching on the cells of `K` with a critical vertex
`v` such that all other critical cells have dimension `d`. Then the space of `K` is homotopy
equivalent to a wedge of spheres of dimension `d`, one for each critical cell different from `v`. -/
theorem nonempty_homotopyEquiv_sphereBouquet {M : PosetMatching K} (hM : M.IsAcyclic) {v : K}
    (hv : v ∈ M.critical) (hv₀ : dim v.1 = 0) (d : ℕ)
    (hd : ∀ η ∈ M.critical, η ≠ v → dim η.1 = d) :
    Nonempty (K.pointSet ≃ₕ
      TopCat.sphereBouquet (Nat.card {η // η ∈ M.critical ∧ η ≠ v}) d) := by
  let e := (cellPosetIso K).symm
  let N := M.comap e.toOrderEmbedding
  have hcrit : ∀ x, x ∈ N.critical ↔ e x ∈ M.critical := fun x =>
    PosetMatching.mem_critical_comap_orderIso e
  have hev : e (cellPosetIso K v) = v := OrderIso.symm_apply_apply _ v
  obtain ⟨f⟩ := PosetMatching.IsAcyclic.nonempty_homotopyEquiv_sphereWedge (M := N)
    (hM.comap e.toOrderEmbedding)
    (fun a ha => isRegularPair_of_isRegularCW (PosetMatching.covBy_up _ ha))
    (v := cellPosetIso K v) ((hcrit _).mpr (hev.symm ▸ hv)) hv₀ d fun x hx hxv => by
      rw [← dim_cellPosetIso_symm]
      exact hd _ ((hcrit x).mp hx) fun h => hxv (e.injective (h.trans hev.symm))
  let c : {x // x ∈ N.critical ∧ x ≠ cellPosetIso K v} ≃ {η // η ∈ M.critical ∧ η ≠ v} :=
    e.toEquiv.subtypeEquiv fun x => and_congr (hcrit x)
      (not_congr ⟨fun h => h ▸ hev, fun h => e.injective (Eq.trans h hev.symm)⟩)
  obtain ⟨g⟩ := nonempty_homeomorph_sphereBouquet {x // x ∈ N.critical ∧ x ≠ cellPosetIso K v} d
  rw [Nat.card_congr c] at g
  exact ⟨f.trans g.toHomotopyEquiv⟩

/-- The same for the realization of the order complex of the poset of cells, the barycentric
subdivision. -/
theorem nonempty_homotopyEquiv_sphereBouquet_orderComplex {M : PosetMatching K} (hM : M.IsAcyclic)
    {v : K} (hv : v ∈ M.critical) (hv₀ : dim v.1 = 0) (d : ℕ)
    (hd : ∀ η ∈ M.critical, η ≠ v → dim η.1 = d) :
    Nonempty ((TauCeti.AbstractSimplicialComplex.orderComplex K).Realization ≃ₕ
      TopCat.sphereBouquet (Nat.card {η // η ∈ M.critical ∧ η ≠ v}) d) := by
  obtain ⟨f⟩ := nonempty_homotopyEquiv_sphereBouquet hM hv hv₀ d hd
  exact ⟨(realizationHomeomorph K).toHomotopyEquiv.trans f⟩

end Wedge

end TopComb.ProductComplex
