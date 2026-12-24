module

public import TopComb.CW.CollapseWedge
public import TopComb.Morse.SimplicialRealization

/-!
# A simplicial complex that is contractible after removing some facets

Let `K` be an abstract simplicial complex and `F j`, `j ∈ J`, different maximal faces of `K`. If the
complex `L` that remains after the removal of these faces is contractible, then `K` is homotopy
equivalent to the wedge of the spheres `S^{dim F j}`
(`Nerve.nonempty_homotopyEquiv_sphereWedge_of_removed_facets`). The complexes need not be finite.
The same for a complex `K` and a family of its maximal faces is
`Nerve.nonempty_homotopyEquiv_sphereWedge_of_removeFacets`, and the version for regular CW complexes
is `CellPoset.nonempty_homotopyEquiv_sphereWedge_of_removed`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, pp. 341–344.
-/

@[expose] public section

open Set Topology Topology.RelCWComplex Topology.RelCWComplex.Subcomplex
open TauCeti.SetLike AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb

namespace CellPoset

variable {P J X : Type u} [PartialOrder P] [TopologicalSpace X] [T2Space X] {C : Set X}
  [CWComplex C] (e : P ≃o CellPoset C) {f : J → P} (hmax : ∀ j, IsMax (f j))

/-- The subcomplex that remains if the open cells of some maximal elements of the face poset are
removed. -/
def removedSubcomplex : Subcomplex C :=
  subcomplex {x | e.symm x ∉ range f} fun x y hyx hx => by
    rintro ⟨j, hj⟩
    exact hx ⟨j, (hmax j).eq_of_le (hj.trans_le (e.symm.monotone hyx))⟩

theorem mem_cells_removedSubcomplex {x : CellPoset C} :
    x ∈ cells (removedSubcomplex e hmax) ↔ e.symm x ∉ range f := Iff.rfl

/-- **Removing maximal cells.** If a regular CW complex is contractible after the removal of the
open cells `f j`, `j ∈ J`, which are maximal in the face poset, then it is homotopy equivalent to
the wedge of the spheres `S^{dim f j}`. -/
theorem nonempty_homotopyEquiv_sphereWedge_of_removed (hf : Function.Injective f)
    [ContractibleSpace (removedSubcomplex e hmax)] :
    Nonempty (C ≃ₕ TopCat.sphereWedge.{u} fun j => (e (f j)).dim) := by
  refine nonempty_homotopyEquiv_sphereWedge_of_contractible (fun j => (e (f j)).dim)
    (fun j => (e (f j)).cell) (removedSubcomplex e hmax) ?_ ?_ ?_
  · intro j k h
    exact hf (e.injective (sigmaEquiv.injective h))
  · intro n c
    change ¬ (⟨n, c⟩ : CellPoset C) ∈ cells (removedSubcomplex e hmax) ↔ _
    rw [mem_cells_removedSubcomplex, not_not]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, congrArg sigmaEquiv ((congrArg e hj).trans (e.apply_symm_apply ⟨n, c⟩))⟩
    · rintro ⟨j, h⟩
      have : e (f j) = ⟨n, c⟩ := sigmaEquiv.injective h
      exact ⟨j, by rw [← this, e.symm_apply_apply]⟩
  · intro j p hp
    have hC : p ∈ C := closedCell_subset_complex _ _ (cellFrontier_subset_closedCell _ _ hp)
    obtain h | ⟨y, hy⟩ := (mem_iff (C := C) (D := ∅)).mp hC
    · exact h.elim
    · have hlt : y < e (f j) := lt_of_frontier ⟨p, hy, hp⟩
      refine mem_subcomplex_iff.mpr (Or.inr ⟨y, ?_, hy⟩)
      rintro ⟨k, hk⟩
      have hlt' : e.symm y < f j := e.symm_apply_lt.mpr hlt
      exact hlt'.not_isMax (hk ▸ hmax k)

end CellPoset

namespace Nerve

open CellPoset

/-- **Removing facets.** Let `L ≤ K` be abstract simplicial complexes such that the faces of `K`
outside `L` are the faces `F j`, `j ∈ J`, and no `F j` is contained in another `F k`. If `L` is
contractible, then `K` is homotopy equivalent to a wedge of spheres, one of dimension `dim F j` for
every `j`. -/
theorem nonempty_homotopyEquiv_sphereWedge_of_removed_facets {ι J : Type u}
    {K L : PreAbstractSimplicialComplex ι} (F : J → Finset ι)
    (hmax : ∀ j k, F j ⊆ F k → j = k) (hF : ∀ j, F j ∉ L)
    (hK : ∀ σ, σ ∈ K ↔ σ ∈ L ∨ ∃ j, σ = F j) [ContractibleSpace (Poly L)] :
    Nonempty (Poly K ≃ₕ TopCat.sphereWedge.{u} fun j => (F j).card - 1) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ := realizationCWComplex (⊤ : AbstractSimplicialComplex ι)
  let e := polyFaceEquiv (PreAbstractSimplicialComplex.le_top K)
  have := isRegularCW_polySubcomplex ⊤ K
  let f (j : J) : Face K := ⟨F j, (hK _).mpr (Or.inr ⟨j, rfl⟩)⟩
  have hf : Function.Injective f := fun j k h => hmax j k (congrArg Subtype.val h).subset
  have hfmax (j : J) : IsMax (f j) := fun σ hσ => by
    rcases (hK _).mp σ.2 with h | ⟨k, hk⟩
    · exact (hF j ((L.isRelLowerSet_faces h).2 hσ (K.isRelLowerSet_faces (f j).2).1)).elim
    · have hσ' : F j ⊆ F k := hk ▸ hσ
      obtain rfl := hmax j k hσ'
      exact hk.subset
  have hrange (σ : Face K) : σ ∉ range f ↔ σ.1 ∈ L := by
    refine ⟨fun h => ((hK _).mp σ.2).resolve_right fun ⟨j, hj⟩ => h ⟨j, Subtype.ext hj.symm⟩, ?_⟩
    rintro h ⟨j, rfl⟩
    exact hF j h
  have hT : (removedSubcomplex e hfmax : Set (Realization ⊤)) = poly ⊤ L := by
    ext p
    rw [mem_subcomplex_iff, mem_poly]
    constructor
    · rintro (h | ⟨x, hx, hp⟩)
      · exact h.elim
      · obtain ⟨σ, rfl⟩ := e.surjective x
        rw [mem_cells_removedSubcomplex, OrderIso.symm_apply_apply, hrange] at hx
        have hp : p.1.support = σ.1 := (openCell_ofFace ⊤ _).subset hp
        exact hp ▸ hx
    · intro hp
      let σ : Face K := ⟨p.1.support, (hK _).mpr (Or.inl hp)⟩
      refine Or.inr ⟨e σ, ?_, (openCell_ofFace ⊤ _).superset rfl⟩
      rw [mem_cells_removedSubcomplex, OrderIso.symm_apply_apply, hrange]
      exact hp
  have : ContractibleSpace (removedSubcomplex e hfmax) := (Homeomorph.setCongr hT).contractibleSpace
  obtain ⟨g⟩ := nonempty_homotopyEquiv_sphereWedge_of_removed e hfmax hf
  exact ⟨(Homeomorph.setCongr (coe_polySubcomplex ⊤ K)).symm.toHomotopyEquiv.trans g⟩

/-- The complex that remains after the removal of some maximal faces. -/
def removeFacets {ι J : Type*} (K : PreAbstractSimplicialComplex ι) (F : J → Finset ι)
    (hmax : ∀ j, ∀ σ ∈ K, F j ⊆ σ → σ = F j) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ K ∧ ∀ j, σ ≠ F j}
  isRelLowerSet_faces σ hσ := ⟨(K.isRelLowerSet_faces hσ.1).1, fun _ hτ hne =>
    ⟨(K.isRelLowerSet_faces hσ.1).2 hτ hne, fun j hj =>
      hσ.2 j (hmax j σ hσ.1 (hj ▸ hτ))⟩⟩

theorem mem_removeFacets {ι J : Type*} {K : PreAbstractSimplicialComplex ι} {F : J → Finset ι}
    {hmax : ∀ j, ∀ σ ∈ K, F j ⊆ σ → σ = F j} {σ : Finset ι} :
    σ ∈ removeFacets K F hmax ↔ σ ∈ K ∧ ∀ j, σ ≠ F j := Iff.rfl

/-- **Removing facets.** If `F j`, `j ∈ J`, are different maximal faces of `K`, and `K` is
contractible after the removal of these faces, then `K` is homotopy equivalent to a wedge of
spheres, one of dimension `dim F j` for every `j`. -/
theorem nonempty_homotopyEquiv_sphereWedge_of_removeFacets {ι J : Type u}
    {K : PreAbstractSimplicialComplex ι} (F : J → Finset ι) (hinj : Function.Injective F)
    (hF : ∀ j, F j ∈ K) (hmax : ∀ j, ∀ σ ∈ K, F j ⊆ σ → σ = F j)
    [ContractibleSpace (Poly (removeFacets K F hmax))] :
    Nonempty (Poly K ≃ₕ TopCat.sphereWedge.{u} fun j => (F j).card - 1) := by
  refine nonempty_homotopyEquiv_sphereWedge_of_removed_facets (L := removeFacets K F hmax) F
    (fun j k h => hinj (hmax j _ (hF k) h).symm) (fun j h => h.2 j rfl) fun σ => ?_
  rw [mem_removeFacets]
  constructor
  · intro h
    by_cases hj : ∃ j, σ = F j
    · exact Or.inr hj
    · exact Or.inl ⟨h, not_exists.mp hj⟩
  · rintro (h | ⟨j, rfl⟩)
    exacts [h.1, hF j]

end Nerve

end TopComb
