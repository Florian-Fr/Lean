module

public import TopComb.GCW.PrescribedFixedDegree.EquivariantCells
public import TauCeti.AlgebraicTopology.Homotopy.SphereWedge
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Cellular.Dimension

@[expose] public section

/-!
# Wedges of spheres permuted by a group

Let `G` be a group acting on a set `ι`. It acts on the wedge `⋁_ι Sⁿ` by permuting the spheres
(`TopComb.WedgeSpace`). For `n = m + 2` the integral homology in degree `n` is the permutation
module `ℤ[ι]` (`TopComb.wedgeHomologyBasis`,
`TopComb.map_smul_wedgeHomologyBasis_repr_symm`). If there is exactly one fixed index, the fixed
point set of the wedge is the sphere with this index (`TopComb.fixedPoints_wedgeSpace`).
-/

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex Set Metric TauCeti AlgebraicTopology
open scoped Pointwise Topology.Homotopy unitInterval

namespace TopComb

variable (G : Type) [Group G]

instance continuousConstSMul_punit : ContinuousConstSMul G PUnit.{1} :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

variable {G} in
/-- The translation by an element of the group, as a continuous map. -/
def constSMulMap (Y : Type) [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] (g : G) :
    C(Y, Y) := ⟨(g • ·), continuous_const_smul g⟩

variable {G} in
@[simp]
theorem constSMulMap_apply {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (g : G) (y : Y) : constSMulMap Y g y = g • y := rfl

/-- Cells attached to a point by the constant maps, with a given action on the set of cells. -/
def wedgeCells (ι : Type) [MulAction G ι] (n : ℕ) : EquivariantCells G PUnit.{1} n where
  ι := ι
  φ := sphereWedgeAttachingMap ι n
  smul_φ _ _ _ := rfl

/-- The wedge of `n`-spheres with a given index set `ι`, with the action of `G` which permutes the
spheres. -/
abbrev WedgeSpace (ι : Type) [MulAction G ι] (n : ℕ) : Type := (wedgeCells G ι n).Total

variable {G} {ι : Type} [MulAction G ι] {n : ℕ}

variable (G ι n) in
/-- The base point of the wedge. -/
def wedgeBase : WedgeSpace G ι n := sphereWedgeBase ι n

theorem wedgeBase_eq : wedgeBase G ι n = (wedgeCells G ι n).incl PUnit.unit :=
  sphereWedgeBase_def ι n

@[simp]
theorem smul_wedgeBase (g : G) : g • wedgeBase G ι n = wedgeBase G ι n := by
  rw [wedgeBase_eq, EquivariantCells.smul_incl]

variable (G n) in
/-- The sphere with index `i`, as a map from the cube. -/
def wedgeLoop (i : ι) : Ω^ (Fin n) (WedgeSpace G ι n) (wedgeBase G ι n) := sphereWedgeLoop ι n i

theorem wedgeLoop_apply (i : ι) (t : I^(Fin n)) :
    wedgeLoop G n i t = (wedgeCells G ι n).cellMap i ((diskHomeomorphCube n).symm t) :=
  sphereWedgeLoop_apply i t

theorem constSMulMap_wedgeBase (g : G) :
    constSMulMap (WedgeSpace G ι n) g (wedgeBase G ι n) = wedgeBase G ι n := smul_wedgeBase g

theorem map_smul_wedgeLoop (g : G) (i : ι) :
    GenLoop.map (constSMulMap (WedgeSpace G ι n) g) (constSMulMap_wedgeBase g) (wedgeLoop G n i) =
      wedgeLoop G n (g • i) := by
  ext t
  rw [GenLoop.map_apply, wedgeLoop_apply, wedgeLoop_apply]
  exact (wedgeCells G ι n).smul_cellMap g i _

theorem subsingleton_homotopyGroup_wedgeSpace {m k : ℕ} (hk : k < m + 2) :
    Subsingleton (HomotopyGroup (Fin k) (WedgeSpace G ι (m + 2)) (wedgeBase G ι (m + 2))) :=
  subsingleton_homotopyGroup_sphereWedge ι (m + 1) (Nat.le_of_lt_succ hk)

/-- Integral singular homology in degree `k`, as a functor. -/
abbrev intHomology (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)

variable (G ι) in
/-- The classes of the spheres form a basis of the homology of the wedge. -/
def wedgeHomologyBasis (m : ℕ) :
    Module.Basis ι ℤ ((intHomology (m + 2)).obj (TopCat.of (WedgeSpace G ι (m + 2)))) :=
  (sphereWedgeHomotopyGroupBasis ι m).map (HomotopyGroup.hurewiczAddEquiv
    (X := sphereWedge ι (m + 2)) (x := sphereWedgeBase ι (m + 2)) (fun _ hk ↦
      subsingleton_homotopyGroup_sphereWedge ι (m + 1) (Nat.le_of_lt_succ hk))).toIntLinearEquiv

theorem wedgeHomologyBasis_apply (m : ℕ) (i : ι) :
    wedgeHomologyBasis G ι m i =
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (wedgeLoop G (m + 2) i)).hom 1 := by
  refine (Module.Basis.map_apply _ _ _).trans ?_
  rw [sphereWedgeHomotopyGroupBasis_apply]
  exact HomotopyGroup.hurewiczAddEquiv_ofMul_mk _ _

/-- The translations permute the basis of the homology of the wedge given by the spheres. -/
theorem map_smul_wedgeHomologyBasis (m : ℕ) (g : G) (i : ι) :
    ((intHomology (m + 2)).map (TopCat.ofHom (constSMulMap (WedgeSpace G ι (m + 2)) g))).hom
      (wedgeHomologyBasis G ι m i) = wedgeHomologyBasis G ι m (g • i) := by
  rw [wedgeHomologyBasis_apply, wedgeHomologyBasis_apply, ← map_smul_wedgeLoop,
    GenLoop.hurewicz_map]
  rfl

/-- The translations on the homology of the wedge, in coordinates. -/
theorem map_smul_wedgeHomologyBasis_repr_symm (m : ℕ) (g : G) (w : ι →₀ ℤ) :
    ((intHomology (m + 2)).map (TopCat.ofHom (constSMulMap (WedgeSpace G ι (m + 2)) g))).hom
      ((wedgeHomologyBasis G ι m).repr.symm w) =
        (wedgeHomologyBasis G ι m).repr.symm (Finsupp.mapDomain (g • ·) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, Finsupp.mapDomain_add, map_add]
  | single i z =>
    rw [Finsupp.mapDomain_single, Module.Basis.repr_symm_single, Module.Basis.repr_symm_single]
    refine (LinearMap.map_smul _ z _).trans ?_
    rw [map_smul_wedgeHomologyBasis]

/-! ### The cell structure -/

instance isEmpty_cell_punit (m : ℕ) : IsEmpty (cell (univ : Set PUnit.{1}) (m + 1)) :=
  inferInstanceAs (IsEmpty PEmpty)

theorem isCellularAction_punit : IsCellularAction G (univ : Set PUnit.{1}) where
  smul_openCell g m i := ⟨i, by
    ext x
    exact ⟨fun ⟨y, hy, _⟩ ↦ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩⟩
  eq_of_smul_openCell _ _ _ _ _ _ := rfl

theorem isEmpty_cell_punit_of_le (n m : ℕ) (hm : n + 1 ≤ m) :
    IsEmpty (cell (univ : Set PUnit.{1}) m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  infer_instance

/-- The CW structure of a wedge of spheres of positive dimension. -/
instance wedgeCWComplex (n : ℕ) : CWComplex (univ : Set (WedgeSpace G ι (n + 1))) :=
  (wedgeCells G ι (n + 1)).cwComplex (isEmpty_cell_punit_of_le n)

theorem isCellularAction_wedgeSpace (n : ℕ) :
    IsCellularAction G (univ : Set (WedgeSpace G ι (n + 1))) :=
  (wedgeCells G ι (n + 1)).isCellularAction (isEmpty_cell_punit_of_le n) isCellularAction_punit

theorem isEmpty_cell_wedgeSpace {n m : ℕ} (hm : m + 1 ≠ n + 1) :
    IsEmpty (cell (univ : Set (WedgeSpace G ι (n + 1))) (m + 1)) :=
  (wedgeCells G ι (n + 1)).isEmpty_cell_cwComplex (isEmpty_cell_punit_of_le n) hm inferInstance

theorem isEmpty_cell_wedgeSpace_of_le (n m : ℕ) (hm : n + 2 ≤ m) :
    IsEmpty (cell (univ : Set (WedgeSpace G ι (n + 1))) m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact isEmpty_cell_wedgeSpace (by omega)

theorem isZero_intHomology_wedgeSpace {n k : ℕ} (hk : n + 1 < k) :
    IsZero ((intHomology k).obj (TopCat.of (WedgeSpace G ι (n + 1)))) :=
  isZero_singularHomology_univ_of_isEmpty_cell_gt (X := WedgeSpace G ι (n + 1))
    (ModuleCat.of ℤ ℤ) (d := n + 1)
    (fun m hm ↦ isEmpty_cell_wedgeSpace_of_le n m hm) hk

/-! ### Fixed points -/

theorem cellMap_of_mem_boundary (i : ι) {z : TopCat.disk.{0} n}
    (hz : z ∈ range (TopCat.diskBoundaryInclusion.{0} n)) :
    (wedgeCells G ι n).cellMap i z = wedgeBase G ι n := by
  obtain ⟨z, rfl⟩ := hz
  rw [wedgeBase_eq]
  exact ((wedgeCells G ι n).incl_φ i z).symm

theorem wedgeBase_notMem_openCellSet (i : ι) :
    wedgeBase G ι n ∉ (wedgeCells G ι n).openCellSet i := by
  rw [wedgeBase_eq]
  exact disjoint_left.1 ((wedgeCells G ι n).disjoint_range_incl_openCellSet i) ⟨_, rfl⟩

/-- The sphere with index `i` in the wedge. -/
def wedgeSphere (n : ℕ) [NeZero n] (i : ι) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, WedgeSpace G ι n) :=
  GenLoop.toSphere (wedgeLoop G n i)

variable [NeZero n]

theorem range_wedgeSphere (i : ι) :
    range (wedgeSphere (G := G) n i) =
      insert (wedgeBase G ι n) ((wedgeCells G ι n).openCellSet i) := by
  have hr : range (wedgeSphere (G := G) n i) = range (wedgeLoop G n i) := by
    rw [← (cubeToSphere_surjective n).range_comp]
    exact congrArg range (funext (GenLoop.toSphere_cubeToSphere _))
  ext x
  rw [hr, mem_insert_iff,
    (wedgeCells G ι n).mem_openCellSet_iff (i := i)]
  constructor
  · rintro ⟨t, rfl⟩
    rw [wedgeLoop_apply]
    by_cases h : (diskHomeomorphCube n).symm t ∈ range (TopCat.diskBoundaryInclusion.{0} n)
    · exact .inl (cellMap_of_mem_boundary i h)
    · exact .inr ⟨_, h, rfl⟩
  · rintro (rfl | ⟨z, -, rfl⟩)
    · exact ⟨0, (wedgeLoop G n i).2 0 ⟨0, .inl rfl⟩⟩
    · refine ⟨diskHomeomorphCube n z, ?_⟩
      rw [wedgeLoop_apply, Homeomorph.symm_apply_apply]

theorem injective_wedgeSphere (i : ι) : Function.Injective (wedgeSphere (G := G) n i) := by
  refine (GenLoop.injective_toSphere_iff _).2 fun s t hst ↦ ?_
  rw [wedgeLoop_apply, wedgeLoop_apply] at hst
  have hb (r : I^(Fin n)) : r ∈ Cube.boundary (Fin n) ↔
      (diskHomeomorphCube n).symm r ∈ range (TopCat.diskBoundaryInclusion.{0} n) := by
    rw [← diskHomeomorphCube_mem_boundary_iff, Homeomorph.apply_symm_apply]
  have key (r r' : I^(Fin n)) (hr : r ∈ Cube.boundary (Fin n))
      (h : (wedgeCells G ι n).cellMap i ((diskHomeomorphCube n).symm r) =
        (wedgeCells G ι n).cellMap i ((diskHomeomorphCube n).symm r')) :
      r' ∈ Cube.boundary (Fin n) := by
    by_contra hr'
    refine wedgeBase_notMem_openCellSet (G := G) (n := n) i ?_
    rw [← cellMap_of_mem_boundary i ((hb r).1 hr), h]
    exact ((wedgeCells G ι n).mem_openCellSet_iff (i := i)).2 ⟨_, fun h' ↦ hr' ((hb r').2 h'), rfl⟩
  by_cases hs : s ∈ Cube.boundary (Fin n)
  · exact .inr ⟨hs, key s t hs hst⟩
  · refine .inl ((diskHomeomorphCube n).symm.injective ((wedgeCells G ι n).eq_of_cellMap_eq
      (i := i) (fun h ↦ hs ((hb s).2 h)) (fun h ↦ hs (key t s ((hb t).2 h) hst.symm)) hst))

/-- If `i` is the only index which is fixed by `G`, then the fixed point set of the wedge is the
sphere with index `i`. -/
theorem fixedPoints_wedgeSpace {i : ι} (hi : MulAction.fixedPoints G ι = {i}) :
    MulAction.fixedPoints G (WedgeSpace G ι n) = range (wedgeSphere (G := G) n i) := by
  have hi' : ∀ j : ι, j ∈ MulAction.fixedPoints G ι ↔ j = i := fun j ↦ by
    rw [hi, mem_singleton_iff]
  rw [range_wedgeSphere]
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ range (wedgeCells G ι n).incl
    · obtain ⟨y, rfl⟩ := h
      exact .inl wedgeBase_eq.symm
    · obtain ⟨j, hj⟩ := (wedgeCells G ι n).exists_mem_openCellSet h
      have : j = i := (hi' j).1 fun g ↦
        (wedgeCells G ι n).smul_eq_of_mem_openCellSet hj (hx g)
      exact .inr (this ▸ hj)
  · rintro (rfl | hx) g
    · exact smul_wedgeBase g
    · exact (wedgeCells G ι n).smul_eq_self_of_mem_openCellSet ((hi' i).2 rfl g) hx

end TopComb
