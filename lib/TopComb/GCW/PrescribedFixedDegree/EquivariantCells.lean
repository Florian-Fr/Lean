module

public import TopComb.GCW.Discrete
public import TauCeti.Topology.CWComplex.Abstract.AttachCells
public import TauCeti.Topology.CWComplex.Abstract.CellAttachment
public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.CWComplex.Classical.Trans

@[expose] public section

/-!
# Attaching cells permuted by a discrete group

Let a group `G` act on a space `Y` and on a set `ι`, and let `φ i : Sⁿ⁻¹ → Y`, `i ∈ ι`, be a
family of attaching maps with `g • φ i = φ (g • i)` (`TopComb.EquivariantCells`). The space
obtained from `Y` by attaching `n`-cells along the maps `φ i` (`TopComb.EquivariantCells.Total`)
has an action of `G` which extends the action on `Y` and permutes the cells, in the same way as
`G` permutes `ι`. If `Y` is a CW complex with a cellular action and has only cells of dimension less
than `n`, then the new space is such a CW complex too
(`TopComb.EquivariantCells.cwComplex`, `TopComb.EquivariantCells.isCellularAction`).
-/

noncomputable section

open CategoryTheory Topology Topology.RelCWComplex HomotopicalAlgebra Set Metric TauCeti
open scoped Pointwise

namespace TopComb

/-- Equivariant attaching data for `n`-cells over a `G`-space `Y`: a set of cells with an action of
`G`, and a family of attaching maps which is compatible with the actions. -/
structure EquivariantCells (G : Type) [Group G] (Y : Type) [TopologicalSpace Y] [MulAction G Y]
    (n : ℕ) where
  /-- The set of cells. -/
  ι : Type
  /-- The action on the set of cells. -/
  [action : MulAction G ι]
  /-- The attaching maps. -/
  φ : ι → (TopCat.diskBoundary.{0} n ⟶ TopCat.of Y)
  smul_φ : ∀ (g : G) (i : ι) (z : TopCat.diskBoundary.{0} n), g • φ i z = φ (g • i) z

namespace EquivariantCells

attribute [instance] EquivariantCells.action

variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y] [MulAction G Y] {n : ℕ}
  (E : EquivariantCells G Y n)

/-- The space obtained by attaching the cells. -/
def Total : Type := cellAttachment E.φ

instance : TopologicalSpace E.Total := inferInstanceAs (TopologicalSpace (cellAttachment E.φ))

instance [T2Space Y] : T2Space E.Total :=
  haveI : T2Space (TopCat.of Y) := ‹_›
  inferInstanceAs (T2Space (cellAttachment E.φ))

/-- The inclusion of the old space. -/
def incl : C(Y, E.Total) := (cellAttachmentIncl E.φ).hom

/-- The characteristic maps of the new cells. -/
def cellMap (i : E.ι) : C(TopCat.disk.{0} n, E.Total) := (cellAttachmentCell E.φ i).hom

theorem isClosedEmbedding_incl : IsClosedEmbedding E.incl :=
  isClosedEmbedding_cellAttachmentIncl E.φ

theorem incl_φ (i : E.ι) (z : TopCat.diskBoundary.{0} n) :
    E.incl (E.φ i z) = E.cellMap i (TopCat.diskBoundaryInclusion n z) :=
  ConcreteCategory.congr_hom (cellAttachment_boundary E.φ i) z

/-- Two maps from the space with the new cells agree if they agree on the old space and on the
new cells. -/
theorem hom_ext {Z : TopCat.{0}} {f f' : cellAttachment E.φ ⟶ Z}
    (h : ∀ y, f (E.incl y) = f' (E.incl y)) (h' : ∀ i z, f (E.cellMap i z) = f' (E.cellMap i z)) :
    f = f' := by
  refine (cellAttachmentAttachCells E.φ).hom_ext ?_ fun (i : E.ι) ↦ ?_
  · ext y
    exact h y
  · rw [cellAttachmentAttachCells_cell]
    ext z
    exact h' i z

variable [ContinuousConstSMul G Y]

/-- The translation by an element of the group on the space with the new cells. -/
def translation (g : G) : cellAttachment E.φ ⟶ cellAttachment E.φ :=
  cellAttachmentLift E.φ
    (TopCat.ofHom (X := Y) (Y := E.Total) (E.incl.comp ⟨(g • ·), continuous_const_smul g⟩))
    (fun i ↦ cellAttachmentCell E.φ (g • i)) (fun i ↦ by
      ext z
      change E.incl (g • E.φ i z) = _
      rw [E.smul_φ, E.incl_φ]
      rfl)

theorem translation_incl (g : G) (y : Y) : E.translation g (E.incl y) = E.incl (g • y) :=
  ConcreteCategory.congr_hom (cellAttachmentIncl_lift E.φ _ _ _) y

theorem translation_cellMap (g : G) (i : E.ι) (z : TopCat.disk.{0} n) :
    E.translation g (E.cellMap i z) = E.cellMap (g • i) z :=
  ConcreteCategory.congr_hom (cellAttachmentCell_lift E.φ _ _ _ i) z

instance : MulAction G E.Total where
  smul g x := E.translation g x
  one_smul x := by
    have : E.translation 1 = 𝟙 _ := E.hom_ext
      (fun y ↦ by rw [translation_incl, one_smul]; rfl)
      (fun i z ↦ by rw [translation_cellMap, one_smul]; rfl)
    exact ConcreteCategory.congr_hom this x
  mul_smul g h x := by
    have : E.translation (g * h) = E.translation h ≫ E.translation g := E.hom_ext
      (fun y ↦ by
        change E.translation (g * h) (E.incl y) = E.translation g (E.translation h (E.incl y))
        rw [translation_incl, translation_incl, translation_incl, mul_smul])
      (fun i z ↦ by
        change E.translation (g * h) (E.cellMap i z) =
          E.translation g (E.translation h (E.cellMap i z))
        rw [translation_cellMap, translation_cellMap, translation_cellMap, mul_smul])
    exact ConcreteCategory.congr_hom this x

instance : ContinuousConstSMul G E.Total := ⟨fun g ↦ (E.translation g).hom.continuous⟩

@[simp]
theorem smul_incl (g : G) (y : Y) : g • E.incl y = E.incl (g • y) := E.translation_incl g y

@[simp]
theorem smul_cellMap (g : G) (i : E.ι) (z : TopCat.disk.{0} n) :
    g • E.cellMap i z = E.cellMap (g • i) z := E.translation_cellMap g i z

/-! ### The cell structure -/

/-- The new cells, as a relative CW structure over the old space. -/
@[instance_reducible]
def relCWComplex : RelCWComplex (univ : Set E.Total) (range E.incl) :=
  (cellAttachmentAttachCells E.φ).toRelativeCWComplex.toRelCWComplex

/-- The open cell with a given index. -/
def openCellSet (i : E.ι) : Set E.Total :=
  (fun x : closedBall (0 : Fin n → ℝ) 1 ↦ E.cellMap i ((diskHomeomorphClosedBall n).symm x)) ''
    {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1}

/-- The cells of the relative CW structure are the given ones. -/
def cellEquiv : @cell E.Total _ univ (range E.incl) E.relCWComplex n ≃ E.ι :=
  (cellAttachmentAttachCells E.φ).cellToRelCWComplexEquiv

omit [ContinuousConstSMul G Y] in
theorem isEmpty_cell {m : ℕ} (hm : m ≠ n) :
    IsEmpty (@cell E.Total _ univ (range E.incl) E.relCWComplex m) :=
  (cellAttachmentAttachCells E.φ).isEmpty_cell_toRelCWComplex hm

omit [ContinuousConstSMul G Y] in
theorem map_cellEquiv_symm (i : E.ι) (x : closedBall (0 : Fin n → ℝ) 1) :
    @map E.Total _ univ (range E.incl) E.relCWComplex n (E.cellEquiv.symm i) x =
      E.cellMap i ((diskHomeomorphClosedBall n).symm x) := by
  refine ((cellAttachmentAttachCells E.φ).map_cellToRelCWComplexEquiv_symm i x).trans ?_
  rw [cellAttachmentAttachCells_cell]
  rfl

omit [ContinuousConstSMul G Y] in
/-- The open cell with index `i` consists of the images of the interior points of the disk. -/
theorem mem_openCellSet_iff {i : E.ι} {x : E.Total} : x ∈ E.openCellSet i ↔
    ∃ z ∉ range (TopCat.diskBoundaryInclusion.{0} n), E.cellMap i z = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(diskHomeomorphClosedBall n).symm y, ?_, rfl⟩
    rw [← mem_compl_iff, ← diskHomeomorphClosedBall_mem_ball_iff, Homeomorph.apply_symm_apply]
    exact hy
  · rintro ⟨z, hz, rfl⟩
    refine ⟨diskHomeomorphClosedBall n z, (diskHomeomorphClosedBall_mem_ball_iff z).2 hz, ?_⟩
    simp only [Homeomorph.symm_apply_apply]

omit [ContinuousConstSMul G Y] in
/-- The characteristic maps are injective in the interior of the disk. -/
theorem eq_of_cellMap_eq {i : E.ι} {z z' : TopCat.disk.{0} n}
    (hz : z ∉ range (TopCat.diskBoundaryInclusion.{0} n))
    (hz' : z' ∉ range (TopCat.diskBoundaryInclusion.{0} n))
    (h : E.cellMap i z = E.cellMap i z') : z = z' := by
  let _ := E.relCWComplex
  refine (diskHomeomorphClosedBall n).injective (Subtype.ext ?_)
  refine (map (C := (univ : Set E.Total)) n (E.cellEquiv.symm i)).injOn ?_ ?_ ?_
  · rw [source_eq]
    exact (diskHomeomorphClosedBall_mem_ball_iff z).2 hz
  · rw [source_eq]
    exact (diskHomeomorphClosedBall_mem_ball_iff z').2 hz'
  · rw [map_cellEquiv_symm, map_cellEquiv_symm, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply, h]

omit [ContinuousConstSMul G Y] in
theorem openCell_eq (j : @cell E.Total _ univ (range E.incl) E.relCWComplex n) :
    @openCell E.Total _ univ (range E.incl) E.relCWComplex n j =
      E.openCellSet (E.cellEquiv j) := by
  let _ := E.relCWComplex
  obtain ⟨i, rfl⟩ := E.cellEquiv.symm.surjective j
  rw [Equiv.apply_symm_apply]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, ball_subset_closedBall hx⟩, hx, (E.map_cellEquiv_symm i _).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, E.map_cellEquiv_symm i x⟩

theorem smul_openCellSet (g : G) (i : E.ι) : g • E.openCellSet i = E.openCellSet (g • i) := by
  rw [openCellSet, openCellSet, ← image_smul, image_image]
  simp only [smul_cellMap]

omit [ContinuousConstSMul G Y] in
theorem disjoint_openCellSet {i j : E.ι} (h : i ≠ j) :
    Disjoint (E.openCellSet i) (E.openCellSet j) := by
  let _ := E.relCWComplex
  have := disjoint_openCell_of_ne (C := (univ : Set E.Total)) (n := n) (m := n)
    (i := E.cellEquiv.symm i) (j := E.cellEquiv.symm j) (by simpa using h)
  simpa only [openCell_eq, Equiv.apply_symm_apply] using this

omit [ContinuousConstSMul G Y] in
theorem disjoint_range_incl_openCellSet (i : E.ι) :
    Disjoint (range E.incl) (E.openCellSet i) := by
  let _ := E.relCWComplex
  have := disjointBase (C := (univ : Set E.Total)) n (E.cellEquiv.symm i)
  rw [openCell_eq, Equiv.apply_symm_apply] at this
  exact this.symm

omit [ContinuousConstSMul G Y] in
/-- A point outside the old space lies in a new open cell. -/
theorem exists_mem_openCellSet {x : E.Total} (hx : x ∉ range E.incl) :
    ∃ i, x ∈ E.openCellSet i := by
  let _ := E.relCWComplex
  have h := RelCWComplex.union_iUnion_openCell_eq_complex (C := (univ : Set E.Total))
    (D := range E.incl)
  have hx' : x ∈ (univ : Set E.Total) := mem_univ x
  rw [← h] at hx'
  obtain ⟨m, j, hj⟩ := by simpa only [mem_union, hx, false_or, mem_iUnion] using hx'
  obtain rfl : m = n := by
    by_contra hm
    exact (E.isEmpty_cell hm).false j
  exact ⟨_, E.openCell_eq j ▸ hj⟩

/-- An element of the group which fixes a point of an open cell fixes the index of the cell. -/
theorem smul_eq_of_mem_openCellSet {g : G} {i : E.ι} {x : E.Total} (hx : x ∈ E.openCellSet i)
    (hg : g • x = x) : g • i = i := by
  by_contra h
  refine disjoint_left.1 (E.disjoint_openCellSet h) ?_ hx
  rw [← E.smul_openCellSet]
  exact ⟨x, hx, hg⟩

/-- An element of the group which fixes the index of a cell fixes the cell pointwise. -/
theorem smul_eq_self_of_mem_openCellSet {g : G} {i : E.ι} (hg : g • i = i) {x : E.Total}
    (hx : x ∈ E.openCellSet i) : g • x = x := by
  obtain ⟨z, -, rfl⟩ := hx
  simp only [smul_cellMap, hg]

section CW

variable [T2Space Y] [CWComplex (univ : Set Y)]

/-- The old space, as a CW complex in the new space. -/
@[instance_reducible]
def rangeCWComplex : RelCWComplex (range E.incl) ∅ :=
  E.isClosedEmbedding_incl.relCWComplex (C := univ) (D := ∅) image_univ (image_empty _)

/-- The cells of the old space, as a CW complex in the new space. -/
def rangeCellEquiv (m : ℕ) :
    @cell E.Total _ (range E.incl) ∅ E.rangeCWComplex m ≃ cell (univ : Set Y) m :=
  E.isClosedEmbedding_incl.relCWComplexCellEquiv (C := univ) (D := ∅) image_univ (image_empty _) m

omit [ContinuousConstSMul G Y] in
theorem cellFrontier_inter_subset (hdim : ∀ m, n ≤ m → IsEmpty (cell (univ : Set Y) m)) (m : ℕ)
    (i : @cell E.Total _ univ (range E.incl) E.relCWComplex m) :
    @cellFrontier E.Total _ univ (range E.incl) E.relCWComplex m i ∩ range E.incl ⊆
      (letI := E.rangeCWComplex; skeletonLT (range E.incl) m : Set E.Total) := by
  obtain rfl : m = n := by
    by_contra hm
    exact (E.isEmpty_cell hm).false i
  let _ := E.rangeCWComplex
  rw [skeletonLT_eq_complex_of_isEmpty_cell (range E.incl) m fun k hk ↦
    haveI := hdim k hk
    (E.rangeCellEquiv k).isEmpty]
  exact inter_subset_right

/-- The CW structure of the space with the new cells: its cells are those of the old space and
the new ones. -/
@[instance_reducible]
def cwComplex (hdim : ∀ m, n ≤ m → IsEmpty (cell (univ : Set Y) m)) :
    CWComplex (univ : Set E.Total) :=
  letI := E.relCWComplex
  letI := E.rangeCWComplex
  letI := relCWComplexTrans (univ : Set E.Total) (range E.incl) ∅
    (E.cellFrontier_inter_subset hdim)
  RelCWComplex.toCWComplex univ

/-- The cells of the space with the new cells. -/
def cwComplexCellEquiv (hdim : ∀ m, n ≤ m → IsEmpty (cell (univ : Set Y) m)) (m : ℕ) :
    @cell E.Total _ univ ∅ (E.cwComplex hdim).instRelCWComplex m ≃
      cell (univ : Set Y) m ⊕ @cell E.Total _ univ (range E.incl) E.relCWComplex m :=
  letI := E.relCWComplex
  letI := E.rangeCWComplex
  (relCWComplexTransCellEquiv (E.cellFrontier_inter_subset hdim) m).trans
    ((E.rangeCellEquiv m).sumCongr (Equiv.refl _))

omit [ContinuousConstSMul G Y] in
theorem openCell_cwComplex_inl (hdim : ∀ m, n ≤ m → IsEmpty (cell (univ : Set Y) m)) (m : ℕ)
    (i : cell (univ : Set Y) m) :
    @openCell E.Total _ univ ∅ (E.cwComplex hdim).instRelCWComplex m
      ((E.cwComplexCellEquiv hdim m).symm (.inl i)) = E.incl '' openCell m i := by
  let _ := E.relCWComplex
  let _ := E.rangeCWComplex
  refine (openCell_relCWComplexTrans_inl (E.cellFrontier_inter_subset hdim) m
    ((E.rangeCellEquiv m).symm i)).trans ?_
  refine (E.isClosedEmbedding_incl.openCell_relCWComplex (C := univ) (D := ∅) image_univ
    (image_empty _) m _).trans ?_
  exact congrArg (fun j ↦ E.incl '' openCell m j) ((E.rangeCellEquiv m).apply_symm_apply i)

omit [ContinuousConstSMul G Y] in
theorem openCell_cwComplex_inr (hdim : ∀ m, n ≤ m → IsEmpty (cell (univ : Set Y) m))
    (i : @cell E.Total _ univ (range E.incl) E.relCWComplex n) :
    @openCell E.Total _ univ ∅ (E.cwComplex hdim).instRelCWComplex n
      ((E.cwComplexCellEquiv hdim n).symm (.inr i)) = E.openCellSet (E.cellEquiv i) := by
  let _ := E.relCWComplex
  let _ := E.rangeCWComplex
  exact (openCell_relCWComplexTrans_inr (E.cellFrontier_inter_subset hdim) n i).trans
    (E.openCell_eq i)

omit [ContinuousConstSMul G Y] in
theorem isEmpty_cell_cwComplex (hdim : ∀ m, n ≤ m → IsEmpty (cell (univ : Set Y) m)) {m : ℕ}
    (hm : m ≠ n) (h : IsEmpty (cell (univ : Set Y) m)) :
    IsEmpty (@cell E.Total _ univ ∅ (E.cwComplex hdim).instRelCWComplex m) :=
  haveI := E.isEmpty_cell hm
  (E.cwComplexCellEquiv hdim m).isEmpty

/-- The action on the space with the new cells is cellular. -/
theorem isCellularAction (hdim : ∀ m, n ≤ m → IsEmpty (cell (univ : Set Y) m))
    (h : IsCellularAction G (univ : Set Y)) :
    @IsCellularAction G E.Total _ _ _ univ (E.cwComplex hdim) := by
  let _ := E.cwComplex hdim
  constructor
  · intro g m i
    obtain ⟨i | i, rfl⟩ := (E.cwComplexCellEquiv hdim m).symm.surjective i
    · obtain ⟨j, hj⟩ := h.smul_openCell g m i
      refine ⟨(E.cwComplexCellEquiv hdim m).symm (.inl j), ?_⟩
      rw [openCell_cwComplex_inl, openCell_cwComplex_inl, ← hj, ← image_smul, ← image_smul,
        image_image, image_image]
      simp only [smul_incl]
    · obtain rfl : m = n := by
        by_contra hm
        exact (E.isEmpty_cell hm).false i
      refine ⟨(E.cwComplexCellEquiv hdim m).symm (.inr (E.cellEquiv.symm (g • E.cellEquiv i))), ?_⟩
      rw [openCell_cwComplex_inr, openCell_cwComplex_inr, Equiv.apply_symm_apply,
        smul_openCellSet]
  · intro g m i hg x hx
    obtain ⟨i | i, rfl⟩ := (E.cwComplexCellEquiv hdim m).symm.surjective i
    · rw [openCell_cwComplex_inl] at hg hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hg' : g • openCell m i = openCell m i := by
        refine E.isClosedEmbedding_incl.injective.image_injective ?_
        refine Eq.trans ?_ hg
        rw [← image_smul, ← image_smul, image_image, image_image]
        simp only [smul_incl]
      rw [smul_incl, h.eq_of_smul_openCell g m i hg' y hy]
    · obtain rfl : m = n := by
        by_contra hm
        exact (E.isEmpty_cell hm).false i
      rw [openCell_cwComplex_inr] at hg hx
      refine E.smul_eq_self_of_mem_openCellSet ?_ hx
      by_contra hne
      refine disjoint_left.1 (E.disjoint_openCellSet hne) ?_ hx
      rw [← E.smul_openCellSet, hg]
      exact hx

end CW

end EquivariantCells

end TopComb
