module

public import TopComb.GCW.Discrete

/-!
# The orbit space of a cellular action as a CW complex

Let a group `G` act cellularly on a CW complex `X`: translations map open cells onto open cells, and
an element that maps an open cell onto itself fixes it pointwise (`TopComb.IsCellularAction`). If
the orbit space `X/G` is Hausdorff, for example if `G` is finite, then `X/G` is a CW complex whose
cells are the orbits of the cells of `X` (`TopComb.IsCellularAction.orbitCWComplex`). The open cells
and the closed cells of `X/G` are the images of those of `X`
(`TopComb.IsCellularAction.openCell_orbitCWComplex`, `closedCell_orbitCWComplex`).

The module `TopComb.GCW.ClassicalCW` has the statement that the orbit space of a `G`-CW complex has
a CW structure with the images of the skeleta as skeleta; here the cells are described.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Proposition 14.2(1).
* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II (1.15), (1.17).
-/

@[expose] public section

noncomputable section

open Set Topology Topology.RelCWComplex Metric MulAction
open scoped Pointwise

namespace TopComb.IsCellularAction

universe u v

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  (h : IsCellularAction G (univ : Set X))

/-- The orbits of the `n`-cells. -/
def CellOrbit (n : ℕ) : Type u :=
  letI := TauCeti.cellMulAction h.smul_openCell n
  orbitRel.Quotient G (cell (univ : Set X) n)

/-- The orbit of a cell. -/
def cellOrbit {n : ℕ} (i : cell (univ : Set X) n) : h.CellOrbit n :=
  letI := TauCeti.cellMulAction h.smul_openCell n
  Quotient.mk (orbitRel G (cell (univ : Set X) n)) i

omit [T2Space X] [ContinuousConstSMul G X] in
/-- Every orbit is the orbit of a cell. -/
theorem cellOrbit_surjective {n : ℕ} : Function.Surjective (h.cellOrbit (n := n)) :=
  Quotient.mk_surjective

omit [T2Space X] [ContinuousConstSMul G X] in
/-- Two cells lie in the same orbit if and only if a group element maps one open cell onto the
other. -/
theorem cellOrbit_eq_iff {n : ℕ} {i j : cell (univ : Set X) n} :
    h.cellOrbit i = h.cellOrbit j ↔ ∃ g : G, g • openCell n j = openCell n i := by
  let := TauCeti.cellMulAction h.smul_openCell n
  refine (Quotient.eq (r := orbitRel G (cell (univ : Set X) n))).trans (exists_congr fun g => ?_)
  change g • j = i ↔ _
  rw [TauCeti.smul_openCell h.smul_openCell]
  exact ⟨fun h => h ▸ rfl, fun h => openCell_congr n h⟩

/-- A representative of an orbit of cells. -/
def rep {n : ℕ} (α : h.CellOrbit n) : cell (univ : Set X) n :=
  letI := TauCeti.cellMulAction h.smul_openCell n
  Quotient.out α

omit [T2Space X] [ContinuousConstSMul G X] in
/-- The orbit of the representative. -/
@[simp]
theorem cellOrbit_rep {n : ℕ} (α : h.CellOrbit n) : h.cellOrbit (h.rep α) = α :=
  letI := TauCeti.cellMulAction h.smul_openCell n
  Quotient.out_eq α

variable (G) in
/-- The characteristic map of a cell, followed by the projection to the orbit space. -/
def orbitCharMap {n : ℕ} (i : cell (univ : Set X) n) (v : Fin n → ℝ) : orbitRel.Quotient G X :=
  Quotient.mk (orbitRel G X) (RelCWComplex.map (C := (univ : Set X)) n i v)

omit [T2Space X] [ContinuousConstSMul G X] in
/-- The characteristic map to the orbit space is continuous on the closed ball. -/
theorem continuousOn_orbitCharMap {n : ℕ} (i : cell (univ : Set X) n) :
    ContinuousOn (orbitCharMap G i) (closedBall 0 1) :=
  continuous_quotient_mk'.comp_continuousOn (continuousOn n i)

omit [ContinuousConstSMul G X] [T2Space X] in
include h in
/-- Points of open cells with the same image in the orbit space: the cells have the same dimension
and lie in the same orbit. If the cells are equal, then the points are equal. -/
theorem orbitCharMap_eq {n : ℕ} {i j : cell (univ : Set X) n} {v w : Fin n → ℝ}
    (hv : v ∈ ball 0 1) (hw : w ∈ ball 0 1) (hvw : orbitCharMap G i v = orbitCharMap G j w) :
    h.cellOrbit i = h.cellOrbit j ∧ (i = j → v = w) := by
  obtain ⟨g, hg⟩ := Quotient.exact hvw
  change g • RelCWComplex.map (C := (univ : Set X)) n j w = RelCWComplex.map n i v at hg
  obtain ⟨k, hk⟩ := h.smul_openCell g n j
  have hki : k = i := by
    by_contra hne
    refine disjoint_left.1 (disjoint_openCell_of_ne (C := (univ : Set X)) (n := n) (m := n)
      (i := k) (j := i) (by simpa using hne)) (hk ▸ smul_mem_smul_set (mem_image_of_mem _ hw)) ?_
    exact hg ▸ mem_image_of_mem _ hv
  subst hki
  refine ⟨h.cellOrbit_eq_iff.2 ⟨g, hk⟩, ?_⟩
  rintro rfl
  rw [h.eq_of_smul_openCell g n k hk _ (mem_image_of_mem _ hw)] at hg
  exact ((RelCWComplex.map (C := (univ : Set X)) n k).injOn (source_eq n k ▸ hw)
    (source_eq n k ▸ hv) hg).symm

omit [ContinuousConstSMul G X] in
include h in
/-- The image of an open cell of dimension `n` in the orbit space does not meet the image of the
skeleton of smaller dimension. -/
theorem notMem_skeletonLT_of_mk_eq {n : ℕ} {i : cell (univ : Set X) n} {x y : X}
    (hx : x ∈ openCell n i) (hy : y ∈ (skeletonLT (univ : Set X) n : Set X)) :
    Quotient.mk (orbitRel G X) x ≠ Quotient.mk (orbitRel G X) y := by
  intro hxy
  obtain ⟨g, rfl⟩ := Quotient.exact hxy
  exact disjoint_left.1 (disjoint_skeletonLT_openCell (C := (univ : Set X)) (n := n) (j := i)
    le_rfl) (h.smul_mem_skeletonLT g hy) hx

omit [ContinuousConstSMul G X] in
include h in
/-- The characteristic map to the orbit space maps no point of the boundary of the ball to a point
of an open cell of the same dimension. -/
theorem mem_ball_of_orbitCharMap_eq {n : ℕ} {i j : cell (univ : Set X) n} {v w : Fin n → ℝ}
    (hv : v ∈ closedBall 0 1) (hw : w ∈ ball 0 1) (hvw : orbitCharMap G i v = orbitCharMap G j w) :
    v ∈ ball 0 1 := by
  by_contra hv'
  have hs : v ∈ sphere (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere]
    exact le_antisymm (mem_closedBall.1 hv) (not_lt.1 hv')
  exact h.notMem_skeletonLT_of_mk_eq (mem_image_of_mem _ hw)
    (cellFrontier_subset_skeletonLT n i (mem_image_of_mem _ hs)) hvw.symm

omit [ContinuousConstSMul G X] [T2Space X] in
include h in
/-- The characteristic map to the orbit space is injective on the open ball. -/
theorem injOn_orbitCharMap {n : ℕ} (i : cell (univ : Set X) n) :
    InjOn (orbitCharMap G i) (ball 0 1) := fun _ hv _ hw hvw =>
  (h.orbitCharMap_eq hv hw hvw).2 rfl

/-- The characteristic map of an orbit of cells. -/
def orbitCellMap {n : ℕ} (i : cell (univ : Set X) n) :
    PartialEquiv (Fin n → ℝ) (orbitRel.Quotient G X) :=
  (h.injOn_orbitCharMap i).bijOn_image.toPartialEquiv _ _ _

omit [ContinuousConstSMul G X] in
/-- The inverse of the characteristic map is continuous on the open cell. -/
theorem continuousOn_orbitCellMap_symm [T2Space (orbitRel.Quotient G X)] {n : ℕ}
    (i : cell (univ : Set X) n) :
    ContinuousOn (h.orbitCellMap i).symm (h.orbitCellMap i).target := by
  refine continuousOn_iff_isClosed.mpr fun T hT =>
    ⟨orbitCharMap G i '' (T ∩ closedBall 0 1), ?_, ?_⟩
  · exact (((isCompact_closedBall _ _).inter_left hT).image_of_continuousOn
      ((continuousOn_orbitCharMap i).mono inter_subset_right)).isClosed
  · ext z
    refine and_congr_left fun hz => ?_
    obtain ⟨w, hw, rfl⟩ := hz
    have h1 : (h.orbitCellMap i).symm (orbitCharMap G i w) = w := (h.orbitCellMap i).left_inv hw
    rw [mem_preimage, h1]
    refine ⟨fun h => mem_image_of_mem _ ⟨h, ball_subset_closedBall hw⟩, ?_⟩
    rintro ⟨v, ⟨hvT, hv⟩, hvw⟩
    rwa [← h.injOn_orbitCharMap i (h.mem_ball_of_orbitCharMap_eq hv hw hvw) hw hvw]

omit [ContinuousConstSMul G X] [T2Space X] in
/-- Cells of the same orbit have the same image in the orbit space. -/
theorem image_mk_openCell_eq {n : ℕ} {i j : cell (univ : Set X) n}
    (hij : h.cellOrbit i = h.cellOrbit j) :
    Quotient.mk (orbitRel G X) '' openCell n i = Quotient.mk (orbitRel G X) '' openCell n j := by
  obtain ⟨g, hg⟩ := h.cellOrbit_eq_iff.1 hij
  rw [← hg, ← image_smul, image_image]
  exact image_congr fun x _ => Quotient.sound ⟨g, rfl⟩

/-- Cells of the same orbit have the same image in the orbit space. -/
theorem image_mk_closedCell_eq {n : ℕ} {i j : cell (univ : Set X) n}
    (hij : h.cellOrbit i = h.cellOrbit j) :
    Quotient.mk (orbitRel G X) '' closedCell n i =
      Quotient.mk (orbitRel G X) '' closedCell n j := by
  obtain ⟨g, hg⟩ := h.cellOrbit_eq_iff.1 hij
  rw [← TauCeti.smul_closedCell_of_smul_openCell hg, ← image_smul, image_image]
  exact image_congr fun x _ => Quotient.sound ⟨g, rfl⟩

/-- **The orbit space of a cellular action is a CW complex** whose cells are the orbits of the
cells. -/
@[instance_reducible]
def orbitCWComplex [T2Space (orbitRel.Quotient G X)] :
    CWComplex (univ : Set (orbitRel.Quotient G X)) where
  cell n := h.CellOrbit n
  map n α := h.orbitCellMap (h.rep α)
  source_eq _ _ := rfl
  continuousOn _ α := continuousOn_orbitCharMap (h.rep α)
  continuousOn_symm _ α := h.continuousOn_orbitCellMap_symm (h.rep α)
  pairwiseDisjoint' := by
    rintro ⟨m, α⟩ - ⟨n, β⟩ - hne
    refine disjoint_left.mpr ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    change orbitCharMap G (h.rep β) w = orbitCharMap G (h.rep α) v at hvw
    have hv' := mem_image_of_mem (RelCWComplex.map (C := (univ : Set X)) m (h.rep α)) hv
    have hw' := mem_image_of_mem (RelCWComplex.map (C := (univ : Set X)) n (h.rep β)) hw
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · exact h.notMem_skeletonLT_of_mk_eq hw' (skeletonLT_mono (by exact_mod_cast hmn)
        (openCell_subset_skeletonLT m (h.rep α) hv')) hvw
    · refine hne ?_
      have := (h.orbitCharMap_eq hw hv hvw).1
      rw [cellOrbit_rep, cellOrbit_rep] at this
      rw [this]
    · exact h.notMem_skeletonLT_of_mk_eq hv' (skeletonLT_mono (by exact_mod_cast hmn)
        (openCell_subset_skeletonLT n (h.rep β) hw')) hvw.symm
  mapsTo' n α := by
    classical
    obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (univ : Set X)) n (h.rep α)
    refine ⟨fun m => (I m).image h.cellOrbit, fun v hv => ?_⟩
    have h₁ := hI hv
    simp only [mem_iUnion] at h₁ ⊢
    obtain ⟨m, hm, j, hj, h₂⟩ := h₁
    refine ⟨m, hm, h.cellOrbit j, Finset.mem_image_of_mem _ hj, ?_⟩
    have h₃ : Quotient.mk (orbitRel G X) (RelCWComplex.map (C := (univ : Set X)) n (h.rep α) v) ∈
        Quotient.mk (orbitRel G X) '' closedCell m (h.rep (h.cellOrbit j)) := by
      rw [h.image_mk_closedCell_eq (h.cellOrbit_rep (h.cellOrbit j))]
      exact mem_image_of_mem _ h₂
    obtain ⟨_, ⟨w, hw, rfl⟩, h₄⟩ := h₃
    exact ⟨w, hw, h₄⟩
  closed' A _ hA := by
    rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
    refine (CWComplex.closed (univ : Set X) _ (subset_univ _)).2 fun n i => ?_
    have h₁ : Quotient.mk (orbitRel G X) '' closedCell n i =
        h.orbitCellMap (h.rep (h.cellOrbit i)) '' closedBall 0 1 := by
      rw [← h.image_mk_closedCell_eq (h.cellOrbit_rep (h.cellOrbit i))]
      exact image_image _ _ _
    have h₂ := (hA n (h.cellOrbit i)).preimage
      (continuous_quotient_mk' (s := orbitRel G X))
    rw [← h₁] at h₂
    convert h₂.inter (isClosed_closedCell (C := (univ : Set X)) (n := n) (i := i)) using 1
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, mem_image_of_mem _ hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  union' := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), closedCell n j := by
      rw [CWComplex.union]
      exact mem_univ x
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨n, i, hi⟩ := hx
    refine ⟨n, h.cellOrbit i, ?_⟩
    have h₁ := mem_image_of_mem (Quotient.mk (orbitRel G X)) hi
    rw [← h.image_mk_closedCell_eq (h.cellOrbit_rep (h.cellOrbit i))] at h₁
    obtain ⟨_, ⟨w, hw, rfl⟩, h₂⟩ := h₁
    exact ⟨w, hw, h₂⟩

/-- **The open cell of an orbit of cells** is the image of the open cell of each member. -/
theorem openCell_orbitCWComplex [T2Space (orbitRel.Quotient G X)] {n : ℕ}
    (i : cell (univ : Set X) n) :
    letI := h.orbitCWComplex
    openCell (C := (univ : Set (orbitRel.Quotient G X))) n (h.cellOrbit i) =
      Quotient.mk (orbitRel G X) '' openCell n i := by
  rw [← h.image_mk_openCell_eq (h.cellOrbit_rep (h.cellOrbit i))]
  exact (image_image (Quotient.mk (orbitRel G X))
    (RelCWComplex.map (C := (univ : Set X)) n (h.rep (h.cellOrbit i))) (ball 0 1)).symm

/-- **The closed cell of an orbit of cells** is the image of the closed cell of each member. -/
theorem closedCell_orbitCWComplex [T2Space (orbitRel.Quotient G X)] {n : ℕ}
    (i : cell (univ : Set X) n) :
    letI := h.orbitCWComplex
    closedCell (C := (univ : Set (orbitRel.Quotient G X))) n (h.cellOrbit i) =
      Quotient.mk (orbitRel G X) '' closedCell n i := by
  rw [← h.image_mk_closedCell_eq (h.cellOrbit_rep (h.cellOrbit i))]
  exact (image_image (Quotient.mk (orbitRel G X))
    (RelCWComplex.map (C := (univ : Set X)) n (h.rep (h.cellOrbit i))) (closedBall 0 1)).symm

end TopComb.IsCellularAction
