module

public import TopComb.GCW.Subcomplex
public import TopComb.GCW.Discrete
public import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Relative `G`-complexes relative to a subcomplex

Let `(C, D)` be a relative `G`-complex and `E ⊇ D` an invariant closed subset that is a union of
`D` and of cells. Then `(C, E)` is a relative `G`-complex (T. tom Dieck, *Transformation Groups*,
II.1, p. 99): its skeleta are `E ∪ X_{n-1}` and its `n`-cells are the `n`-cells of `(C, D)` not
in `E`.

* `TopComb.GCellAttachment.relUnion`: one family of cells. If `B` is obtained from `A` by attaching
  cells, every open cell meeting `E` has its closed cell in `E`, then `E ∪ B` is obtained from
  `E ∪ A` by attaching the cells disjoint from `E`.
* `TopComb.RelGCWComplex.IsSubcomplex.rel`: for a subcomplex `(E, D)` of `(C, D)`, the relative
  complex `(C, E)` with skeleta `E ∪ X_{n-1}`.
* `TopComb.IsCellularAction.toRelGCWComplex`: for a discrete group acting cellularly on a CW
  complex (tom Dieck II(1.15)) and an invariant subcomplex `E` in the sense of Mathlib, the
  relative `G`-complex `(C, E)` with skeleta `E ∪ X_{n-1}`, the orbits of the cells outside `E`
  as its equivariant cells.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

namespace TopComb

universe u v

namespace GCellAttachment

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {A B : Set X} {n : ℕ}

/-- **Attaching the cells outside a subcomplex.** If `B` is obtained from `A` by attaching the
cells of `c`, and `E` is a closed invariant set such that every open cell meeting `E` has its
closed cell in `E`, then `E ∪ B` is obtained from `E ∪ A` by attaching the cells of `c` that are
disjoint from `E` (for closed `A`). -/
def relUnion (c : GCellAttachment.{u, v, u} G A B n) (hA : IsClosed A) (E : Set X)
    (hEc : IsClosed E)
    (hEG : ∀ (g : G), ∀ x ∈ E, g • x ∈ E)
    (hE : ∀ j, (c.openCell j ∩ E).Nonempty → c.closedCell j ⊆ E) :
    GCellAttachment.{u, v, u} G (E ∪ A) (E ∪ B) n where
  ι := {j : c.ι // ¬ (c.openCell j ∩ E).Nonempty}
  isotropy j := c.isotropy j.1
  isClosed_isotropy j := c.isClosed_isotropy j.1
  charMap j := c.charMap j.1
  smul_charMap j := c.smul_charMap j.1
  subset := union_subset_union_right _ c.subset
  smul_mem_base g x hx := hx.imp (hEG g x) (c.smul_mem_base g x)
  smul_charMap_mem j g x := .inr (c.smul_charMap_mem j.1 g x)
  charMap_mem_base j x hx := .inr (c.charMap_mem_base j.1 x hx)
  charMap_notMem_base j x hx h := by
    rcases h with h | h
    · refine j.2 ⟨c.charMap j.1 x, ?_, h⟩
      simpa using c.smul_charMap_mem_openCell j.1 1 hx
    · exact c.charMap_notMem_base j.1 x hx h
  injective hx hx' h := by
    obtain ⟨h1, h2, h3⟩ := c.injective hx hx' h
    exact ⟨Subtype.ext h1, h2, h3⟩
  exists_eq y hy hyn := by
    have hyE : y ∉ E := fun h ↦ hyn (.inl h)
    have hyA : y ∉ A := fun h ↦ hyn (.inr h)
    have hyB : y ∈ B := hy.resolve_left hyE
    obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq y hyB hyA
    refine ⟨⟨j, fun hj ↦ hyE ?_⟩, g, x, hx, rfl⟩
    exact hE j hj ((c.openCell_subset_closedCell j) (c.smul_charMap_mem_openCell j g hx))
  isClosed_of S hS hSA hcell := by
    have hSE : IsClosed (S ∩ E) := by
      have : S ∩ E = (S ∩ (E ∪ A)) ∩ E := by
        rw [inter_assoc, inter_eq_right.2 subset_union_left]
      rw [this]
      exact hSA.inter hEc
    have hSB : IsClosed (S ∩ B) := by
      refine c.isClosed_of (S ∩ B) inter_subset_right ?_ fun j ↦ ?_
      · have : S ∩ B ∩ A = (S ∩ (E ∪ A)) ∩ A := by
          rw [inter_assoc, inter_eq_right.2 c.subset, inter_assoc,
            inter_eq_right.2 subset_union_right]
        rw [this]
        exact hSA.inter hA
      · have heq : {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ S ∩ B} =
            {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ S} := by
          ext p
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, c.smul_charMap_mem j p.1 p.2⟩⟩
        rw [heq]
        by_cases hj : (c.openCell j ∩ E).Nonempty
        · have : {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ S} =
              {p | c.cellMap j p ∈ S ∩ E} := by
            ext p
            exact ⟨fun h ↦ ⟨h, hE j hj ⟨p, rfl⟩⟩, fun h ↦ h.1⟩
          rw [this]
          exact hSE.preimage (c.continuous_cellMap j)
        · exact hcell ⟨j, hj⟩
    have : S = (S ∩ E) ∪ (S ∩ B) := by
      rw [← inter_union_distrib_left, inter_eq_left.2 hS]
    rw [this]
    exact hSE.union hSB

end GCellAttachment

namespace RelGCWComplex

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X}

/-- The relative complex `(C, E)` built from skeleta `E ∪ X_{n-1}`, given the cell attachments
`X_{n-1} ⊆ X_n` of `(C, D)` and a closed invariant set `E ⊇ D`, `E ⊆ C`, such that every open
cell meeting `E` has its closed cell in `E`. -/
def relOfCells (K : RelGCWComplex G C D) (E : Set X) (hEc : IsClosed E)
    (hEG : ∀ (g : G), ∀ x ∈ E, g • x ∈ E) (hDE : D ⊆ E) (hEC : E ⊆ C)
    (hE : ∀ n (j : K.cell n), (K.openCell n j ∩ E).Nonempty → K.closedCell n j ⊆ E) :
    RelGCWComplex G C E where
  skeletonLT n := E ∪ K.skeletonLT n
  skeletonLT_zero := by rw [K.skeletonLT_zero, union_eq_left.2 hDE]
  isGCellAttachment n :=
    ((K.cells n).relUnion (K.isClosed_skeletonLT n) E hEc hEG (hE n)).isGCellAttachment
  isClosed_base := hEc
  iUnion_skeletonLT := by rw [← union_iUnion, K.iUnion_skeletonLT, union_eq_right.2 hEC]
  isClosed_of_inter S hS hSn := K.isClosed_of_inter S hS fun n ↦ by
    have : S ∩ K.skeletonLT n = (S ∩ (E ∪ K.skeletonLT n)) ∩ K.skeletonLT n := by
      rw [inter_assoc, inter_eq_right.2 subset_union_right]
    rw [this]
    exact (hSn n).inter (K.isClosed_skeletonLT n)

@[simp] theorem relOfCells_skeletonLT (K : RelGCWComplex G C D) (E : Set X) (hEc : IsClosed E)
    (hEG : ∀ (g : G), ∀ x ∈ E, g • x ∈ E) (hDE : D ⊆ E) (hEC : E ⊆ C)
    (hE : ∀ n (j : K.cell n), (K.openCell n j ∩ E).Nonempty → K.closedCell n j ⊆ E) (n : ℕ) :
    (K.relOfCells E hEc hEG hDE hEC hE).skeletonLT n = E ∪ K.skeletonLT n := rfl

namespace IsSubcomplex

variable {K : RelGCWComplex G C D} {E : Set X}

/-- **The relative complex of a subcomplex** (tom Dieck, p. 99). For a subcomplex `(E, D)` of
`(C, D)`, the pair `(C, E)` is a relative `G`-complex with skeleta `E ∪ X_{n-1}`, whose `n`-cells
are the `n`-cells of `(C, D)` not in `E`. -/
def rel (hE : K.IsSubcomplex E D) : RelGCWComplex G C E :=
  K.relOfCells E hE.isClosed hE.smul_mem hE.base_subset hE.subset hE.closedCell_subset

@[simp] theorem rel_skeletonLT (hE : K.IsSubcomplex E D) (n : ℕ) :
    hE.rel.skeletonLT n = E ∪ K.skeletonLT n := rfl

end IsSubcomplex

end RelGCWComplex

section Cellular

open Topology.RelCWComplex

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

namespace IsCellularAction

variable {C : Set X} [CWComplex C] (h : IsCellularAction G C)

/-- For a cellular action and an invariant subcomplex `E` (in the sense of Mathlib), an open
`G`-cell of the orbit presentation `gCells` (tom Dieck II(1.15)) that meets `E` has its closed cell
in `E`. -/
theorem gCells_closedCell_subset (E : Subcomplex C)
    (hEG : ∀ (g : G), ∀ x ∈ (E : Set X), g • x ∈ (E : Set X)) (n : ℕ)
    (j : (h.gCells n).ι) (hj : ((h.gCells n).openCell j ∩ E).Nonempty) :
    (h.gCells n).closedCell j ⊆ E := by
  obtain ⟨_, ⟨g, x, hx, rfl⟩, hyE⟩ := hj
  have hmem : (h.gCells n).charMap j x ∈ (E : Set X) := by
    simpa using hEG g⁻¹ _ hyE
  have hI : j.out ∈ E.I n := by
    by_contra hI
    refine disjoint_left.1 (Subcomplex.disjoint_openCell_subcomplex_of_notMem E hI) ?_ hmem
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 hx)
  rintro _ ⟨⟨g', x'⟩, rfl⟩
  exact hEG g' _ (Subcomplex.closedCell_subset_of_mem E hI (mem_image_of_mem _ x'.2))

/-- **A cellular action relative to an invariant subcomplex.** For a discrete group acting
cellularly on a CW complex `C` (tom Dieck II(1.15)) and an invariant subcomplex `E` in the sense
of Mathlib, `(C, E)` is a relative `G`-complex with skeleta `E ∪ X_{n-1}`; its `n`-cells are the
orbits of the `n`-cells of `C` outside `E`. -/
@[simps]
def toRelGCWComplex (E : Subcomplex C)
    (hEG : ∀ (g : G), ∀ x ∈ (E : Set X), g • x ∈ (E : Set X)) :
    RelGCWComplex G C (E : Set X) where
  skeletonLT n := (E : Set X) ∪ (skeletonLT C n : Set X)
  skeletonLT_zero := by simp [CWComplex.skeletonLT_zero_eq_empty]
  isGCellAttachment n :=
    ((h.gCells n).relUnion (skeletonLT C n).closed E E.closed hEG
      (h.gCells_closedCell_subset E hEG n)).isGCellAttachment
  isClosed_base := E.closed
  iUnion_skeletonLT := by
    rw [← union_iUnion, CWComplex.iUnion_skeletonLT_eq_complex, union_eq_right.2 E.subset_complex]
  isClosed_of_inter S hS hSn := h.toGCWComplex.isClosed_of_inter S hS fun n ↦ by
    have : S ∩ h.toGCWComplex.skeletonLT n =
        (S ∩ ((E : Set X) ∪ (skeletonLT C n : Set X))) ∩ (skeletonLT C n : Set X) := by
      rw [inter_assoc, inter_eq_right.2 subset_union_right, toGCWComplex_skeletonLT]
    rw [this]
    exact (hSn n).inter (skeletonLT C n).closed

end IsCellularAction

end Cellular

end TopComb
