module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import TopComb.CW.FacePoset
public import TopComb.CW.Regular

/-!
# Finite regular CW complexes from embedded balls

Let `X` be a Hausdorff space with a finite family of embedded closed balls `c i`. Suppose that the
images of the open balls are disjoint, that the closed balls cover `X`, and that every point of the
boundary of a ball lies in a ball of the family of smaller dimension. Then `X` is a regular CW
complex and the balls are its closed cells.

* `TopComb.CellPosets.BallFamily`: such a family.
* `TopComb.CellPosets.BallFamily.cwComplex`: the CW structure;
  `TopComb.CellPosets.BallFamily.isRegularCW`: it is regular.
* `TopComb.CellPosets.BallFamily.facePosetIso`: if the index set is a partial order such that
  `i ≤ j` if and only if the ball of `i` lies in the ball of `j`, then it is isomorphic to the face
  poset.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Function
open Topology.RelCWComplex (closedCell openCell)

universe u

namespace TopComb.CellPosets

/-- A finite family of embedded closed balls in a space `X`, whose open balls are disjoint, whose
closed balls cover `X`, and such that the boundary of every ball lies in the union of the balls of
smaller dimension. -/
structure BallFamily (X : Type u) [TopologicalSpace X] (I : Type u) where
  /-- The dimension of a ball. -/
  dim : I → ℕ
  /-- The embedding of a ball. -/
  toFun : ∀ i, closedBall (0 : Fin (dim i) → ℝ) 1 → X
  continuous_toFun : ∀ i, Continuous (toFun i)
  injective_toFun : ∀ i, Injective (toFun i)
  eq_of_mem : ∀ i j v w, ‖v.1‖ < 1 → ‖w.1‖ < 1 → toFun i v = toFun j w → i = j
  frontier : ∀ i v, ‖v.1‖ = 1 → ∃ j, dim j < dim i ∧ toFun i v ∈ range (toFun j)
  cover : ∀ x, ∃ i, x ∈ range (toFun i)

namespace BallFamily

variable {X : Type u} [TopologicalSpace X] {I : Type u} (c : BallFamily X I)

/-- The embedding of a ball as a map on the whole vector space. -/
def ext (i : I) : (Fin (c.dim i) → ℝ) → X :=
  extend Subtype.val (c.toFun i) fun _ => c.toFun i ⟨0, by simp⟩

theorem ext_apply (i : I) {v : Fin (c.dim i) → ℝ} (hv : v ∈ closedBall (0 : Fin (c.dim i) → ℝ) 1) :
    c.ext i v = c.toFun i ⟨v, hv⟩ :=
  Subtype.val_injective.extend_apply (c.toFun i) _ ⟨v, hv⟩

theorem injOn_ext (i : I) : InjOn (c.ext i) (closedBall 0 1) := fun v hv w hw h => by
  rw [c.ext_apply i hv, c.ext_apply i hw] at h
  exact congrArg Subtype.val (c.injective_toFun i h)

theorem continuousOn_ext (i : I) : ContinuousOn (c.ext i) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (c.continuous_toFun i).congr fun v => (c.ext_apply i v.2).symm

theorem ext_image_closedBall (i : I) : c.ext i '' closedBall 0 1 = range (c.toFun i) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, (c.ext_apply i hv).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, v.2, c.ext_apply i v.2⟩

/-- The characteristic map of a ball. -/
def charMap (i : I) : PartialEquiv (Fin (c.dim i) → ℝ) X :=
  ((c.injOn_ext i).mono ball_subset_closedBall).toPartialEquiv _ (ball 0 1)

theorem continuousOn_charMap_symm [T2Space X] (i : I) :
    ContinuousOn (c.charMap i).symm (c.charMap i).target := by
  have he : IsEmbedding (c.toFun i) :=
    ((c.continuous_toFun i).isClosedEmbedding (c.injective_toFun i)).isEmbedding
  have ht : (c.charMap i).target ⊆ range (c.toFun i) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, ball_subset_closedBall hv⟩, (c.ext_apply i (ball_subset_closedBall hv)).symm⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtype_val.comp (he.toHomeomorph.symm.continuous.comp
    (continuous_inclusion ht))).congr ?_
  rintro ⟨_, v, hv, rfl⟩
  have h1 : inclusion ht ⟨c.ext i v, v, hv, rfl⟩ =
      he.toHomeomorph ⟨v, ball_subset_closedBall hv⟩ :=
    Subtype.ext (c.ext_apply i (ball_subset_closedBall hv))
  change ((he.toHomeomorph.symm (inclusion ht ⟨c.ext i v, v, hv, rfl⟩)) : Fin (c.dim i) → ℝ) = _
  rw [h1, Homeomorph.symm_apply_apply]
  exact ((c.charMap i).left_inv hv).symm

/-- The cells of dimension `n`. -/
abbrev Cell (n : ℕ) : Type u := {i : I // c.dim i = n}

/-- The cell of a ball. -/
def cellOf (i : I) : c.Cell (c.dim i) := ⟨i, rfl⟩

/-- The characteristic map of a cell. -/
def cellMap : ∀ (n : ℕ) (_ : c.Cell n), PartialEquiv (Fin n → ℝ) X
  | _, ⟨i, rfl⟩ => c.charMap i

variable [T2Space X] [Finite I]

/-- **The CW structure of a family of balls.** -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set X) :=
  CWComplex.mkFinite univ c.Cell c.cellMap
    (by
      obtain ⟨n, hn⟩ := (finite_range c.dim).bddAbove
      exact Filter.eventually_atTop.mpr ⟨n + 1, fun m hm =>
        ⟨fun i => by have := hn ⟨i.1, rfl⟩; have := i.2; omega⟩⟩)
    (fun _ => inferInstance)
    (by rintro _ ⟨i, rfl⟩; rfl)
    (by rintro _ ⟨i, rfl⟩; exact c.continuousOn_ext i)
    (by rintro _ ⟨i, rfl⟩; exact c.continuousOn_charMap_symm i)
    (by
      rintro ⟨_, i, rfl⟩ - ⟨_, j, rfl⟩ - hne
      refine disjoint_left.mpr ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
      refine hne ?_
      have hv' := ball_subset_closedBall hv
      have hw' := ball_subset_closedBall hw
      change c.ext j w = c.ext i v at h
      rw [c.ext_apply j hw', c.ext_apply i hv'] at h
      obtain rfl := c.eq_of_mem i j _ _ (mem_ball_zero_iff.mp hv) (mem_ball_zero_iff.mp hw) h.symm
      rfl)
    (by
      rintro _ ⟨i, rfl⟩ v hv
      obtain ⟨j, hj, hv'⟩ := c.frontier i ⟨v, sphere_subset_closedBall hv⟩
        (mem_sphere_zero_iff_norm.mp hv)
      refine mem_iUnion₂.mpr ⟨c.dim j, hj, mem_iUnion.mpr ⟨⟨j, rfl⟩, ?_⟩⟩
      change c.ext i v ∈ c.ext j '' closedBall 0 1
      rwa [c.ext_image_closedBall, c.ext_apply i (sphere_subset_closedBall hv)])
    (by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := c.cover x
      refine mem_iUnion₂.mpr ⟨c.dim i, ⟨i, rfl⟩, ?_⟩
      change x ∈ c.ext i '' closedBall 0 1
      rwa [c.ext_image_closedBall])

theorem finite_cwComplex :
    letI := c.cwComplex
    RelCWComplex.Finite (univ : Set X) := CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- The closed cells are the balls. -/
theorem closedCell_eq (i : I) :
    letI := c.cwComplex
    closedCell (C := (univ : Set X)) (c.dim i) (c.cellOf i) = range (c.toFun i) :=
  c.ext_image_closedBall i

/-- The CW structure is regular. -/
theorem isRegularCW :
    letI := c.cwComplex
    CW.IsRegularCW (univ : Set X) := by
  let _ := c.cwComplex
  refine ⟨?_⟩
  rintro _ ⟨i, rfl⟩
  exact c.injOn_ext i

/-- **The face poset.** If the index set is ordered by the inclusion of the balls, it is isomorphic
to the poset of the closed cells. -/
def facePosetIso [PartialOrder I]
    (h : ∀ i j, range (c.toFun i) ⊆ range (c.toFun j) ↔ i ≤ j) :
    letI := c.cwComplex
    I ≃o CW.FacePoset X :=
  letI := c.cwComplex
  { toEquiv := Equiv.ofBijective
      (fun i => CW.FacePoset.mk (X := X) (n := c.dim i) (c.cellOf i)) (by
        constructor
        · intro i j hij
          have hij' := congrArg Subtype.val hij
          change closedCell (C := (univ : Set X)) (c.dim i) (c.cellOf i) =
            closedCell (C := (univ : Set X)) (c.dim j) (c.cellOf j) at hij'
          rw [c.closedCell_eq, c.closedCell_eq] at hij'
          exact le_antisymm ((h i j).mp hij'.subset) ((h j i).mp hij'.superset)
        · rintro ⟨_, _, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩)
    map_rel_iff' := fun {i j} => by
      change closedCell (C := (univ : Set X)) (c.dim i) (c.cellOf i) ⊆
        closedCell (C := (univ : Set X)) (c.dim j) (c.cellOf j) ↔ _
      rw [c.closedCell_eq, c.closedCell_eq]
      exact h i j }

theorem facePosetIso_apply [PartialOrder I]
    (h : ∀ i j, range (c.toFun i) ⊆ range (c.toFun j) ↔ i ≤ j) (i : I) :
    letI := c.cwComplex
    (c.facePosetIso h i).1 = range (c.toFun i) := c.closedCell_eq i

end BallFamily

end TopComb.CellPosets
