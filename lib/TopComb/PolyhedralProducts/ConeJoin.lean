module

public import TopComb.PolyhedralProducts.Basic
public import TopComb.TransformationGroups.FamilyJoin.Absorption

/-!
# Joins as polyhedral products of cones

Let `CX = X * pt` be the cone on a space `X`, with the base `X ⊆ CX`. For a finite nonempty family
of spaces `X j` with the simplex `Δ` on the set of indices,

`(CX, X)^{∂Δ} ≅ *_j X j`

(`TopComb.PolyhedralProducts.coneBoundaryHomeomorph`). The join and the cones have the Milnor
topology, which is the coarsest one with continuous coordinates (`TopComb.IndexedMilnorJoin`,
`TopComb.MilnorJoinPair`). With this topology the theorem holds for arbitrary spaces. For two
compact Hausdorff spaces the Milnor topology is the quotient topology
(`TopComb.QuotientJoin.milnorJoinPairHomeomorph`).

A point of the left-hand side is a family `(s j • x j)` with weights `s j ∈ [0, 1]` such that at
least one weight is `1`; a point of the join is such a family with `∑ s j = 1`. The homeomorphism
divides the weights by their sum, and its inverse divides them by their maximum.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Section 4.2.
-/

@[expose] public section

open Set Topology PreAbstractSimplicialComplex

noncomputable section

namespace TopComb.PolyhedralProducts

universe u

/-- The base `X` of the cone `CX = X * pt`: the points at which the weight of the cone point is
zero. -/
def milnorConeBase (X : Type u) : Set (MilnorJoinPair X PUnit.{1}) := {z | z.weight true = 0}

variable {J : Type*} [Fintype J] [Nonempty J] {X : J → Type u} [∀ j, TopologicalSpace (X j)]

namespace ConeJoin

/-- The weight of the coordinate in `X`. -/
def wt {X : Type u} (z : MilnorJoinPair X PUnit.{1}) : ℝ := 1 - z.weight true

theorem wt_nonneg {X : Type u} (z : MilnorJoinPair X PUnit.{1}) : 0 ≤ wt z :=
  sub_nonneg.mpr (z.weight_le_one _)

theorem wt_le_one {X : Type u} (z : MilnorJoinPair X PUnit.{1}) : wt z ≤ 1 :=
  sub_le_self _ (z.nonneg _)

theorem continuous_wt {X : Type u} [TopologicalSpace X] :
    Continuous (wt : MilnorJoinPair X PUnit.{1} → ℝ) :=
  continuous_const.sub (IndexedMilnorJoin.continuous_weight true)

omit [∀ j, TopologicalSpace (X j)] in
theorem mem_iff {z : ∀ j, MilnorJoinPair (X j) PUnit.{1}} :
    z ∈ polyhedralProduct (simplexBoundary Finset.univ) (fun j => milnorConeBase (X j)) ↔
      ∃ j, wt (z j) = 1 := by
  rw [mem_polyhedralProduct_simplexBoundary]
  simp [milnorConeBase, wt]

/-- The sum of the weights. -/
def total (z : ∀ j, MilnorJoinPair (X j) PUnit.{1}) : ℝ := ∑ j, wt (z j)

omit [Nonempty J] [∀ j, TopologicalSpace (X j)] in
theorem total_pos {z : ∀ j, MilnorJoinPair (X j) PUnit.{1}} (hz : ∃ j, wt (z j) = 1) :
    0 < total z := by
  obtain ⟨j, hj⟩ := hz
  exact Finset.sum_pos' (fun i _ => wt_nonneg _) ⟨j, Finset.mem_univ j, by rw [hj]; exact one_pos⟩

/-- The largest weight of a point of the join. -/
def top (w : IndexedMilnorJoin X) : ℝ := Finset.univ.sup' Finset.univ_nonempty w.weight

omit [∀ j, TopologicalSpace (X j)] in
theorem le_top (w : IndexedMilnorJoin X) (j : J) : w.weight j ≤ top w :=
  Finset.le_sup' w.weight (Finset.mem_univ j)

omit [∀ j, TopologicalSpace (X j)] in
theorem top_pos (w : IndexedMilnorJoin X) : 0 < top w := by
  obtain ⟨j, hj⟩ := w.exists_pos
  exact hj.trans_le (le_top w j)

theorem continuous_top : Continuous (top : IndexedMilnorJoin X → ℝ) :=
  Continuous.finset_sup'_apply _ fun j _ => IndexedMilnorJoin.continuous_weight j

omit [Nonempty J] [∀ j, TopologicalSpace (X j)] in
theorem sum_weight (w : IndexedMilnorJoin X) : ∑ j, w.weight j = 1 :=
  (hasSum_fintype w.weight).unique w.sum

/-- The point of the join given by a point of the polyhedral product: the weights are divided by
their sum. -/
def toJoin (z : polyhedralProduct (simplexBoundary (Finset.univ : Finset J))
    (fun j => milnorConeBase (X j))) : IndexedMilnorJoin X where
  weight j := wt (z.1 j) / total z.1
  nonneg j := div_nonneg (wt_nonneg _) (total_pos (mem_iff.mp z.2)).le
  finite := toFinite _
  sum := by
    have h : ∑ j, wt (z.1 j) / total z.1 = 1 := by
      rw [← Finset.sum_div]
      exact div_self (total_pos (mem_iff.mp z.2)).ne'
    exact h ▸ hasSum_fintype _
  label j h := (z.1 j).fst ((div_pos_iff_of_pos_right (total_pos (mem_iff.mp z.2))).mp h)

theorem continuous_toJoin : Continuous (toJoin (X := X)) := by
  refine IndexedMilnorJoin.continuous (fun j => ?_) fun j => ?_
  · refine Continuous.div ?_ ?_ fun z => (total_pos (mem_iff.mp z.2)).ne'
    · exact continuous_wt.comp ((continuous_apply j).comp continuous_subtype_val)
    · exact continuous_finsetSum _ fun i _ =>
        continuous_wt.comp ((continuous_apply i).comp continuous_subtype_val)
  · let r : {z // 0 < (toJoin (X := X) z).weight j} →
        {z : MilnorJoinPair (X j) PUnit.{1} // 0 < 1 - z.weight true} := fun z =>
      ⟨z.1.1 j, (div_pos_iff_of_pos_right (total_pos (mem_iff.mp z.1.2))).mp z.2⟩
    exact MilnorJoinPair.continuous_fst.comp (f := r) (((continuous_apply j).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)

/-- A coordinate of the point of the polyhedral product given by a point of the join: the weights
are divided by their maximum. -/
def ofJoinCoord (w : IndexedMilnorJoin X) (j : J) : MilnorJoinPair (X j) PUnit.{1} :=
  MilnorJoinPair.pair (1 - w.weight j / top w)
    (sub_nonneg.mpr ((div_le_one (top_pos w)).mpr (le_top w j)))
    (sub_le_self _ (div_nonneg (w.nonneg j) (top_pos w).le))
    (fun h => w.label j ((div_pos_iff_of_pos_right (top_pos w)).mp (by simpa using h)))
    fun _ => PUnit.unit

omit [∀ j, TopologicalSpace (X j)] in
theorem wt_ofJoinCoord (w : IndexedMilnorJoin X) (j : J) :
    wt (ofJoinCoord w j) = w.weight j / top w := sub_sub_cancel _ _

omit [∀ j, TopologicalSpace (X j)] in
theorem exists_wt_ofJoinCoord (w : IndexedMilnorJoin X) : ∃ j, wt (ofJoinCoord w j) = 1 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w.weight
  refine ⟨j, ?_⟩
  rw [wt_ofJoinCoord, top, hj, ← hj]
  exact div_self (top_pos w).ne'

/-- The point of the polyhedral product given by a point of the join. -/
def ofJoin (w : IndexedMilnorJoin X) :
    polyhedralProduct (simplexBoundary (Finset.univ : Finset J)) (fun j => milnorConeBase (X j)) :=
  ⟨ofJoinCoord w, mem_iff.mpr (exists_wt_ofJoinCoord w)⟩

theorem continuous_ofJoin : Continuous (ofJoin (X := X)) := by
  refine (continuous_pi fun j => MilnorJoinPair.continuous_pair ?_ ?_ ?_).subtype_mk _
  · exact continuous_const.sub ((IndexedMilnorJoin.continuous_weight j).div continuous_top
      fun w => (top_pos w).ne')
  · let r : {w : IndexedMilnorJoin X // 0 < 1 - (1 - w.weight j / top w)} →
        {w : IndexedMilnorJoin X // 0 < w.weight j} := fun w =>
      ⟨w.1, (div_pos_iff_of_pos_right (top_pos w.1)).mp (by simpa using w.2)⟩
    exact (IndexedMilnorJoin.continuous_label j).comp (f := r)
      (continuous_subtype_val.subtype_mk _)
  · exact continuous_const

omit [∀ j, TopologicalSpace (X j)] in
theorem ofJoin_toJoin (z : polyhedralProduct (simplexBoundary (Finset.univ : Finset J))
    (fun j => milnorConeBase (X j))) : ofJoin (toJoin z) = z := by
  have hz := mem_iff.mp z.2
  have ht := total_pos hz
  have htop : top (toJoin z) = 1 / total z.1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
    · exact div_le_div_of_nonneg_right (wt_le_one _) ht.le
    · obtain ⟨j, hj⟩ := hz
      have := le_top (toJoin z) j
      rwa [show (toJoin z).weight j = 1 / total z.1 by rw [← hj]; rfl] at this
  have hw : ∀ j, (toJoin z).weight j / top (toJoin z) = wt (z.1 j) := fun j => by
    rw [htop]
    change wt (z.1 j) / total z.1 / (1 / total z.1) = _
    field_simp
  refine Subtype.ext (funext fun j => MilnorJoinPair.ext' ?_ (fun _ _ => rfl) fun _ _ => rfl)
  change 1 - (toJoin z).weight j / top (toJoin z) = _
  rw [hw, wt, sub_sub_cancel]

omit [∀ j, TopologicalSpace (X j)] in
theorem toJoin_ofJoin (w : IndexedMilnorJoin X) : toJoin (ofJoin w) = w := by
  have ht : total (ofJoinCoord w) = 1 / top w := by
    rw [total, Finset.sum_congr rfl fun j _ => wt_ofJoinCoord w j, ← Finset.sum_div, sum_weight]
  refine IndexedMilnorJoin.ext (fun j => ?_) fun _ _ _ => rfl
  change wt (ofJoinCoord w j) / total (ofJoinCoord w) = _
  have := top_pos w
  rw [ht, wt_ofJoinCoord]
  field_simp

end ConeJoin

/-- **The polyhedral product of the cones over the boundary of a simplex is the join**:
`(CX, X)^{∂Δ} ≅ *_j X j` for a finite nonempty family of spaces. The cones and the join have the
Milnor topology. -/
def coneBoundaryHomeomorph (X : J → Type u) [∀ j, TopologicalSpace (X j)] :
    polyhedralProduct (simplexBoundary (Finset.univ : Finset J)) (fun j => milnorConeBase (X j)) ≃ₜ
      IndexedMilnorJoin X where
  toFun := ConeJoin.toJoin
  invFun := ConeJoin.ofJoin
  left_inv := ConeJoin.ofJoin_toJoin
  right_inv := ConeJoin.toJoin_ofJoin
  continuous_toFun := ConeJoin.continuous_toJoin
  continuous_invFun := ConeJoin.continuous_ofJoin

end TopComb.PolyhedralProducts
