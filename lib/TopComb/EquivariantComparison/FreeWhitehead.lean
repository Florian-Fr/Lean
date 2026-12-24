module

public import TopComb.EquivariantComparison.GMap

/-!
# The equivariant Whitehead theorem for free actions

For `G`-CW complexes with free actions, an equivariant map is an equivariant homotopy equivalence if
the underlying map is a homotopy equivalence
(`RelGCWComplex.exists_equivariantHomotopyEquiv_of_free`). This is the case of the equivariant
Whitehead theorem in which the fixed point sets of all nontrivial subgroups are empty.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II (2.7).
-/

public section

open Set
open scoped ContinuousMap

namespace TopComb

variable {G : Type*} [Group G] {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G Y] [MulAction G Z]

/-- All points are fixed by the trivial subgroup. -/
private def fixedPointsBotHomeomorph (G Y : Type*) [Group G] [TopologicalSpace Y]
    [MulAction G Y] : MulAction.fixedPoints (⊥ : Subgroup G) Y ≃ₜ Y where
  toFun := Subtype.val
  invFun y := ⟨y, fun h => by
    rw [Subgroup.smul_def, Subgroup.mem_bot.1 h.2, one_smul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

omit [TopologicalSpace Y] in
/-- A nontrivial subgroup has no fixed points in a free action. -/
theorem isEmpty_fixedPoints_of_isFreeAction (hY : IsFreeAction G Y) {H : Subgroup G} (hH : H ≠ ⊥) :
    IsEmpty (MulAction.fixedPoints H Y) := by
  obtain ⟨h, hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hH
  exact ⟨fun y => hne (Subtype.ext (hY (y.2 h)))⟩

namespace RelGCWComplex

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G Y] [ContinuousSMul G Z]

/-- **The equivariant Whitehead theorem for free actions.** An equivariant map between `G`-CW
complexes with free actions is an equivariant homotopy equivalence if it is a homotopy
equivalence. -/
theorem exists_equivariantHomotopyEquiv_of_free (KY : RelGCWComplex G (univ : Set Y) ∅)
    (KZ : RelGCWComplex G (univ : Set Z) ∅) (hY : IsFreeAction G Y) (hZ : IsFreeAction G Z)
    (f : EquivariantMap G Y Z) (hf : ∃ e : Y ≃ₕ Z, e.toFun = f.toContinuousMap) :
    ∃ e : EquivariantHomotopyEquiv G Y Z, e.toFun = f := by
  refine KY.exists_equivariantHomotopyEquiv KZ f fun H _ => ?_
  by_cases hH : H = ⊥
  · subst hH
    obtain ⟨e, he⟩ := hf
    refine ⟨((fixedPointsBotHomeomorph G Y).toHomotopyEquiv.trans e).trans
      (fixedPointsBotHomeomorph G Z).symm.toHomotopyEquiv,
      ContinuousMap.ext fun y => Subtype.ext ?_⟩
    exact congrFun (congrArg DFunLike.coe he) y.1
  · have := isEmpty_fixedPoints_of_isFreeAction hY hH
    have := isEmpty_fixedPoints_of_isFreeAction hZ hH
    refine ⟨(Homeomorph.empty (X := MulAction.fixedPoints H Y)
      (Y := MulAction.fixedPoints H Z)).toHomotopyEquiv, ?_⟩
    exact ContinuousMap.ext fun y => isEmptyElim y

end RelGCWComplex

end TopComb
