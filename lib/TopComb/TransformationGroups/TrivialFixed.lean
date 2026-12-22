module

public import TopComb.TransformationGroups.OneOrbitType

/-!
# Fixed sets of subgroups acting trivially

For extension theorems stated in terms of fixed sets, any subgroup acting trivially
on the target contributes a copy of the target itself. The case of the trivial
subgroup occurs in Lemma 1.17 and Corollary 1.4 of Kushkuley and Balanov.
-/

@[expose] public section

namespace TopComb

variable {G Y : Type*} [Group G] [TopologicalSpace Y] [MulAction G Y]

/-- Identify the fixed space of a subgroup of the action kernel with the whole space. -/
def fixedSubMulActionHomeomorphOfTrivial (H : Subgroup G)
    (h : ∀ g ∈ H, ∀ y : Y, g • y = y) : fixedSubMulAction H Y ≃ₜ Y where
  toFun y := y.1
  invFun y := ⟨y, fun g hg => h g hg y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- For the trivial isotropy type there is no fixed-point constraint. -/
def fixedSubMulActionBotHomeomorph (G Y : Type*) [Group G] [TopologicalSpace Y]
    [MulAction G Y] : fixedSubMulAction (⊥ : Subgroup G) Y ≃ₜ Y :=
  fixedSubMulActionHomeomorphOfTrivial ⊥ fun g hg y => by
    rw [Subgroup.mem_bot.mp hg, one_smul]

@[simp]
theorem fixedSubMulActionBotHomeomorph_apply (x : fixedSubMulAction (⊥ : Subgroup G) Y) :
    fixedSubMulActionBotHomeomorph G Y x = (x : Y) :=
  rfl

end TopComb
