module

public import TopComb.Covering.UniversalDiscrete
import Mathlib.Topology.Algebra.Order.Field

/-!
# Free actions on contractible spaces which are not principal

A free action of a discrete group `Γ` on a contractible space `E` by homeomorphisms does not always
make `E` equivariantly homotopy equivalent to the universal space `EΓ`: the additive group of the
rational numbers acts freely on the real line by translations, and there is no equivariant map from
the line to the universal space (`TopComb.isEmpty_equivariantMap_real_universalGSpace`). The reason
is that the numbers `1 / n` converge to `0`, while each point of the universal space has a
neighbourhood which is disjoint from its translates.

Thus in the uniqueness theorem for contractible spaces with a free action
(`TopComb.nonempty_equivariantHomotopyEquiv_of_contractible`) a condition such as "the action is
numerable and principal" or "the space is a CW complex and the action is cellular" is necessary.
-/

@[expose] public section

open Set Topology MulAction TauCeti Filter

namespace TopComb

/-- If there is an equivariant map from a space `E` to the universal space of the discrete group
`Γ`, then each point of `E` has a neighbourhood which is disjoint from its translates under the
elements different from the unit element. -/
theorem _root_.EquivariantMap.exists_nhds_disjoint {Γ : Type*} [Group Γ] {E : Type*}
    [TopologicalSpace E] [MulAction Γ E] (w : EquivariantMap Γ E (universalGSpace Γ)) (e : E) :
    ∃ U ∈ 𝓝 e, ∀ g : Γ, ∀ x ∈ U, g • x ∈ U → g = 1 := by
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  obtain ⟨U, hU, h⟩ := (isQuotientCoveringMap_classifyingSpaceProj Γ).disjoint (w e)
  refine ⟨w ⁻¹' U, w.continuous.continuousAt hU, fun g x hx hgx ↦ h g ⟨g • w x, ⟨w x, hx, rfl⟩, ?_⟩⟩
  rwa [← w.map_smul]

/-- The action of the additive group of the rational numbers on the real line by translations,
written multiplicatively. -/
@[instance_reducible]
def ratTranslation : MulAction (Multiplicative ℚ) ℝ where
  smul q x := (q.toAdd : ℝ) + x
  one_smul x := by
    change ((0 : ℚ) : ℝ) + x = x
    simp
  mul_smul p q x := by
    change ((p.toAdd + q.toAdd : ℚ) : ℝ) + x = (p.toAdd : ℝ) + ((q.toAdd : ℝ) + x)
    push_cast
    ring

/-- The translations of the real line by rational numbers are a free action by homeomorphisms of a
discrete group on a contractible space, and there is no equivariant map from the line to the
universal space of this group. In particular the two contractible spaces are not equivariantly
homotopy equivalent. -/
theorem isEmpty_equivariantMap_real_universalGSpace :
    letI := ratTranslation
    IsFreeAction (Multiplicative ℚ) ℝ ∧ ContinuousConstSMul (Multiplicative ℚ) ℝ ∧
      ContractibleSpace ℝ ∧
      IsEmpty (EquivariantMap (Multiplicative ℚ) ℝ (universalGSpace (Multiplicative ℚ))) := by
  let := ratTranslation
  refine ⟨fun q x h ↦ ?_, ⟨fun q ↦ continuous_const.add continuous_id⟩, inferInstance, ⟨fun w ↦ ?_⟩⟩
  · have h : (q.toAdd : ℝ) + x = x := h
    have h : q.toAdd = 0 := by exact_mod_cast add_eq_right.1 h
    exact h
  · obtain ⟨U, hU, h⟩ := w.exists_nhds_disjoint 0
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, hn⟩ := (hlim.eventually hU).exists
    have h1 := h (Multiplicative.ofAdd (1 / ((n : ℚ) + 1))) 0 (mem_of_mem_nhds hU) (by
      change ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) + 0 ∈ U
      push_cast
      rw [add_zero]
      exact hn)
    have h2 : 1 / ((n : ℚ) + 1) = 0 := h1
    have : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
    exact this.ne' h2

end TopComb
