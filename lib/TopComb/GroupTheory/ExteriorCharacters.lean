module

public import TopComb.GroupTheory.ExteriorRational

/-!
# Moving exterior characters and the cyclic subgroup coefficients

We identify the numbers of tom Dieck II (5.10) for honest representations
with generator sums of virtual character quotients on the actual cyclic
subgroup. In particular they are rational and the coefficient of the
trivial subgroup is one.
-/

@[expose] public section

noncomputable section

open TauCeti Subgroup Finset
open scoped Classical

namespace TopComb.ExteriorCharacters

variable {k G : Type*} [RCLike k] [Group G] [TopologicalSpace G]

section Compact

variable [IsTopologicalGroup G] [CompactSpace G]

@[simp] theorem value_one (V : ContFDRep k G) : value V 1 = 1 := by
  have h : generator (1 : G) = 1 := Subtype.ext rfl
  have hn := (character_contLambda_ne_zero (movingAt V 1) (generator 1)).mp (value_ne_zero V 1)
  rw [h, map_one] at hn
  have hz : (1 : Module.End k (movingAt V 1).obj.V) = 0 := by
    ext v
    exact hn v rfl
  rw [value_det, h, map_one, sub_eq_self.mpr hz, map_one]

@[simp] theorem ratio_one (V W : ContFDRep k G) : ratio W V 1 = 1 := by
  rw [ratio, value_one, value_one, div_one]

end Compact

variable [Fintype G] [DiscreteTopology G] (V W : ContFDRep k G)

/-- Class of the alternating exterior sum of the moving part on a subgroup. -/
def movingEuler (C : Subgroup G) : repRing k C :=
  contRepRingToRepRing k C
    (contLambda (moving (restrict C.subtype continuous_subtype_val V)))

theorem value_on {C : Subgroup G} (g : G) (hg : g ∈ C) (hc : cyclic g = C) :
    value V g = repRingCharacter k C (movingEuler V C) ⟨g, hg⟩ := by
  subst C
  rfl

theorem value_on_generator (C : Subgroup G) (g : C) (hg : orderOf g = Nat.card C) :
    value V g.val = repRingCharacter k C (movingEuler V C) g := by
  have he : zpowers g.val = C := by
    refine Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr g.property) ?_
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hg]
  have hc : cyclic g.val = C := by
    rw [cyclic, he]
    exact le_antisymm (C.topologicalClosure_minimal le_rfl (isClosed_discrete _))
      C.le_topologicalClosure
  exact value_on V _ g.property hc

theorem number_quotient (C : Subgroup G) :
    number V W C = ∑ g : C, if orderOf g = Nat.card C then
      repRingCharacter k C (movingEuler W C) g / repRingCharacter k C (movingEuler V C) g
      else 0 := by
  rw [number, genSum_eq_sum_full_order]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs with hg
  · rw [ratio, value_on_generator W C g hg, value_on_generator V C g hg]
  · rfl

/-- Rationality for the moving characters of arbitrary real or complex representations. -/
theorem number_rat (C : Subgroup G) : ∃ q : ℚ, number V W C = q := by
  by_cases hc : IsCyclic C
  · rw [number_quotient]
    exact generator_quotient_rat _ _ (fun g hg => by
      rw [← value_on_generator V C g hg]
      exact value_ne_zero V _)
  exact ⟨0, by rw [number_noncyclic V W hc, Rat.cast_zero]⟩

@[simp] theorem number_bot : number V W ⊥ = 1 := by
  have h (g : (⊥ : Subgroup G)) : g.val = 1 := g.property
  rw [number, genSum_eq_sum_full_order]
  simp [h]
  exact Subsingleton.elim _ _

/-- For equal representations the coefficient is the number of generators. -/
theorem number_self (C : Subgroup G) :
    number V V C = ((Finset.univ.filter fun g : C => orderOf g = Nat.card C).card : k) := by
  rw [number, genSum_eq_sum_full_order, ← Finset.sum_filter]
  simp

end TopComb.ExteriorCharacters
