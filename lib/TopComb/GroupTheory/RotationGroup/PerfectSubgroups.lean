module

public import TopComb.GroupTheory.RotationGroup.StandardSubgroups
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# The perfect closed subgroups of `SO(3)`

* `SquaresCommute.isSolvable`: a group in which all squares commute is solvable;
* `isPerfect_SO3`, `isPerfect_icosahedral`: `SO(3)` and the icosahedral group are perfect;
* `isPerfect_iff_exists_conj`: a closed subgroup of `SO(3)` is perfect if and only if it is trivial,
  conjugate to the icosahedral group or equal to `SO(3)`.
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped Pointwise commutatorElement

namespace TopComb.RotationGroup

/-- A group in which all squares commute is solvable. -/
theorem SquaresCommute.isSolvable {K : Type*} [Group K] (h : SquaresCommute K) :
    Group.IsSolvable K := by
  let S : Subgroup K := Subgroup.closure (range fun a : K => a * a)
  have hS : IsMulCommutative S := Subgroup.isMulCommutative_closure (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact h a b)
  have hle : commutator K ≤ S := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have h1 : ⁅a, b⁆ = a * b * (a * b) * (b⁻¹ * a⁻¹ * b * (b⁻¹ * a⁻¹ * b)) * (b⁻¹ * b⁻¹) := by
      rw [commutatorElement_def]
      group
    rw [h1]
    exact mul_mem (mul_mem (Subgroup.subset_closure ⟨_, rfl⟩) (Subgroup.subset_closure ⟨_, rfl⟩))
      (Subgroup.subset_closure ⟨_, rfl⟩)
  have h2 : Group.IsSolvable S := Group.isSolvable_of_comm fun a b => mul_comm' a b
  have h3 : Group.IsSolvable (commutator K) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
  exact Group.isSolvable_commutator_iff.mp h3

/-- The octahedral group is solvable. -/
lemma isSolvable_octahedralRotations : Group.IsSolvable octahedralRotations := by
  obtain ⟨e⟩ := nonempty_octahedral_mulEquiv
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (Nat.card_fin 4).le
  exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective

/-- The tetrahedral group is solvable. -/
lemma isSolvable_tetrahedralRotations : Group.IsSolvable tetrahedralRotations := by
  obtain ⟨e⟩ := nonempty_tetrahedral_mulEquiv
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (Nat.card_fin 4).le
  exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective

/-- The icosahedral group is perfect. -/
theorem isPerfect_icosahedral : Group.IsPerfect icosahedralRotations := by
  obtain ⟨e⟩ := nonempty_icosahedral_mulEquiv
  have : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    Group.isPerfect_def.mpr (commutator_alternatingGroup_eq_top (Nat.card_fin 5).ge)
  exact Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective

/-- Every rotation is conjugate to a rotation about the last coordinate axis. -/
lemma exists_conj_mem_axisRotations (A : SO3) : ∃ g : SO3, g * A * g⁻¹ ∈ axisRotations := by
  obtain ⟨v, hv, hAv⟩ := exists_unit_fixed A
  obtain ⟨g, hg⟩ := exists_mulVec_eq_e₃ hv
  refine ⟨g, mem_axisRotations.mpr ?_⟩
  rw [mul_mulVec, mul_mulVec, ← hg, ← mul_mulVec g⁻¹, inv_mul_cancel, one_mulVec, hAv]

/-- The group `SO(3)` is perfect: every rotation is a commutator. -/
theorem isPerfect_SO3 : Group.IsPerfect SO3 := by
  refine Group.isPerfect_def.mpr (eq_top_iff.mpr fun A _ => ?_)
  obtain ⟨g, hg⟩ := exists_conj_mem_axisRotations A
  obtain ⟨θ, hθ⟩ := mem_axisRotations_iff.mp hg
  have h1 : rotation θ = ⁅rotation (θ / 2), flip⁆ := by
    rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc flip, ← rotation_neg,
      flip_mul_rotation, neg_neg, mul_assoc, mul_inv_cancel, mul_one, ← rotation_add, add_halves]
  have h2 : g * A * g⁻¹ ∈ commutator SO3 := by
    rw [hθ, h1]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h3 : A = g⁻¹ * (g * A * g⁻¹) * g⁻¹⁻¹ := by group
  have h4 : (commutator SO3).Normal := inferInstance
  rw [h3]
  exact h4.conj_mem _ h2 _

/-- Conjugate subgroups are simultaneously perfect. -/
lemma isPerfect_conj_smul_iff {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Group.IsPerfect (MulAut.conj g • H : Subgroup G) ↔ Group.IsPerfect H := by
  have e := Subgroup.equivSMul (MulAut.conj g) H
  exact ⟨fun _ => Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective,
    fun _ => Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective⟩

/-- A closed subgroup of `SO(3)` which is not solvable is conjugate to the icosahedral group or
equal to `SO(3)`. -/
theorem exists_conj_icosahedral_or_eq_top {H : Subgroup SO3} (hH : IsClosed (H : Set SO3))
    (hs : ¬ Group.IsSolvable H) :
    (∃ g : SO3, MulAut.conj g • H = icosahedralRotations) ∨ H = ⊤ := by
  obtain ⟨t, g, h⟩ := exists_standardSubgroup hH
  have hs' : ¬ Group.IsSolvable t.toSubgroup := fun h1 => hs (by
    rw [← h] at h1
    exact Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.equivSMul (MulAut.conj g) H).toMonoidHom)
      (Subgroup.equivSMul (MulAut.conj g) H).injective)
  have hsq : t.isAxial ≠ true := fun h1 =>
    hs' ((StandardSubgroup.squaresCommute_toSubgroup_iff t).mpr h1).isSolvable
  rcases t with _ | _ | _ | _ | _ | _ | _ | _
  · refine Or.inr (eq_top_iff.mpr fun A _ => ?_)
    have h1 : MulAut.conj g • A ∈ MulAut.conj g • H := by
      rw [h]
      exact Subgroup.mem_top _
    exact Subgroup.smul_mem_pointwise_smul_iff.mp h1
  · exact absurd rfl hsq
  · exact absurd rfl hsq
  · exact Or.inl ⟨g, h⟩
  · exact absurd isSolvable_octahedralRotations hs'
  · exact absurd isSolvable_tetrahedralRotations hs'
  · exact absurd rfl hsq
  · exact absurd rfl hsq

/-- **The perfect closed subgroups of `SO(3)`** are the trivial group, the conjugates of the
icosahedral group and `SO(3)`. -/
theorem isPerfect_iff_exists_conj {H : Subgroup SO3} (hH : IsClosed (H : Set SO3)) :
    Group.IsPerfect H ↔
      H = ⊥ ∨ (∃ g : SO3, MulAut.conj g • H = icosahedralRotations) ∨ H = ⊤ := by
  constructor
  · intro h
    rcases eq_or_ne H ⊥ with h1 | h1
    · exact Or.inl h1
    · have := (Subgroup.nontrivial_iff_ne_bot H).mpr h1
      exact Or.inr (exists_conj_icosahedral_or_eq_top hH (Group.IsPerfect.not_isSolvable H))
  · rintro (rfl | ⟨g, hg⟩ | rfl)
    · infer_instance
    · rw [← isPerfect_conj_smul_iff g, hg]
      exact isPerfect_icosahedral
    · exact Group.IsPerfect.top_iff.mpr isPerfect_SO3

end TopComb.RotationGroup
