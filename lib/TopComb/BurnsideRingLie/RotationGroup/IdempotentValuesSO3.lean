module

public import TopComb.BurnsideRingLie.RotationGroup.CongruencesSO3
public import TopComb.BurnsideRingLie.Idempotents

/-!
# Functions with the values `0` and `1` in the Burnside ring of `SO(3)`

* `mem_range_ghost_SO3_iff_of_zero_or_one`: a function `z : φ(SO(3)) → {0, 1}` belongs to the image
  of `A(SO(3))` if and only if it is constant on the classes of the groups different from `SO(3)`
  and from the icosahedral group;
* `mark_eq_of_isIdempotentElem`: the values of the idempotents of `A(SO(3))`;
* `not_isSolvable_icosahedral`: the icosahedral group is not solvable;
* `exists_isIdempotentElem_icosahedral`: there is an idempotent with the value `1` at the
  icosahedral group and the value `0` at the other groups of the list except possibly `SO(3)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Pointwise

namespace TopComb.RotationGroup

open WeylSubgroup LieBurnsideRing

/-- A continuous function on `φ(SO(3))` with values in `{0, 1}` belongs to the image of `A(SO(3))`
if and only if it has the same value at all classes different from those of `SO(3)` and of the
icosahedral group. -/
theorem mem_range_ghost_SO3_iff_of_zero_or_one {z : LocallyConstant (finiteWeylClasses SO3) ℤ}
    (hz : ∀ c, z c = 0 ∨ z c = 1) :
    z ∈ (ghost SO3).range ↔
      ∀ t : WeylSubgroup, t ≠ .all → t ≠ .icosahedral → z (cls t) = z (cls .circleNormalizer) := by
  have key {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (h : a ≡ b [ZMOD 2]) : a = b := by
    rw [modEq_two_iff] at h
    lia
  rw [mem_range_ghost_SO3_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hD (n : ℕ) (hn : 3 ≤ n) : z (cls (.dihedral n (by lia))) = z (cls .circleNormalizer) := by
      have hn' (j : ℕ) : 3 ≤ 2 ^ j * n := hn.trans (Nat.le_mul_of_pos_left n (by positivity))
      have h5 (j : ℕ) : z (cls (.dihedral (2 ^ j * n) (by have := hn' j; lia))) =
          z (cls (.dihedral n (by lia))) := by
        induction j with
        | zero => simp only [pow_zero, one_mul]
        | succ j ih =>
          rw [← ih]
          simp only [pow_succ', mul_assoc]
          exact (key (hz _) (hz _) (h1 _ (hn' j))).symm
      have h6 : Tendsto (fun j => 2 ^ j * n) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const' (by lia)
      obtain ⟨j, hj⟩ := (eventually_apply_dihedral_eq z (n := fun j => 2 ^ j * n)
        (fun j => by have := hn' j; lia) h6).exists
      exact (h5 j).symm.trans hj
    rw [Int.modEq_zero_iff_dvd] at h4
    have h5 := hz (cls (.dihedral 2 le_rfl))
    have h6 := hz (cls .tetrahedral)
    have h7 := hz (cls (.dihedral 4 (by norm_num)))
    have h8 := hD 4 (by norm_num)
    have h9 := key (hz _) (hz _) h2
    have h10 := key (hz _) (hz _) h3
    rintro (_ | _ | _ | _ | _ | _ | ⟨n, hn⟩) ht1 ht2
    · exact absurd rfl ht1
    · exact h10.symm
    · rfl
    · exact absurd rfl ht2
    · lia
    · lia
    · by_cases h : n = 2
      · subst h
        lia
      · exact hD n (by lia)
  · intro h
    have h2 := h .tetrahedral (by simp) (by simp)
    have h3 := h .octahedral (by simp) (by simp)
    have h4 := h .circle (by simp) (by simp)
    have h5 (n : ℕ) (hn : 2 ≤ n) := h (.dihedral n hn) (by simp) (by simp)
    refine ⟨fun n hn => ?_, ?_, ?_, ?_⟩
    · rw [h5, h5]
    · rw [h2, h3]
    · rw [h4]
    · rw [h5, h5, h2, Int.modEq_zero_iff_dvd]
      exact ⟨z (cls .circleNormalizer), by ring⟩

/-- The value of `φ(x)` at the class of a group of the list is the mark of `x` at this group. -/
lemma ghost_apply_cls (x : LieBurnsideRing SO3) (t : WeylSubgroup) :
    ghost SO3 x (cls t) = mark t.space x := rfl

/-- Two elements of `A(SO(3))` with the same marks at the groups of the list are equal. -/
theorem ext_mark_space {x y : LieBurnsideRing SO3}
    (h : ∀ t : WeylSubgroup, mark t.space x = mark t.space y) : x = y := by
  refine ghost_injective SO3 (LocallyConstant.ext fun c => ?_)
  obtain ⟨t, rfl⟩ := bijective_cls.2 c
  exact h t

/-- The values of an idempotent of `A(SO(3))` are `0` or `1`. -/
lemma mark_eq_zero_or_one {e : LieBurnsideRing SO3} (he : IsIdempotentElem e)
    (H : SubgroupSpace SO3) : mark H e = 0 ∨ mark H e = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.1 (he.map (mark H))

/-- **The idempotents of `A(SO(3))`** have the same mark at all groups of the list except `SO(3)`
and the icosahedral group. -/
theorem mark_eq_of_isIdempotentElem {e : LieBurnsideRing SO3} (he : IsIdempotentElem e)
    {t : WeylSubgroup} (h1 : t ≠ .all) (h2 : t ≠ .icosahedral) :
    mark t.space e = mark WeylSubgroup.circleNormalizer.space e := by
  refine (mem_range_ghost_SO3_iff_of_zero_or_one (z := ghost SO3 e) fun c => ?_).mp ⟨e, rfl⟩ t h1 h2
  obtain ⟨s, rfl⟩ := bijective_cls.2 c
  exact mark_eq_zero_or_one he s.space

/-- The alternating group `A(5)` is not solvable. -/
lemma not_isSolvable_alternatingGroup_five : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro h
  refine Equiv.Perm.not_isSolvable_fin_5 ?_
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 5)).subtype
    (Equiv.Perm.sign (α := Fin 5)) (by
      rw [Subgroup.range_subtype]
      exact le_rfl)

/-- The icosahedral group is not solvable. -/
theorem not_isSolvable_icosahedral : ¬ Group.IsSolvable icosahedralRotations := by
  intro h
  obtain ⟨e⟩ := nonempty_icosahedral_mulEquiv
  exact not_isSolvable_alternatingGroup_five
    (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)

/-- The dihedral group `D₂` is solvable. -/
lemma isSolvable_dihedralRotations_two : Group.IsSolvable (dihedralRotations 2) :=
  Group.isSolvable_of_comm fun A B => by
    have h (C : dihedralRotations 2) : C⁻¹ = C :=
      inv_eq_of_mul_eq_one_right (Subtype.ext (mul_self_of_mem_dihedralRotations_two C.2))
    rw [← h (A * B), _root_.mul_inv_rev, h, h]

/-- **An idempotent belonging to the icosahedral group**: there is an idempotent of `A(SO(3))` with
the mark `1` at the icosahedral group and the mark `0` at all other groups of the list except
possibly `SO(3)`. -/
theorem exists_isIdempotentElem_icosahedral : ∃ e : LieBurnsideRing SO3, IsIdempotentElem e ∧
    mark WeylSubgroup.icosahedral.space e = 1 ∧
      ∀ t : WeylSubgroup, t ≠ .all → t ≠ .icosahedral → mark t.space e = 0 := by
  have h1 : (WeylSubgroup.dihedral 2 le_rfl).space.solvableResidual = .trivialSubgroup SO3 :=
    (solvableResidual_eq_bot_iff _).mpr isSolvable_dihedralRotations_two
  obtain ⟨e, he, h2, h3⟩ := exists_isIdempotentElem (H := WeylSubgroup.icosahedral.space)
    (K := (WeylSubgroup.dihedral 2 le_rfl).space) (fun h => by
      rw [h1] at h
      obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.mp h
      refine not_isSolvable_icosahedral ((solvableResidual_eq_bot_iff
        WeylSubgroup.icosahedral.space).mp (hg.symm.trans (SubgroupSpace.toSubgroup_injective ?_)))
      exact Subgroup.map_bot _)
  refine ⟨e, he, h2, fun t ht1 ht2 => ?_⟩
  rw [mark_eq_of_isIdempotentElem he ht1 ht2, ← h3]
  exact (mark_eq_of_isIdempotentElem he (by simp) (by simp)).symm

end TopComb.RotationGroup
