module

public import TopComb.GroupTheory.RotationGroup.Icosahedral
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The list of the closed subgroups of `SO(3)`

`StandardSubgroup` is the list `SO(3)`, `SO(2)`, `O(2)`, the icosahedral, the octahedral and the
tetrahedral group, the dihedral groups `D_n` for `n ≥ 2` and the cyclic groups for `n ≥ 1`.

* `existsUnique_standardSubgroup`: every closed subgroup of `SO(3)` is conjugate to exactly one
  group of the list;
* `exists_conj_of_mulEquiv`: two closed subgroups of `SO(3)` which are isomorphic are conjugate;
* `nonempty_dihedralRotations_mulEquiv`, `nonempty_cyclicRotations_mulEquiv`: the groups `D_n` and
  `ℤ/n` of the list are isomorphic to the abstract groups with these names.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped Pointwise

namespace TopComb.RotationGroup

/-! ### Dihedral groups -/

/-- A group element `a` of order `n` and an involution `b` with `b a = a⁻¹ b` which is not a power
of `a` generate a dihedral group: they define an injective homomorphism on `DihedralGroup n`. -/
theorem exists_dihedralGroup_hom {G : Type*} [Group G] {a b : G} {n : ℕ} (ha : orderOf a = n)
    (hb : b * b = 1) (hab : b * a = a⁻¹ * b) (hba : b ∉ Subgroup.zpowers a) :
    ∃ f : DihedralGroup n →* G, Function.Injective f ∧ f (.r 1) = a ∧ f (.sr 0) = b := by
  have hz (k l : ℤ) : a ^ k = a ^ l ↔ (k : ZMod n) = l := by
    rw [zpow_eq_zpow_iff_modEq, ha, ZMod.intCast_eq_intCast_iff]
  have hz' (k : ℤ) (i : ZMod n) (h : (k : ZMod n) = i) : a ^ (i.cast : ℤ) = a ^ k := by
    rw [hz, ZMod.intCast_zmod_cast, h]
  have hconj (k : ℤ) : a ^ k * b = b * a ^ (-k) := by
    have h1 : b * a * b⁻¹ = a⁻¹ := by rw [hab, mul_inv_cancel_right]
    have h2 : b * a ^ (-k) * b⁻¹ = a ^ k := by rw [← conj_zpow, h1, inv_zpow, zpow_neg, inv_inv]
    rw [← h2, inv_mul_cancel_right]
  let f : DihedralGroup n → G
    | .r i => a ^ (i.cast : ℤ)
    | .sr i => b * a ^ (i.cast : ℤ)
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · change a ^ ((i + j).cast : ℤ) = a ^ (i.cast : ℤ) * a ^ (j.cast : ℤ)
      rw [← zpow_add]
      exact hz' _ _ (by push_cast; rfl)
    · change b * a ^ ((j - i).cast : ℤ) = a ^ (i.cast : ℤ) * (b * a ^ (j.cast : ℤ))
      rw [← mul_assoc, hconj, mul_assoc, ← zpow_add]
      exact congrArg (b * ·) (hz' _ _ (by push_cast; ring))
    · change b * a ^ ((i + j).cast : ℤ) = b * a ^ (i.cast : ℤ) * a ^ (j.cast : ℤ)
      rw [mul_assoc, ← zpow_add]
      exact congrArg (b * ·) (hz' _ _ (by push_cast; rfl))
    · change a ^ ((j - i).cast : ℤ) = b * a ^ (i.cast : ℤ) * (b * a ^ (j.cast : ℤ))
      rw [mul_assoc, ← mul_assoc (a ^ _), hconj, mul_assoc, ← mul_assoc, hb, one_mul, ← zpow_add]
      exact hz' _ _ (by push_cast; ring)
  refine ⟨MonoidHom.mk' f hmul, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    rintro (i | i) h
    · have h1 := (hz i.cast 0).mp (h.trans (zpow_zero a).symm)
      rw [ZMod.intCast_zmod_cast, Int.cast_zero] at h1
      rw [h1]
      rfl
    · refine absurd ?_ hba
      rw [eq_inv_of_mul_eq_one_left h]
      exact inv_mem (Subgroup.zpow_mem_zpowers a _)
  · change a ^ (((1 : ZMod n)).cast : ℤ) = a
    rw [hz' 1 1 (by push_cast; rfl), zpow_one]
  · change b * a ^ (((0 : ZMod n)).cast : ℤ) = b
    rw [hz' 0 0 (by push_cast; rfl), zpow_zero, mul_one]

/-- The rotation by `2π/n` has order `n`. -/
lemma orderOf_rotation {n : ℕ} (hn : 0 < n) : orderOf (rotation (2 * π / n)) = n :=
  (Nat.card_zpowers _).symm.trans (card_cyclicRotations hn)

/-- **`D_n` is a dihedral group** of order `2n`. -/
theorem nonempty_dihedralRotations_mulEquiv {n : ℕ} (hn : 0 < n) :
    Nonempty (dihedralRotations n ≃* DihedralGroup n) := by
  have hba : flip ∉ Subgroup.zpowers (rotation (2 * π / n)) := fun h =>
    flip_notMem_axisRotations (cyclicRotations_le_axisRotations n h)
  obtain ⟨f, hf, h1, h2⟩ := exists_dihedralGroup_hom (orderOf_rotation hn) flip_mul_self
    (by rw [flip_mul_rotation, rotation_neg]) hba
  have hr : f.range = dihedralRotations n := by
    have := finite_dihedralRotations hn
    have : NeZero n := ⟨hn.ne'⟩
    refine (Subgroup.eq_of_le_of_card_ge ((Subgroup.closure_le _).mpr ?_) ?_).symm
    · rintro A (rfl | rfl)
      exacts [⟨_, h1⟩, ⟨_, h2⟩]
    · rw [Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv, DihedralGroup.nat_card]
      exact (card_dihedralRotations hn).ge
  exact ⟨((MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hr)).symm⟩

/-- The group `ℤ/n` of the list is cyclic of order `n`. -/
theorem nonempty_cyclicRotations_mulEquiv {n : ℕ} (hn : 0 < n) :
    Nonempty (cyclicRotations n ≃* Multiplicative (ZMod n)) := by
  have h : IsCyclic (cyclicRotations n) := Subgroup.isCyclic_zpowers _
  have e := zmodCyclicMulEquiv h
  rw [card_cyclicRotations hn] at e
  exact ⟨e.symm⟩

lemma isCyclic_cyclicRotations (n : ℕ) : IsCyclic (cyclicRotations n) := Subgroup.isCyclic_zpowers _

/-- The dihedral group `D_n` is not cyclic for `n ≥ 2`. -/
lemma not_isCyclic_dihedralRotations {n : ℕ} (hn : 2 ≤ n) : ¬ IsCyclic (dihedralRotations n) := by
  rintro ⟨A, hA⟩
  have hc := card_dihedralRotations (by lia : 0 < n)
  rw [← orderOf_eq_card_of_forall_mem_zpowers hA] at hc
  by_cases h : A.1 ∈ axisRotations
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hA ⟨flip, flip_mem_dihedralRotations n⟩)
    refine flip_notMem_axisRotations ?_
    have h1 : A.1 ^ k = flip := congrArg Subtype.val hk
    rw [← h1]
    exact zpow_mem h k
  · have h1 : A.1 * A.1 = 1 := by
      by_contra h1
      exact h (mem_axisRotations_of_sq_ne_one (dihedralRotations_le_axisSymmetries n A.2) h1)
    have h2 := orderOf_le_of_pow_eq_one two_pos (by rw [pow_two]; exact Subtype.ext h1 : A ^ 2 = 1)
    lia

/-! ### The list -/

/-- The names of the groups in the list of the closed subgroups of `SO(3)`. -/
inductive StandardSubgroup : Type
  /-- `SO(3)` -/
  | all
  /-- `SO(2)`, the rotations about the last coordinate axis -/
  | circle
  /-- `O(2)`, the rotations which preserve the last coordinate axis -/
  | circleNormalizer
  /-- the icosahedral group -/
  | icosahedral
  /-- the octahedral group -/
  | octahedral
  /-- the tetrahedral group -/
  | tetrahedral
  /-- the dihedral group `D_n` of order `2n`, `n ≥ 2` -/
  | dihedral (n : ℕ) (hn : 2 ≤ n)
  /-- the cyclic group `ℤ/n`, `n ≥ 1` -/
  | cyclic (n : ℕ) (hn : 1 ≤ n)

/-- The subgroup of `SO(3)` with a given name in the list. -/
def StandardSubgroup.toSubgroup : StandardSubgroup → Subgroup SO3
  | .all => ⊤
  | .circle => axisRotations
  | .circleNormalizer => axisSymmetries
  | .icosahedral => icosahedralRotations
  | .octahedral => octahedralRotations
  | .tetrahedral => tetrahedralRotations
  | .dihedral n _ => dihedralRotations n
  | .cyclic n _ => cyclicRotations n

/-- The groups of the list are closed. -/
theorem StandardSubgroup.isClosed_toSubgroup (t : StandardSubgroup) :
    IsClosed (t.toSubgroup : Set SO3) := by
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩ | ⟨n, hn⟩
  · exact isClosed_univ
  · exact isClosed_axisRotations
  · exact isClosed_axisSymmetries
  · exact isClosed_of_finite icosahedralRotations
  · exact isClosed_of_finite octahedralRotations
  · exact isClosed_of_finite tetrahedralRotations
  · have := finite_dihedralRotations (by lia : 0 < n)
    exact isClosed_of_finite (dihedralRotations n)
  · have := finite_cyclicRotations (by lia : 0 < n)
    exact isClosed_of_finite (cyclicRotations n)

lemma not_squaresCommute_top : ¬ SquaresCommute (⊤ : Subgroup SO3) := fun h =>
  not_squaresCommute_octahedral (h.mono le_top)

lemma squaresCommute_dihedralRotations (n : ℕ) : SquaresCommute (dihedralRotations n) :=
  squaresCommute_axisSymmetries.mono (dihedralRotations_le_axisSymmetries n)

lemma squaresCommute_cyclicRotations (n : ℕ) : SquaresCommute (cyclicRotations n) :=
  squaresCommute_axisSymmetries.mono
    ((cyclicRotations_le_axisRotations n).trans axisRotations_le_axisSymmetries)

lemma isMulCommutative_axisRotations : IsMulCommutative axisRotations :=
  ⟨⟨fun A B => Subtype.ext (mul_comm_of_mem_axisRotations A.2 B.2)⟩⟩

lemma not_isMulCommutative_axisSymmetries : ¬ IsMulCommutative axisSymmetries := fun h => by
  have h1 := congrArg Subtype.val (h.is_comm.comm ⟨flip, dihedralRotations_le_axisSymmetries 3
    (flip_mem_dihedralRotations 3)⟩ ⟨_, rotation_mem_axisSymmetries (2 * π / (3 : ℕ))⟩)
  change flip * rotation _ = rotation _ * flip at h1
  rw [flip_mul_rotation, mul_left_inj, rotation_neg, inv_eq_iff_mul_eq_one] at h1
  exact rotation_mul_self_ne_one le_rfl h1

lemma infinite_axisSymmetries : Infinite axisSymmetries :=
  have := infinite_axisRotations
  Infinite.of_injective _ (Subgroup.inclusion_injective axisRotations_le_axisSymmetries)

lemma infinite_top : Infinite (⊤ : Subgroup SO3) :=
  have := infinite_axisRotations
  Infinite.of_injective _ (Subgroup.inclusion_injective (le_top : axisRotations ≤ ⊤))

namespace StandardSubgroup

/-- The orders of the groups of the list, and `0` for the infinite groups. -/
def order : StandardSubgroup → ℕ
  | .all | .circle | .circleNormalizer => 0
  | .icosahedral => 60
  | .octahedral => 24
  | .tetrahedral => 12
  | .dihedral n _ => 2 * n
  | .cyclic n _ => n

theorem card_toSubgroup (t : StandardSubgroup) : Nat.card t.toSubgroup = t.order := by
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩ | ⟨n, hn⟩
  · have := infinite_top
    exact Nat.card_eq_zero_of_infinite (α := (⊤ : Subgroup SO3))
  · have := infinite_axisRotations
    exact Nat.card_eq_zero_of_infinite (α := axisRotations)
  · have := infinite_axisSymmetries
    exact Nat.card_eq_zero_of_infinite (α := axisSymmetries)
  · exact card_icosahedralRotations
  · exact card_octahedralRotations
  · exact card_tetrahedralRotations
  · exact card_dihedralRotations (by lia)
  · exact card_cyclicRotations (by lia)

/-- The groups of the list which are contained in `O(2)`. -/
def isAxial : StandardSubgroup → Bool
  | .all | .icosahedral | .octahedral | .tetrahedral => false
  | .circle | .circleNormalizer | .dihedral _ _ | .cyclic _ _ => true

/-- The groups of the list in which all squares commute are those contained in `O(2)`. -/
theorem squaresCommute_toSubgroup_iff (t : StandardSubgroup) :
    SquaresCommute t.toSubgroup ↔ t.isAxial = true := by
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩ | ⟨n, hn⟩
  · exact iff_of_false not_squaresCommute_top Bool.false_ne_true
  · exact iff_of_true (squaresCommute_axisSymmetries.mono axisRotations_le_axisSymmetries) rfl
  · exact iff_of_true squaresCommute_axisSymmetries rfl
  · exact iff_of_false not_squaresCommute_icosahedral Bool.false_ne_true
  · exact iff_of_false not_squaresCommute_octahedral Bool.false_ne_true
  · exact iff_of_false not_squaresCommute_tetrahedral Bool.false_ne_true
  · exact iff_of_true (squaresCommute_dihedralRotations n) rfl
  · exact iff_of_true (squaresCommute_cyclicRotations n) rfl

/-- Two groups of the list which are isomorphic are equal. -/
theorem eq_of_mulEquiv {s t : StandardSubgroup} (e : s.toSubgroup ≃* t.toSubgroup) : s = t := by
  have h1 : s.order = t.order := by
    rw [← card_toSubgroup, ← card_toSubgroup]
    exact Nat.card_congr e.toEquiv
  have h2 : s.isAxial = t.isAxial := by
    rw [Bool.eq_iff_iff, ← squaresCommute_toSubgroup_iff, ← squaresCommute_toSubgroup_iff]
    exact ⟨fun h => h.of_injective e.symm.toMonoidHom e.symm.injective,
      fun h => h.of_injective e.toMonoidHom e.injective⟩
  have h3 : IsCyclic s.toSubgroup ↔ IsCyclic t.toSubgroup := e.isCyclic
  have h4 : IsMulCommutative s.toSubgroup ↔ IsMulCommutative t.toSubgroup :=
    ⟨fun h => ⟨⟨fun a b => e.symm.injective (by rw [map_mul, map_mul]; exact h.is_comm.comm _ _)⟩⟩,
      fun h => ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul]; exact h.is_comm.comm _ _)⟩⟩⟩
  rcases s with _ | _ | _ | _ | _ | _ | ⟨m, hm⟩ | ⟨m, hm⟩ <;>
    rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩ | ⟨n, hn⟩ <;>
    first
    | rfl
    | exact Bool.noConfusion h2
    | exact absurd (h4.mp isMulCommutative_axisRotations) not_isMulCommutative_axisSymmetries
    | exact absurd (h4.mpr isMulCommutative_axisRotations) not_isMulCommutative_axisSymmetries
    | exact absurd (h3.mp (isCyclic_cyclicRotations _)) (not_isCyclic_dihedralRotations hn)
    | exact absurd (h3.mpr (isCyclic_cyclicRotations _)) (not_isCyclic_dihedralRotations hm)
    | (simp only [order] at h1
       first
       | (exfalso; lia)
       | (obtain rfl : m = n := by lia
          rfl))

end StandardSubgroup

/-- Every closed subgroup of `SO(3)` is conjugate to a group of the list. -/
theorem exists_standardSubgroup {H : Subgroup SO3} (hH : IsClosed (H : Set SO3)) :
    ∃ (t : StandardSubgroup) (g : SO3), MulAut.conj g • H = t.toSubgroup := by
  rcases finite_or_infinite H with hf | hf
  · rcases finite_cases H with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [⟨.cyclic n hn, h⟩, ⟨.dihedral n hn, h⟩, ⟨.tetrahedral, h⟩, ⟨.octahedral, h⟩,
      ⟨.icosahedral, h⟩]
  · rcases infinite_cases hH with h | h | rfl
    exacts [⟨.circle, h⟩, ⟨.circleNormalizer, h⟩, ⟨.all, 1, by rw [map_one, one_smul]; rfl⟩]

/-- Two groups of the list are equal if they have isomorphic conjugates. -/
lemma StandardSubgroup.eq_of_conj {H K : Subgroup SO3} {s t : StandardSubgroup} {g k : SO3}
    (hs : MulAut.conj g • H = s.toSubgroup) (ht : MulAut.conj k • K = t.toSubgroup) (e : H ≃* K) :
    s = t := by
  refine StandardSubgroup.eq_of_mulEquiv ?_
  rw [← hs, ← ht]
  exact ((Subgroup.equivSMul (MulAut.conj g) H).symm.trans e).trans
    (Subgroup.equivSMul (MulAut.conj k) K)

/-- **The closed subgroups of `SO(3)`**: every closed subgroup of `SO(3)` is conjugate to exactly
one group of the list `SO(3)`, `SO(2)`, `O(2)`, the icosahedral, octahedral and tetrahedral group,
`D_n` for `n ≥ 2`, `ℤ/n` for `n ≥ 1`. -/
theorem existsUnique_standardSubgroup {H : Subgroup SO3} (hH : IsClosed (H : Set SO3)) :
    ∃! t : StandardSubgroup, ∃ g : SO3, MulAut.conj g • H = t.toSubgroup := by
  obtain ⟨t, g, h⟩ := exists_standardSubgroup hH
  exact ⟨t, ⟨g, h⟩, fun s ⟨k, hk⟩ => StandardSubgroup.eq_of_conj hk h (MulEquiv.refl _)⟩

/-- Two closed subgroups of `SO(3)` which are isomorphic as groups are conjugate. -/
theorem exists_conj_of_mulEquiv {H K : Subgroup SO3} (hH : IsClosed (H : Set SO3))
    (hK : IsClosed (K : Set SO3)) (e : H ≃* K) : ∃ g : SO3, MulAut.conj g • H = K := by
  obtain ⟨s, g, h⟩ := exists_standardSubgroup hH
  obtain ⟨t, k, h'⟩ := exists_standardSubgroup hK
  obtain rfl := StandardSubgroup.eq_of_conj h h' e
  exact ⟨k⁻¹ * g, by rw [← conj_smul_conj_smul, h, conj_inv_smul_eq h']⟩

end TopComb.RotationGroup
