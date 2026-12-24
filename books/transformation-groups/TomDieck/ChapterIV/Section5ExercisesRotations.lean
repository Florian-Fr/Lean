module

public import TopComb.BurnsideRingLie.RotationGroup.IdempotentsSO3
public import TopComb.BurnsideRingLie.RotationGroup.UnitsSO3

/-!
# Chapter IV, Section 5, Exercises on the Burnside ring of `SO(3)`

T. tom Dieck, *Transformation Groups*, IV (5.11), pp. 259–260, Exercises 1, 2, 4 and 5.

* The list of Exercise 1 consists of the names `TopComb.RotationGroup.StandardSubgroup` with the
  subgroups `StandardSubgroup.toSubgroup`: `SO(3)`, the group `SO(2)` of the rotations about the
  last coordinate axis, the group `O(2)` of the rotations which preserve this axis, the icosahedral
  group `I`, the octahedral group `O`, the tetrahedral group `T`, `D_n` for `n ≥ 2` and `ℤ/n` for
  `n ≥ 1`.
* `WeylSubgroup` is the part of this list without the groups `ℤ/n`. These are the groups `H` with
  finite `NH/H`; `WeylSubgroup.space` is the point of the space of closed subgroups and
  `WeylSubgroup.cls` is the class in `φ(SO(3))`. The elements of `C(SO(3))` are the locally constant
  functions `φ(SO(3)) → ℤ`, and `A(SO(3)) → C(SO(3))` is `LieBurnsideRing.ghost`.
-/

@[expose] public section

noncomputable section

open Filter TopComb TopComb.RotationGroup TopologicalSpace TauCeti
open scoped Pointwise

namespace TomDieck

/-! ### Exercise 1 -/

/-- **IV(5.11), Exercise 1**, the list: every closed subgroup of `SO(3)` is conjugate to exactly one
group of the list. -/
theorem exercise_IV_5_11_1_list :
    (∀ t : StandardSubgroup, IsClosed (t.toSubgroup : Set SO3)) ∧
      ∀ H : Subgroup SO3, IsClosed (H : Set SO3) →
        ∃! t : StandardSubgroup, ∃ g : SO3, MulAut.conj g • H = t.toSubgroup :=
  ⟨StandardSubgroup.isClosed_toSubgroup, fun _ => existsUnique_standardSubgroup⟩

/-- **IV(5.11), Exercise 1**, the finite groups of the list: `I ≅ A(5)`, `O ≅ S(4)`, `T ≅ A(4)`,
`D_n` is a dihedral group of order `2n` and `ℤ/n` is a cyclic group of order `n`. -/
theorem exercise_IV_5_11_1_finite :
    Nonempty (icosahedralRotations ≃* alternatingGroup (Fin 5)) ∧
      Nonempty (octahedralRotations ≃* Equiv.Perm (Fin 4)) ∧
      Nonempty (tetrahedralRotations ≃* alternatingGroup (Fin 4)) ∧
      (∀ n, 2 ≤ n → Nonempty (dihedralRotations n ≃* DihedralGroup n) ∧
        Nat.card (dihedralRotations n) = 2 * n) ∧
      ∀ n, 1 ≤ n → Nonempty (cyclicRotations n ≃* Multiplicative (ZMod n)) :=
  ⟨nonempty_icosahedral_mulEquiv, nonempty_octahedral_mulEquiv, nonempty_tetrahedral_mulEquiv,
    fun _ hn => ⟨nonempty_dihedralRotations_mulEquiv (by lia), card_dihedralRotations (by lia)⟩,
    fun _ hn => nonempty_cyclicRotations_mulEquiv hn⟩

/-- **IV(5.11), Exercise 1**, the normalizers of the other finite groups: `N D₂ = S(4)`,
`N A(4) = S(4)`, `N S(4) = S(4)`, `N A(5) = A(5)`. Here `D₂` is contained in the group `S(4)` of the
list, and the normalizer of the group `A(4)` of the list is conjugate to the group `S(4)` of the
list. -/
theorem exercise_IV_5_11_1_normalizers :
    Subgroup.normalizer (dihedralRotations 2 : Set SO3) = octahedralRotations ∧
      (∃ g : SO3, MulAut.conj g • Subgroup.normalizer (tetrahedralRotations : Set SO3) =
        octahedralRotations) ∧
      Subgroup.normalizer (octahedralRotations : Set SO3) = octahedralRotations ∧
      Subgroup.normalizer (icosahedralRotations : Set SO3) = icosahedralRotations :=
  ⟨normalizer_dihedralRotations_two, by
    obtain ⟨g, -, hg⟩ := exists_conj_normalizer_tetrahedral
    exact ⟨g, (normalizer_conj_smul g tetrahedralRotations).symm.trans hg⟩,
    normalizer_octahedral, normalizer_icosahedral⟩

/-! ### Exercise 2 -/

/-- **IV(5.11), Exercise 2**, the set `φ(SO(3))`: every class of a closed subgroup `H` with finite
`NH/H` is the class of exactly one of the groups `SO(3)`, `SO(2)`, `O(2)`, `I`, `O`, `T` and `D_n`,
`n ≥ 2`. -/
theorem exercise_IV_5_11_2_classes : Function.Bijective WeylSubgroup.cls :=
  WeylSubgroup.bijective_cls

/-- **IV(5.11), Exercise 2**: the image of `A(SO(3))` in `C(SO(3))` is the set of the functions `z`
with `z(D_n) ≡ z(D_{2n}) mod 2` for `n ≥ 3`, `z(A(4)) ≡ z(S(4)) mod 2`, `z(O(2)) ≡ z(S¹) mod 2` and
`z(D₂) + 2 z(A(4)) + 3 z(D₄) ≡ 0 mod 6`; there is no condition with the leading term `z(H)` for
`H = SO(3)`, `A(5)`, `S(4)`, `O(2)`. -/
theorem exercise_IV_5_11_2 (z : LocallyConstant (finiteWeylClasses SO3) ℤ) :
    z ∈ (LieBurnsideRing.ghost SO3).range ↔
      (∀ (n : ℕ) (hn : 3 ≤ n), z (WeylSubgroup.dihedral n (by lia)).cls ≡
        z (WeylSubgroup.dihedral (2 * n) (by lia)).cls [ZMOD 2]) ∧
      z WeylSubgroup.tetrahedral.cls ≡ z WeylSubgroup.octahedral.cls [ZMOD 2] ∧
      z WeylSubgroup.circleNormalizer.cls ≡ z WeylSubgroup.circle.cls [ZMOD 2] ∧
      z (WeylSubgroup.dihedral 2 le_rfl).cls + 2 * z WeylSubgroup.tetrahedral.cls +
        3 * z (WeylSubgroup.dihedral 4 (by norm_num)).cls ≡ 0 [ZMOD 6] :=
  mem_range_ghost_SO3_iff z

/-- **IV(5.11), Exercise 2**, the continuity: `lim_j z(D_{2^j n}) = z(O(2))`. The values are
integers, and the sequence is constant for large `j`. -/
theorem exercise_IV_5_11_2_continuity (z : LocallyConstant (finiteWeylClasses SO3) ℤ) {n : ℕ}
    (hn : ∀ j, 2 ≤ 2 ^ j * n) :
    ∀ᶠ j in atTop, z (WeylSubgroup.dihedral (2 ^ j * n) (hn j)).cls =
      z WeylSubgroup.circleNormalizer.cls :=
  eventually_apply_dihedral_eq z hn ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const'
    (by have := hn 0; lia))

/-! ### Exercise 4 -/

/-- **IV(5.11), Exercise 4**, the elements `x = G/I - G/T - G/D₅ - G/D₃` and
`y = G/O(2) + G/O - G/D₄ - G/D₃` for `G = SO(3)`. -/
theorem exercise_IV_5_11_4_elements :
    idempotentX = LieBurnsideRing.orbit WeylSubgroup.icosahedral.space -
        LieBurnsideRing.orbit WeylSubgroup.tetrahedral.space -
        LieBurnsideRing.orbit (WeylSubgroup.dihedral 5 (by norm_num)).space -
        LieBurnsideRing.orbit (WeylSubgroup.dihedral 3 (by norm_num)).space ∧
      idempotentY = LieBurnsideRing.orbit WeylSubgroup.circleNormalizer.space +
        LieBurnsideRing.orbit WeylSubgroup.octahedral.space -
        LieBurnsideRing.orbit (WeylSubgroup.dihedral 4 (by norm_num)).space -
        LieBurnsideRing.orbit (WeylSubgroup.dihedral 3 (by norm_num)).space :=
  ⟨rfl, rfl⟩

/-- **IV(5.11), Exercise 4**: the idempotents of `A(SO(3))` are `0`, `1`, `x`, `y`, `x + y`,
`1 - x`, `1 - y` and `1 - x - y`, and these are `2³` different elements. -/
theorem exercise_IV_5_11_4 :
    (∀ e : LieBurnsideRing SO3, IsIdempotentElem e ↔
      e = 0 ∨ e = 1 ∨ e = idempotentX ∨ e = idempotentY ∨ e = idempotentX + idempotentY ∨
        e = 1 - idempotentX ∨ e = 1 - idempotentY ∨ e = 1 - idempotentX - idempotentY) ∧
      Nat.card {e : LieBurnsideRing SO3 // IsIdempotentElem e} = 2 ^ 3 :=
  ⟨fun _ => isIdempotentElem_iff, card_isIdempotentElem⟩

/-- **IV(5.11), Exercise 4**, the perfect subgroups: `SO(3)` has three conjugacy classes of perfect
closed subgroups, those of `1`, `I` and `SO(3)`. -/
theorem exercise_IV_5_11_4_perfect :
    perfectClasses SO3 =
      {.mk (.trivialSubgroup SO3), .mk WeylSubgroup.icosahedral.space, .mk ⊤} ∧
      (perfectClasses SO3).ncard = 3 :=
  ⟨perfectClasses_SO3, ncard_perfectClasses_SO3⟩

/-- **IV(5.11), Exercise 4**, the functions: `x` corresponds to the function with the value `1` at
`I` and the value `0` at the other groups, and `1 - x - y` to the function with the value `1` at
`SO(3)` and the value `0` at the other groups. -/
theorem exercise_IV_5_11_4_values :
    (LieBurnsideRing.ghost SO3 idempotentX WeylSubgroup.icosahedral.cls = 1 ∧
      ∀ c, c ≠ WeylSubgroup.icosahedral.cls → LieBurnsideRing.ghost SO3 idempotentX c = 0) ∧
      LieBurnsideRing.ghost SO3 (1 - idempotentX - idempotentY) WeylSubgroup.all.cls = 1 ∧
      ∀ c, c ≠ WeylSubgroup.all.cls →
        LieBurnsideRing.ghost SO3 (1 - idempotentX - idempotentY) c = 0 := by
  refine ⟨⟨mark_idempotentX .icosahedral, fun c hc => ?_⟩,
    mark_one_sub_idempotentX_sub_idempotentY.1, fun c hc => ?_⟩
  · obtain ⟨t, rfl⟩ := WeylSubgroup.bijective_cls.2 c
    refine (mark_idempotentX t).trans ?_
    cases t
    exacts [rfl, rfl, rfl, absurd rfl hc, rfl, rfl, rfl]
  · obtain ⟨t, rfl⟩ := WeylSubgroup.bijective_cls.2 c
    exact mark_one_sub_idempotentX_sub_idempotentY.2 t fun h => hc (congrArg _ h)

/-! ### Exercise 5 -/

/-- **IV(5.11), Exercise 5**: a function `z ∈ C(SO(3))` with values in `{1, -1}` represents a unit
of `A(SO(3))` if and only if `z(D₂) = z(A(4))`. -/
theorem exercise_IV_5_11_5 {z : LocallyConstant (finiteWeylClasses SO3) ℤ}
    (hz : ∀ c, z c = 1 ∨ z c = -1) :
    (∃ u : (LieBurnsideRing SO3)ˣ, LieBurnsideRing.ghost SO3 u = z) ↔
      z (WeylSubgroup.dihedral 2 le_rfl).cls = z WeylSubgroup.tetrahedral.cls :=
  exists_unit_ghost_eq_iff hz

/-- **IV(5.11), Exercise 5**: there are units of `A(SO(3))` which are not in the image of the
homomorphism (2.10) `ν : R(SO(3); ℝ) → A(SO(3))*`. -/
theorem exercise_IV_5_11_5_image :
    ∃ u : (LieBurnsideRing SO3)ˣ, Additive.ofMul u ∉ (LieBurnsideRing.unitHom SO3).range :=
  exists_unit_notMem_range_unitHom

end TomDieck
