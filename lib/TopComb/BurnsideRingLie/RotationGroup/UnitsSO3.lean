module

public import TopComb.BurnsideRingLie.RotationGroup.IdempotentValuesSO3
public import TopComb.BurnsideRingLie.Characters.SphereUnits
public import TopComb.GroupTheory.RotationGroup.RealFixedDimensions

/-!
# The units of the Burnside ring of `SO(3)`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), IV.(5.11), Exercise 5 (p. 260).

* `exists_unit_ghost_eq_iff`: a function `z : φ(SO(3)) → {1, -1}` is represented by a unit of
  `A(SO(3))` if and only if `z(D₂) = z(T)`;
* `mark_unitHom_mul`: for the units in the image of the homomorphism (2.10)
  `ν : R(SO(3); ℝ) → A(SO(3))*` the product of the values at `I`, `O`, `D₄` and `D₅` is `1`;
* `exists_unit_notMem_range_unitHom`: there is a unit which is not in the image of `ν`.
-/

@[expose] public section

noncomputable section

open Set Module TauCeti
open scoped Pointwise

namespace TopComb.RotationGroup

open WeylSubgroup LieBurnsideRing

/-- The values of a unit of `A(SO(3))` are `1` or `-1`. -/
theorem ghost_unit_eq_one_or (u : (LieBurnsideRing SO3)ˣ) (c : finiteWeylClasses SO3) :
    ghost SO3 u c = 1 ∨ ghost SO3 u c = -1 :=
  Int.isUnit_iff.mp (u.isUnit.map ((LocallyConstant.evalRingHom c).comp (ghost SO3)))

/-- A continuous function on `φ(SO(3))` with values in `{1, -1}` belongs to the image of `A(SO(3))`
if and only if it has the same value at `D₂` and at the tetrahedral group. -/
theorem mem_range_ghost_SO3_iff_of_one_or {z : LocallyConstant (finiteWeylClasses SO3) ℤ}
    (hz : ∀ c, z c = 1 ∨ z c = -1) :
    z ∈ (ghost SO3).range ↔ z (cls (.dihedral 2 le_rfl)) = z (cls .tetrahedral) := by
  have key {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a ≡ b [ZMOD 2] := by
    rw [modEq_two_iff]
    lia
  rw [mem_range_ghost_SO3_iff, Int.modEq_zero_iff_dvd]
  have h5 := hz (cls (.dihedral 2 le_rfl))
  have h6 := hz (cls .tetrahedral)
  have h7 := hz (cls (.dihedral 4 (by norm_num)))
  refine ⟨fun ⟨_, _, _, h⟩ => by lia, fun h => ⟨fun n hn => key (hz _) (hz _),
    key (hz _) (hz _), key (hz _) (hz _), by lia⟩⟩

/-- **The units of `A(SO(3))`** (tom Dieck, *Transformation Groups*, Exercise 5 of IV.(5.11)
(p. 260)): a function `z ∈ C(SO(3))` with values in `{1, -1}` represents a unit of `A(SO(3))` if and
only if `z(D₂) = z(T)`. -/
theorem exists_unit_ghost_eq_iff {z : LocallyConstant (finiteWeylClasses SO3) ℤ}
    (hz : ∀ c, z c = 1 ∨ z c = -1) :
    (∃ u : (LieBurnsideRing SO3)ˣ, ghost SO3 u = z) ↔
      z (cls (.dihedral 2 le_rfl)) = z (cls .tetrahedral) := by
  rw [← mem_range_ghost_SO3_iff_of_one_or hz]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨x, hx⟩
    have h : x * x = 1 := ghost_injective SO3 (LocallyConstant.ext fun c => by
      rw [map_mul, map_one, hx]
      change z c * z c = 1
      rcases hz c with h | h <;> rw [h] <;> norm_num)
    exact ⟨⟨x, x, h, h⟩, hx⟩

/-- **A relation for the units defined by representations**: if `u = ν(x)` for an element `x` of the
real representation ring of `SO(3)`, then the product of the values of `u` at the icosahedral group,
the octahedral group, `D₄` and `D₅` is `1`. -/
theorem mark_unitHom_mul (x : contRepRing ℝ SO3) :
    mark WeylSubgroup.icosahedral.space ((unitHom SO3 x).toMul : LieBurnsideRing SO3) *
      mark (WeylSubgroup.dihedral 4 (by norm_num)).space
        ((unitHom SO3 x).toMul : LieBurnsideRing SO3) *
      (mark WeylSubgroup.octahedral.space ((unitHom SO3 x).toMul : LieBurnsideRing SO3) *
        mark (WeylSubgroup.dihedral 5 (by norm_num)).space
          ((unitHom SO3 x).toMul : LieBurnsideRing SO3)) = 1 := by
  let m (H : SubgroupSpace SO3) : (LieBurnsideRing SO3)ˣ →* ℤˣ := Units.map (mark H).toMonoidHom
  let F : (LieBurnsideRing SO3)ˣ →* ℤˣ :=
    m WeylSubgroup.icosahedral.space * m (WeylSubgroup.dihedral 4 (by norm_num)).space *
      (m WeylSubgroup.octahedral.space * m (WeylSubgroup.dihedral 5 (by norm_num)).space)
  have h : (MonoidHom.toAdditive F).comp (unitHom SO3) = 0 := SplitK0.hom_ext fun V => by
    refine Additive.toMul.injective (Units.ext ?_)
    change ((F (unitHom SO3 (SplitK0.of V)).toMul : ℤˣ) : ℤ) = 1
    rw [unitHom_of, toMul_ofMul]
    change mark _ (representationUnits _ _ : (LieBurnsideRing SO3)ˣ).1 * mark _ _ *
      (mark _ _ * mark _ _) = 1
    rw [coe_representationUnits]
    simp only [mark_representationUnit]
    have h1 := finrank_repFixedSpace_icosahedral_add V.obj.ρ
    rw [← pow_add, ← pow_add]
    refine (congrArg₂ (· * ·) (congrArg ((-1 : ℤ) ^ ·) h1) rfl).trans ?_
    exact pow_mul_pow_eq_one _ (by norm_num)
  exact congrArg (fun u : Additive ℤˣ => ((u.toMul : ℤˣ) : ℤ)) (DFunLike.congr_fun h x)

/-- **There are units of `A(SO(3))` which are not in the image of the homomorphism (2.10)**
`ν : R(SO(3); ℝ) → A(SO(3))*` (tom Dieck, *Transformation Groups*, Exercise 5 of IV.(5.11)
(p. 260)): such a unit is `1 - 2x` for an idempotent `x` with the mark `1` at the icosahedral group
and the mark `0` at the octahedral group, at `D₄` and at `D₅`. -/
theorem exists_unit_notMem_range_unitHom :
    ∃ u : (LieBurnsideRing SO3)ˣ, Additive.ofMul u ∉ (unitHom SO3).range := by
  obtain ⟨e, he, h1, h0⟩ := exists_isIdempotentElem_icosahedral
  have hu : (1 - 2 * e) * (1 - 2 * e) = 1 := by
    have h : (1 - 2 * e) * (1 - 2 * e) = 1 - 4 * e + 4 * (e * e) := by ring
    rw [h, he.eq]
    ring
  refine ⟨⟨1 - 2 * e, 1 - 2 * e, hu, hu⟩, ?_⟩
  rintro ⟨x, hx⟩
  have h := mark_unitHom_mul x
  have h2 : ((unitHom SO3 x).toMul : LieBurnsideRing SO3) = 1 - 2 * e :=
    congrArg (fun u : Additive (LieBurnsideRing SO3)ˣ => (u.toMul : LieBurnsideRing SO3)) hx
  rw [h2] at h
  simp only [map_sub, map_one, map_mul, map_ofNat] at h
  rw [h1, h0 .octahedral (by simp) (by simp), h0 (.dihedral 4 (by norm_num)) (by simp) (by simp),
    h0 (.dihedral 5 (by norm_num)) (by simp) (by simp)] at h
  norm_num at h

end TopComb.RotationGroup
