module

public import TopComb.BurnsideRingLie.TorusExtensions
public import TopComb.LieGroups.AbelianSplitting.LowDimensional
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TopComb.Cech.TorusCircleQuotient

/-!
# The Burnside ring of `O(2)`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise 1 of IV.(4.15) (p. 255): the
closed subgroups `H` of `O(2)` with finite `NH/H`.

* `OrthogonalTwo.rotation : Circle →* O(2)`, `OrthogonalTwo.reflection`: every element of `O(2)` is
  `ρ(z)` or `ρ(z) s`, and `s ρ(z) s = ρ(z⁻¹)`;
* `OrthogonalTwo.dihedral m`: the dihedral group `D_m` of order `2m` (`card_dihedral`,
  `nonempty_dihedralGroup_mulEquiv`);
* `OrthogonalTwo.normalizer_dihedral`: `N D_m = D_{2m}`;
* `OrthogonalTwo.finite_normalizerQuotient_iff`: `NH/H` is finite if and only if `H` is `O(2)`,
  `SO(2)` or conjugate to some `D_m`;
* `OrthogonalTwo.primeIdeal_dihedral_eq`: `q(D_m, 2) = q(D_n, 2)` for `n = 2ʲ m`.
-/

@[expose] public section

noncomputable section

open Set Topology Matrix

namespace TopComb

/-- `O(2)`, as a topological group. -/
abbrev OrthogonalTwo : Type := Matrix.orthogonalGroup (Fin 2) ℝ

namespace OrthogonalTwo

/-- `O(2)` is a compact Lie group. -/
instance fact_isFiniteDimRealLieGroup :
    Fact (TopologicalGroup.IsFiniteDimRealLieGroup OrthogonalTwo) :=
  ⟨isFiniteDimRealLieGroup_orthogonalGroup 2⟩

/-- The rotations `ρ : S¹ → O(2)`. -/
def rotation : Circle →* OrthogonalTwo where
  toFun z := ⟨(circleSpecialOrthogonalEquiv z).1,
    (mem_specialOrthogonalGroup_iff.1 (circleSpecialOrthogonalEquiv z).2).1⟩
  map_one' := Subtype.ext (congrArg
    (fun A : specialOrthogonalGroup (Fin 2) ℝ => A.1) (map_one circleSpecialOrthogonalEquiv))
  map_mul' z w := Subtype.ext (congrArg
    (fun A : specialOrthogonalGroup (Fin 2) ℝ => A.1) (map_mul circleSpecialOrthogonalEquiv z w))

/-- The rotations are given by a continuous map. -/
theorem continuous_rotation : Continuous rotation :=
  (continuous_subtype_val.comp circleSpecialOrthogonalEquiv.continuous).subtype_mk _

/-- `ρ` is injective. -/
theorem injective_rotation : Function.Injective rotation := fun _ _ h =>
  circleSpecialOrthogonalEquiv.injective (Subtype.ext
    (congrArg (fun A : OrthogonalTwo => A.1) h))

/-- The matrix `ρ(x + i y)` has the rows `(x, -y)`, `(y, x)`. -/
theorem coe_rotation (z : Circle) : (rotation z : Matrix (Fin 2) (Fin 2) ℝ) =
    !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := rfl

/-- The reflection `s` at the first axis. -/
def reflection : OrthogonalTwo := ⟨!![1, 0; 0, -1], by
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `s² = 1`. -/
theorem reflection_mul_self : reflection * reflection = 1 := by
  refine Subtype.ext ?_
  change !![(1 : ℝ), 0; 0, -1] * !![(1 : ℝ), 0; 0, -1] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `s⁻¹ = s`. -/
theorem inv_reflection : reflection⁻¹ = reflection :=
  inv_eq_of_mul_eq_one_left reflection_mul_self

/-- `s ρ(z) = ρ(z⁻¹) s`. -/
theorem reflection_mul_rotation (z : Circle) :
    reflection * rotation z = rotation z⁻¹ * reflection := by
  refine Subtype.ext ?_
  change !![(1 : ℝ), 0; 0, -1] * !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] =
    !![((z⁻¹ : Circle) : ℂ).re, -((z⁻¹ : Circle) : ℂ).im; ((z⁻¹ : Circle) : ℂ).im,
      ((z⁻¹ : Circle) : ℂ).re] * !![(1 : ℝ), 0; 0, -1]
  rw [Circle.coe_inv_eq_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `det ρ(z) = 1`. -/
theorem det_rotation (z : Circle) : (rotation z : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
  (mem_specialOrthogonalGroup_iff.1 (circleSpecialOrthogonalEquiv z).2).2

/-- `det s = -1`. -/
theorem det_reflection : (reflection : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  change (!![(1 : ℝ), 0; 0, -1]).det = -1
  simp [Matrix.det_fin_two]

/-- The elements of determinant one are the rotations. -/
theorem exists_rotation_eq {g : OrthogonalTwo} (h : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) :
    ∃ z, rotation z = g := by
  obtain ⟨z, hz⟩ := circleSpecialOrthogonalEquiv.surjective
    ⟨g, mem_specialOrthogonalGroup_iff.2 ⟨g.2, h⟩⟩
  exact ⟨z, Subtype.ext (congrArg (fun A : specialOrthogonalGroup (Fin 2) ℝ => A.1) hz)⟩

/-- Every element of `O(2)` is a rotation `ρ(z)` or of the form `ρ(z) s`. -/
theorem exists_eq (g : OrthogonalTwo) :
    ∃ z, g = rotation z ∨ g = rotation z * reflection := by
  have h : (g : Matrix (Fin 2) (Fin 2) ℝ).det * (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    have := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin 2) ℝ).1 g.2)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  rcases mul_self_eq_one_iff.1 h with h | h
  · obtain ⟨z, rfl⟩ := exists_rotation_eq h
    exact ⟨z, .inl rfl⟩
  · obtain ⟨z, hz⟩ := exists_rotation_eq (g := g * reflection) (by
      change ((g : Matrix (Fin 2) (Fin 2) ℝ) * (reflection : Matrix (Fin 2) (Fin 2) ℝ)).det = 1
      rw [Matrix.det_mul, h, det_reflection, neg_mul_neg, one_mul])
    exact ⟨z, .inr (by rw [hz, mul_assoc, reflection_mul_self, mul_one])⟩

/-- `ρ(z)` is not of the form `ρ(w) s`. -/
theorem rotation_ne (z w : Circle) : rotation z ≠ rotation w * reflection := fun h => by
  have h' := congrArg (fun g : OrthogonalTwo => (g : Matrix (Fin 2) (Fin 2) ℝ).det) h
  change (rotation z : Matrix (Fin 2) (Fin 2) ℝ).det =
    ((rotation w : Matrix (Fin 2) (Fin 2) ℝ) * (reflection : Matrix (Fin 2) (Fin 2) ℝ)).det at h'
  rw [Matrix.det_mul, det_rotation, det_rotation, det_reflection] at h'
  norm_num at h'

/-- The subgroup `SO(2)` of `O(2)` of the elements of determinant one. -/
def specialOrthogonal : Subgroup OrthogonalTwo where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1}
  one_mem' := Matrix.det_one
  mul_mem' {a b} ha hb := by
    change ((a : Matrix (Fin 2) (Fin 2) ℝ) * (b : Matrix (Fin 2) (Fin 2) ℝ)).det = 1
    rw [Matrix.det_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    obtain ⟨z, rfl⟩ := exists_rotation_eq ha
    rw [← map_inv]
    exact det_rotation _

/-- `SO(2)` is the group of the rotations. -/
theorem specialOrthogonal_eq_range : specialOrthogonal = rotation.range := by
  ext g
  exact ⟨fun h => exists_rotation_eq h, by rintro ⟨z, rfl⟩; exact det_rotation z⟩

/-- **The dihedral subgroup `D_m`** of `O(2)`, with the elements `ρ(z)` and `ρ(z) s` for the `m`-th
roots of unity `z`. -/
def dihedral (m : ℕ) : Subgroup OrthogonalTwo where
  carrier := {g | ∃ z : Circle, z ^ m = 1 ∧ (g = rotation z ∨ g = rotation z * reflection)}
  one_mem' := ⟨1, one_pow m, .inl (map_one _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨z, hz, rfl | rfl⟩ ⟨w, hw, rfl | rfl⟩
    · exact ⟨z * w, by rw [mul_pow, hz, hw, one_mul], .inl (map_mul _ _ _).symm⟩
    · exact ⟨z * w, by rw [mul_pow, hz, hw, one_mul], .inr (by rw [map_mul, mul_assoc])⟩
    · refine ⟨z * w⁻¹, by rw [mul_pow, inv_pow, hz, hw, inv_one, one_mul], .inr ?_⟩
      rw [mul_assoc, reflection_mul_rotation, map_mul, mul_assoc]
    · refine ⟨z * w⁻¹, by rw [mul_pow, inv_pow, hz, hw, inv_one, one_mul], .inl ?_⟩
      rw [mul_assoc, ← mul_assoc reflection, reflection_mul_rotation, mul_assoc,
        reflection_mul_self, mul_one, map_mul]
  inv_mem' := by
    rintro _ ⟨z, hz, rfl | rfl⟩
    · exact ⟨z⁻¹, by rw [inv_pow, hz, inv_one], .inl (map_inv _ _).symm⟩
    · refine ⟨z, hz, .inr ?_⟩
      rw [_root_.mul_inv_rev, inv_reflection, ← map_inv, reflection_mul_rotation, inv_inv]

/-- `ρ(z) ∈ D_m` if and only if `zᵐ = 1`. -/
theorem rotation_mem_dihedral_iff {m : ℕ} {z : Circle} : rotation z ∈ dihedral m ↔ z ^ m = 1 := by
  refine ⟨?_, fun h => ⟨z, h, .inl rfl⟩⟩
  rintro ⟨w, hw, h | h⟩
  · rwa [injective_rotation h]
  · exact (rotation_ne z w h).elim

/-- `ρ(z) s ∈ D_m` if and only if `zᵐ = 1`. -/
theorem rotation_mul_reflection_mem_dihedral_iff {m : ℕ} {z : Circle} :
    rotation z * reflection ∈ dihedral m ↔ z ^ m = 1 := by
  refine ⟨?_, fun h => ⟨z, h, .inr rfl⟩⟩
  rintro ⟨w, hw, h | h⟩
  · exact (rotation_ne w z h.symm).elim
  · rwa [injective_rotation (mul_right_cancel h)]

/-- `s ∈ D_m`. -/
theorem reflection_mem_dihedral (m : ℕ) : reflection ∈ dihedral m :=
  ⟨1, one_pow m, .inr (by rw [map_one, one_mul])⟩

/-- `ρ(z) (ρ(w) s) ρ(z)⁻¹ = ρ(z² w) s`. -/
theorem rotation_conj (z w : Circle) :
    rotation z * (rotation w * reflection) * (rotation z)⁻¹ =
      rotation (z ^ 2 * w) * reflection := by
  rw [← map_inv, mul_assoc, mul_assoc, reflection_mul_rotation, inv_inv, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul]
  congr 2
  rw [mul_assoc, mul_comm w z, ← mul_assoc, sq]

/-- **`N D_m = D_{2m}`** (tom Dieck, *Transformation Groups*, Exercise 1 of IV.(4.15) (p. 255)). -/
theorem normalizer_dihedral (m : ℕ) :
    Subgroup.normalizer (dihedral m : Set OrthogonalTwo) = dihedral (2 * m) := by
  -- the rotations in the normalizer
  have key : ∀ z : Circle, rotation z ∈ Subgroup.normalizer (dihedral m : Set OrthogonalTwo) ↔
      z ^ (2 * m) = 1 := fun z => by
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro h
      have h1 := (h (rotation 1 * reflection)).1 (rotation_mul_reflection_mem_dihedral_iff.2
        (one_pow m))
      rwa [rotation_conj, mul_one, rotation_mul_reflection_mem_dihedral_iff,
        ← pow_mul] at h1
    · intro h g
      obtain ⟨w, rfl | rfl⟩ := exists_eq g
      · rw [← map_mul, ← map_inv, ← map_mul, mul_comm z w, mul_inv_cancel_right]
      · rw [rotation_conj, rotation_mul_reflection_mem_dihedral_iff,
          rotation_mul_reflection_mem_dihedral_iff, mul_pow, ← pow_mul, h, one_mul]
  have hs : reflection ∈ Subgroup.normalizer (dihedral m : Set OrthogonalTwo) :=
    Subgroup.le_normalizer (reflection_mem_dihedral m)
  ext g
  obtain ⟨z, rfl | rfl⟩ := exists_eq g
  · rw [key, rotation_mem_dihedral_iff]
  · rw [Subgroup.mul_mem_cancel_right _ hs, key, rotation_mul_reflection_mem_dihedral_iff]

/-- `D_m ≤ D_n` if `m` divides `n`. -/
theorem dihedral_mono {m n : ℕ} (h : m ∣ n) : dihedral m ≤ dihedral n := by
  obtain ⟨k, rfl⟩ := h
  rintro _ ⟨z, hz, hg⟩
  exact ⟨z, by rw [pow_mul, hz, one_pow], hg⟩

/-- `D_m` is closed. -/
theorem isClosed_dihedral (m : ℕ) : IsClosed (dihedral m : Set OrthogonalTwo) := by
  have hc : IsClosed {z : Circle | z ^ m = 1} := isClosed_eq (by fun_prop) continuous_const
  have h : (dihedral m : Set OrthogonalTwo) = rotation '' {z : Circle | z ^ m = 1} ∪
      (fun z => rotation z * reflection) '' {z : Circle | z ^ m = 1} := by
    ext g
    constructor
    · rintro ⟨z, hz, rfl | rfl⟩
      exacts [.inl ⟨z, hz, rfl⟩, .inr ⟨z, hz, rfl⟩]
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      exacts [⟨z, hz, .inl rfl⟩, ⟨z, hz, .inr rfl⟩]
  rw [h]
  exact (hc.isCompact.image continuous_rotation).isClosed.union
    (hc.isCompact.image (continuous_rotation.mul continuous_const)).isClosed

/-- There are `m` roots of unity of order dividing `m > 0` in the circle. -/
theorem card_circle_pow_eq_one {m : ℕ} (hm : 0 < m) : Nat.card {z : Circle // z ^ m = 1} = m := by
  have : NeZero m := ⟨hm.ne'⟩
  refine Eq.trans ?_ (Complex.card_rootsOfUnity m)
  refine Nat.card_congr (Equiv.ofBijective (fun z => (⟨Circle.toUnits z.1, by
    rw [mem_rootsOfUnity, ← map_pow, z.2, map_one]⟩ : rootsOfUnity m ℂ)) ⟨fun z w h => ?_, ?_⟩)
  · have h1 := congrArg (fun u : rootsOfUnity m ℂ => ((u : ℂˣ) : ℂ)) h
    exact Subtype.ext (Circle.ext h1)
  · rintro ⟨u, hu⟩
    have hu' : ((u : ℂˣ) : ℂ) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity m u).1 hu, Units.val_one]
    have hn : ‖(u : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu' hm.ne'
    refine ⟨⟨⟨u, mem_sphere_zero_iff_norm.2 hn⟩, Circle.ext ?_⟩, Subtype.ext (Units.ext rfl)⟩
    exact (Circle.coe_pow _ m).trans hu'

/-- **`D_m` has order `2m`** (tom Dieck, *Transformation Groups*, Exercise 1 of IV.(4.15)
(p. 255)). -/
theorem card_dihedral {m : ℕ} (hm : 0 < m) : Nat.card (dihedral m) = 2 * m := by
  let f : {z : Circle // z ^ m = 1} ⊕ {z : Circle // z ^ m = 1} → dihedral m := Sum.elim
    (fun z => ⟨rotation z.1, z.1, z.2, .inl rfl⟩)
    fun z => ⟨rotation z.1 * reflection, z.1, z.2, .inr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (z | z) (w | w) h
      · exact congrArg Sum.inl (Subtype.ext (injective_rotation (congrArg Subtype.val h)))
      · exact (rotation_ne _ _ (congrArg Subtype.val h)).elim
      · exact (rotation_ne _ _ (congrArg Subtype.val h).symm).elim
      · exact congrArg Sum.inr (Subtype.ext (injective_rotation (mul_right_cancel
          (congrArg Subtype.val h))))
    · rintro ⟨_, z, hz, rfl | rfl⟩
      exacts [⟨.inl ⟨z, hz⟩, rfl⟩, ⟨.inr ⟨z, hz⟩, rfl⟩]
  have : Finite {z : Circle // z ^ m = 1} :=
    Nat.finite_of_card_ne_zero (by rw [card_circle_pow_eq_one hm]; exact hm.ne')
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, card_circle_pow_eq_one hm, two_mul]

/-- **`D_m` is the dihedral group of order `2m`**: it is isomorphic to the group with generators
`r`, `s` and relations `rᵐ = s² = 1`, `s r s = r⁻¹`. -/
theorem nonempty_dihedralGroup_mulEquiv {m : ℕ} (hm : 0 < m) :
    Nonempty (DihedralGroup m ≃* dihedral m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hpow : ∀ i : ZMod m, ZMod.toCircle i ^ m = 1 := fun i => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  let f : DihedralGroup m → OrthogonalTwo
    | .r i => rotation (ZMod.toCircle i)
    | .sr i => reflection * rotation (ZMod.toCircle i)
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    have hcomm : ∀ i : ZMod m, rotation (ZMod.toCircle i) * reflection =
        reflection * rotation (ZMod.toCircle (-i)) := fun i => by
      rw [reflection_mul_rotation, AddChar.map_neg_eq_inv, inv_inv]
    rintro (i | i) (j | j)
    · change rotation _ = rotation _ * rotation _
      rw [AddChar.map_add_eq_mul, map_mul]
    · change reflection * rotation (ZMod.toCircle (j - i)) = rotation _ * (reflection * rotation _)
      rw [← mul_assoc, hcomm, mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
    · change reflection * rotation _ = reflection * rotation _ * rotation _
      rw [AddChar.map_add_eq_mul, map_mul, mul_assoc]
    · change rotation (ZMod.toCircle (j - i)) = reflection * rotation _ * (reflection * rotation _)
      rw [mul_assoc, ← mul_assoc (rotation _), hcomm, mul_assoc, ← mul_assoc,
        reflection_mul_self, one_mul, ← map_mul, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
  have hmem : ∀ x, f x ∈ dihedral m := by
    rintro (i | i)
    · exact rotation_mem_dihedral_iff.2 (hpow i)
    · exact (dihedral m).mul_mem (reflection_mem_dihedral m) (rotation_mem_dihedral_iff.2 (hpow i))
  let F : DihedralGroup m →* dihedral m :=
    MonoidHom.mk' (fun x => ⟨f x, hmem x⟩) fun x y => Subtype.ext (hmul x y)
  have hinj : Function.Injective F := by
    refine (injective_iff_map_eq_one F).2 ?_
    rintro (i | i) h
    · have h1 : rotation (ZMod.toCircle i) = rotation 1 :=
        (congrArg Subtype.val h).trans (map_one rotation).symm
      have h2 := ZMod.injective_toCircle ((injective_rotation h1).trans
        (AddChar.map_zero_eq_one ZMod.toCircle).symm)
      rw [h2]
      rfl
    · have h1 : reflection * rotation (ZMod.toCircle i) = 1 := congrArg Subtype.val h
      rw [reflection_mul_rotation, ← map_one rotation] at h1
      exact (rotation_ne _ _ h1.symm).elim
  have : Finite (dihedral m) := Nat.finite_of_card_ne_zero (by
    rw [card_dihedral hm]
    exact (Nat.mul_pos two_pos hm).ne')
  refine ⟨MulEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).2 ⟨hinj, ?_⟩)⟩
  rw [DihedralGroup.nat_card, card_dihedral hm]

/-- `D_m` has index two in `N D_m = D_{2m}`. -/
theorem relIndex_dihedral {m : ℕ} (hm : 0 < m) : (dihedral m).relIndex (dihedral (2 * m)) = 2 := by
  have h := Subgroup.relIndex_mul_relIndex ⊥ (dihedral m) (dihedral (2 * m)) bot_le
    (dihedral_mono (Dvd.intro_left 2 rfl))
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, card_dihedral hm,
    card_dihedral (Nat.mul_pos two_pos hm), mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos two_pos hm) h

/-- `ND_m/D_m` has order two. -/
theorem card_normalizerQuotient_dihedral {m : ℕ} (hm : 0 < m) :
    Nat.card (NormalizerQuotient (dihedral m)) = 2 := by
  have h : Nat.card (NormalizerQuotient (dihedral m)) =
    (dihedral m).relIndex (Subgroup.normalizer (dihedral m : Set OrthogonalTwo)) := rfl
  rw [h, normalizer_dihedral, relIndex_dihedral hm]

/-- `SO(2)` is closed. -/
theorem isClosed_specialOrthogonal : IsClosed (specialOrthogonal : Set OrthogonalTwo) := by
  rw [specialOrthogonal_eq_range]
  exact (isCompact_range continuous_rotation).isClosed

/-- `SO(2)` has index two in `O(2)`. -/
theorem index_specialOrthogonal : specialOrthogonal.index = 2 := by
  refine Subgroup.index_eq_two_iff.2 ⟨reflection, fun g => ?_⟩
  have h1 : ∀ z, rotation z ∈ specialOrthogonal := det_rotation
  have h2 : ∀ z, rotation z * reflection ∉ specialOrthogonal := fun z h => by
    obtain ⟨w, hw⟩ := exists_rotation_eq h
    exact rotation_ne w z hw
  obtain ⟨z, rfl | rfl⟩ := exists_eq g
  · exact .inr ⟨h1 z, h2 z⟩
  · refine .inl ⟨?_, h2 z⟩
    rw [mul_assoc, reflection_mul_self, mul_one]
    exact h1 z

/-- A subgroup of finite index in its normalizer, in terms of indices. -/
theorem finite_normalizerQuotient_iff_relIndex {G : Type*} [Group G] {H : Subgroup G} :
    Finite (NormalizerQuotient H) ↔ H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0 :=
  ⟨fun _ => Nat.card_pos.ne', fun h => Nat.finite_of_card_ne_zero h⟩

/-- A finite subgroup of rotations has infinitely many rotations in its normalizer. -/
theorem infinite_normalizerQuotient_of_le {H : Subgroup OrthogonalTwo} (hfin : Finite H)
    (hle : H ≤ specialOrthogonal) : ¬ Finite (NormalizerQuotient H) := fun h => by
  have h1 := Subgroup.relIndex_mul_relIndex ⊥ H (Subgroup.normalizer (H : Set OrthogonalTwo))
    bot_le Subgroup.le_normalizer
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at h1
  have hN : Finite (Subgroup.normalizer (H : Set OrthogonalTwo)) := Nat.finite_of_card_ne_zero (by
    rw [← h1]
    exact mul_ne_zero Nat.card_pos.ne' (finite_normalizerQuotient_iff_relIndex.1 h))
  have hmem : ∀ z, rotation z ∈ Subgroup.normalizer (H : Set OrthogonalTwo) := fun z => by
    have hc : ∀ (z : Circle), ∀ g ∈ H, rotation z * g * (rotation z)⁻¹ = g := fun z g hg => by
      obtain ⟨w, rfl⟩ := exists_rotation_eq (hle hg)
      rw [← map_mul, mul_comm z w, map_mul, mul_inv_cancel_right]
    rw [Subgroup.mem_normalizer_iff]
    refine fun g => ⟨fun hg => (hc z g hg).symm ▸ hg, fun hg => ?_⟩
    have h2 := hc z⁻¹ _ hg
    rw [map_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      inv_mul_cancel_right] at h2
    exact h2 ▸ hg
  have : Finite Circle := Finite.of_injective
    (fun z => (⟨rotation z, hmem z⟩ : Subgroup.normalizer (H : Set OrthogonalTwo)))
    fun z w hzw => injective_rotation (congrArg Subtype.val hzw)
  have hc := card_circle_pow_eq_one (m := Nat.card Circle + 1) (Nat.succ_pos _)
  have := Nat.card_le_card_of_injective
    (Subtype.val : {z : Circle // z ^ (Nat.card Circle + 1) = 1} → Circle) Subtype.val_injective
  omega

/-- Every element of the circle is a square. -/
theorem exists_sq_eq (w : Circle) : ∃ z : Circle, z ^ 2 = w :=
  ⟨Circle.exp (Complex.arg w / 2), by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Circle.exp_arg]⟩

/-- **The groups in `φ(O(2))`** (tom Dieck, *Transformation Groups*, Exercise 1 of IV.(4.15)
(p. 255)): for a closed subgroup `H` of `O(2)` the group `NH/H` is finite if and only if `H = O(2)`,
`H = SO(2)`, or `H` is conjugate to a dihedral group `D_m`, `m ≥ 1`. -/
theorem finite_normalizerQuotient_iff {H : Subgroup OrthogonalTwo}
    (hH : IsClosed (H : Set OrthogonalTwo)) :
    Finite (NormalizerQuotient H) ↔ H = ⊤ ∨ H = specialOrthogonal ∨
      ∃ m : ℕ, 0 < m ∧ ∃ g : OrthogonalTwo, H.map (MulAut.conj g).toMonoidHom = dihedral m := by
  constructor
  · intro hfin
    have hcl : IsClosed (H.comap rotation : Set Circle) := hH.preimage continuous_rotation
    -- the rotations in `H`
    have hrot : H.comap rotation = ⊤ ∨ ∃ m : ℕ, 0 < m ∧ ∀ w, rotation w ∈ H ↔ w ^ m = 1 := by
      by_cases h : H.comap rotation = ⊤
      · exact .inl h
      · exact .inr (Cech.exists_eq_setOf_pow_eq_one_of_isClosed_circle hcl h)
    by_cases hle : H ≤ specialOrthogonal
    · rcases hrot with htop | ⟨m, hm, hmem⟩
      · refine .inr (.inl (hle.antisymm ?_))
        rw [specialOrthogonal_eq_range]
        rintro _ ⟨z, rfl⟩
        exact (htop ▸ Subgroup.mem_top z : z ∈ H.comap rotation)
      · refine (infinite_normalizerQuotient_of_le ?_ hle hfin).elim
        have : Finite {z : Circle // z ^ m = 1} :=
          Nat.finite_of_card_ne_zero (by rw [card_circle_pow_eq_one hm]; exact hm.ne')
        refine Finite.of_surjective (fun z : {z : Circle // z ^ m = 1} =>
          (⟨rotation z.1, (hmem _).2 z.2⟩ : H)) ?_
        rintro ⟨g, hg⟩
        obtain ⟨z, rfl⟩ := exists_rotation_eq (hle hg)
        exact ⟨⟨z, (hmem z).1 hg⟩, rfl⟩
    · obtain ⟨g, hg, hg'⟩ := IsConcreteLE.not_le_iff_exists.1 hle
      obtain ⟨w, rfl | rfl⟩ := exists_eq g
      · exact (hg' (det_rotation w)).elim
      rcases hrot with htop | ⟨m, hm, hmem⟩
      · have hall : ∀ z, rotation z ∈ H := fun z =>
          (htop ▸ Subgroup.mem_top z : z ∈ H.comap rotation)
        refine .inl ((Subgroup.eq_top_iff' H).2 fun g => ?_)
        have hs : reflection ∈ H := (H.mul_mem_cancel_left (hall w)).1 hg
        obtain ⟨z, rfl | rfl⟩ := exists_eq g
        exacts [hall z, H.mul_mem (hall z) hs]
      · obtain ⟨u, hu⟩ := exists_sq_eq w⁻¹
        refine .inr (.inr ⟨m, hm, rotation u, ?_⟩)
        have hiff : ∀ z, rotation z * reflection ∈ H ↔ (z * w⁻¹) ^ m = 1 := fun z => by
          have h : rotation (z * w⁻¹) * (rotation w * reflection) = rotation z * reflection := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
          rw [← hmem, ← h, H.mul_mem_cancel_right hg]
        refine le_antisymm ?_ ?_
        · rintro _ ⟨g, hg, rfl⟩
          obtain ⟨z, rfl | rfl⟩ := exists_eq g
          · change rotation u * rotation z * (rotation u)⁻¹ ∈ _
            rw [← map_mul, mul_comm u z, map_mul, mul_inv_cancel_right,
              rotation_mem_dihedral_iff]
            exact (hmem z).1 hg
          · change rotation u * (rotation z * reflection) * (rotation u)⁻¹ ∈ _
            rw [rotation_conj, rotation_mul_reflection_mem_dihedral_iff, hu, mul_comm]
            exact (hiff z).1 hg
        · intro g hg
          obtain ⟨z, rfl | rfl⟩ := exists_eq g
          · refine ⟨rotation z, (hmem z).2 (rotation_mem_dihedral_iff.1 hg), ?_⟩
            change rotation u * rotation z * (rotation u)⁻¹ = _
            rw [← map_mul, mul_comm u z, map_mul, mul_inv_cancel_right]
          · refine ⟨rotation (z * w) * reflection, (hiff _).2 ?_, ?_⟩
            · rw [mul_inv_cancel_right]
              exact rotation_mul_reflection_mem_dihedral_iff.1 hg
            · change rotation u * (rotation (z * w) * reflection) * (rotation u)⁻¹ = _
              rw [rotation_conj, hu, mul_comm z w, inv_mul_cancel_left]
  · rintro (rfl | rfl | ⟨m, hm, g, hg⟩)
    · exact finite_normalizerQuotient_iff_relIndex.2 (by
        rw [Subgroup.relIndex_top_left]
        exact one_ne_zero)
    · refine finite_normalizerQuotient_iff_relIndex.2 fun h => ?_
      have : specialOrthogonal.FiniteIndex := ⟨by rw [index_specialOrthogonal]; exact two_ne_zero⟩
      exact (specialOrthogonal.subgroupOf _).index_ne_zero_of_finite h
    · have h1 : SubgroupClassSpace.mk (.mk H hH) =
          SubgroupClassSpace.mk (.mk (dihedral m) (isClosed_dihedral m)) :=
        (SubgroupClassSpace.mk_eq_mk_iff.2 ⟨g, SubgroupSpace.toSubgroup_injective (by
          rw [SubgroupSpace.toSubgroup_smul]
          exact hg)⟩).symm
      have h2 : Finite (NormalizerQuotient (dihedral m)) :=
        Nat.finite_of_card_ne_zero (by
          rw [card_normalizerQuotient_dihedral hm]
          exact two_ne_zero)
      have h3 := mk_mem_finiteWeylClasses_iff
        (H := .mk (dihedral m) (isClosed_dihedral m)) |>.2 h2
      rw [← h1] at h3
      exact mk_mem_finiteWeylClasses_iff.1 h3

/-- **`q(D_m, 2) = q(D_n, 2)` for `n = 2ʲ m`** (tom Dieck, *Transformation Groups*, Exercise 1 of
IV.(4.15) (p. 255)). -/
theorem primeIdeal_dihedral_eq {m : ℕ} (hm : 0 < m) (j : ℕ) :
    LieBurnsideRing.primeIdeal (.mk (dihedral m) (isClosed_dihedral m)) 2 =
      LieBurnsideRing.primeIdeal (.mk (dihedral (2 ^ j * m)) (isClosed_dihedral _)) 2 := by
  induction j with
  | zero => simp only [pow_zero, one_mul]
  | succ j ih =>
    have hpos : 0 < 2 ^ j * m := Nat.mul_pos (pow_pos two_pos j) hm
    have heq : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
    simp only [heq]
    refine ih.trans (LieBurnsideRing.primeIdeal_eq_of_torusByPGroup Nat.prime_two ?_)
    have hle : dihedral (2 * (2 ^ j * m)) ≤
        Subgroup.normalizer (dihedral (2 ^ j * m) : Set OrthogonalTwo) :=
      (normalizer_dihedral _).ge
    refine ⟨hle, dihedral (2 ^ j * m), isClosed_dihedral _, ⟨le_rfl, 0, 1, continuous_const,
      fun x => ⟨1, Subsingleton.elim _ _⟩, ?_⟩, dihedral_mono (Dvd.intro_left 2 rfl), hle, 1, ?_⟩
    · ext x
      simp
    · rw [pow_one]
      exact relIndex_dihedral hpos

end OrthogonalTwo

end TopComb
