module

public import TopComb.GroupTheory.RotationGroup.AxisMaximal
public import TopComb.GroupTheory.RotationGroup.FiniteClassification
public import TopComb.EulerCharacteristic.OrbitPowers
public import TopComb.TransformationGroups.ClosedSubgroupInduction
import TopComb.EulerCharacteristic.TorusAction

/-!
# The closed subgroups of the rotation group

An infinite closed subgroup `H` of `SO(3)` is a compact Lie group and contains a circle. The
elements of the circle are rotations about a common axis. Hence, up to conjugation, `H` contains
all rotations about the last coordinate axis, and `H` is conjugate to `SO(2)` or `O(2)`, or it is
the group `SO(3)` (`infinite_cases`).

We also show that the normalizer of a finite subgroup in which not all squares commute is finite
(`finite_normalizer`).
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped Pointwise

namespace TopComb.RotationGroup

/-- The rotation group `SO(3)` is a compact Lie group. -/
theorem isFiniteDimRealLieGroup_SO3 : TopologicalGroup.IsFiniteDimRealLieGroup SO3 := by
  let φ : SO3 →* Matrix.orthogonalGroup (Fin 3) ℝ :=
    MonoidHom.mk' (fun A => ⟨A.1, (mem_specialOrthogonalGroup_iff.mp A.2).1⟩) fun _ _ => rfl
  have hφ : Continuous φ := continuous_subtype_val.subtype_mk _
  have hinj : Function.Injective φ := fun A B h => Subtype.ext
    (congrArg (fun C : Matrix.orthogonalGroup (Fin 3) ℝ => C.1) h)
  let e := MonoidHom.ofInjective hinj
  have he : Continuous e := hφ.subtype_mk _
  exact isFiniteDimRealLieGroup_iff_exists_orthogonal.mpr ⟨3, φ.range,
    (isCompact_range hφ).isClosed,
    ⟨⟨e, he, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) he⟩⟩⟩

lemma continuous_rotation : Continuous rotation := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma isClosed_conj_smul {H : Subgroup SO3} (hH : IsClosed (H : Set SO3)) (g : SO3) :
    IsClosed ((MulAut.conj g • H : Subgroup SO3) : Set SO3) := by
  have h : ((MulAut.conj g • H : Subgroup SO3) : Set SO3) =
      (fun A => g⁻¹ * A * g) ⁻¹' (H : Set SO3) := by
    ext A
    exact mem_conj_smul
  rw [h]
  exact hH.preimage (by fun_prop)

lemma continuous_mulVec_e₃ : Continuous fun A : SO3 => A.1 *ᵥ e₃ :=
  Continuous.matrix_mulVec continuous_subtype_val continuous_const

/-- The group `SO(2)` is closed in `SO(3)`. -/
theorem isClosed_axisRotations : IsClosed (axisRotations : Set SO3) :=
  isClosed_eq continuous_mulVec_e₃ continuous_const

/-- The group `O(2)` is closed in `SO(3)`. -/
theorem isClosed_axisSymmetries : IsClosed (axisSymmetries : Set SO3) :=
  (isClosed_eq continuous_mulVec_e₃ continuous_const).union
    (isClosed_eq continuous_mulVec_e₃ continuous_const)

lemma isClosed_of_finite (H : Subgroup SO3) [Finite H] : IsClosed (H : Set SO3) :=
  (Set.toFinite _).isClosed

/-- A closed subgroup of `SO(3)` which contains the elements of an infinite circle group of
rotations about the last coordinate axis contains all rotations about this axis. -/
lemma axisRotations_le_of_circle {H : Subgroup SO3} (hH : IsClosed (H : Set SO3))
    (c : Circle →* SO3) (hc : Function.Injective c) (hcH : ∀ z, c z ∈ H)
    (hax : ∀ z, c z ∈ axisRotations) : axisRotations ≤ H := by
  let K : AddSubgroup ℝ :=
    { carrier := {θ | rotation θ ∈ H}
      add_mem' := fun {a b} ha hb => by
        change rotation (a + b) ∈ H
        rw [rotation_add]
        exact mul_mem ha hb
      zero_mem' := by
        change rotation 0 ∈ H
        rw [rotation_zero]
        exact one_mem H
      neg_mem' := fun {a} ha => by
        change rotation (-a) ∈ H
        rw [rotation_neg]
        exact inv_mem ha }
  have hK : IsClosed (K : Set ℝ) := hH.preimage continuous_rotation
  have h2π : 2 * π ∈ K := by
    change rotation (2 * π) ∈ H
    rw [rotation_eq_iff.mpr ⟨1, by rw [Int.cast_one, mul_one, zero_add]⟩, rotation_zero]
    exact one_mem H
  rcases K.dense_or_isCyclic with h | h
  · have htop : (K : Set ℝ) = univ := hK.closure_eq.symm.trans h.closure_eq
    rintro A hA
    obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.mp hA
    exact (htop ▸ mem_univ θ : θ ∈ (K : Set ℝ))
  · exfalso
    obtain ⟨a, ha⟩ := K.isAddCyclic_iff_exists_zmultiples_eq.mp h
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha.ge h2π)
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hm
      exact two_pi_pos.ne hm
    have key (z : Circle) : z ^ m = 1 := by
      refine hc ?_
      rw [map_zpow, map_one]
      obtain ⟨θ, hθ⟩ := mem_axisRotations_iff.mp (hax z)
      have h1 : θ ∈ K := by
        change rotation θ ∈ H
        rw [← hθ]
        exact hcH z
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha.ge h1)
      rw [hθ, ← rotation_int_mul, ← rotation_zero, rotation_eq_iff]
      refine ⟨k, ?_⟩
      rw [← hm, zsmul_eq_mul, zsmul_eq_mul]
      ring
    obtain ⟨z, hz⟩ := Cech.exists_orderOf_eq_circle (n := m.natAbs + 1) (Nat.succ_ne_zero _)
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr (key z)
    rw [hz] at h1
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    rw [Int.natAbs_natCast] at h2
    have h3 := Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) h2
    lia

/-- An infinite closed subgroup of `SO(3)` contains, up to conjugation, all rotations about the last
coordinate axis. -/
theorem exists_axisRotations_le_conj {H : Subgroup SO3} (hH : IsClosed (H : Set SO3))
    [Infinite H] : ∃ g : SO3, axisRotations ≤ MulAut.conj g • H := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨c, -, hc⟩ := exists_circle_hom_injective
    (isFiniteDimRealLieGroup_subgroup_of_isClosed isFiniteDimRealLieGroup_SO3 H hH)
  obtain ⟨z₀, hz₀⟩ := Cech.exists_orderOf_eq_circle two_ne_zero
  have h1 : (c z₀).1 ≠ 1 := fun h => by
    have h2 : z₀ = 1 := hc ((Subtype.ext h).trans (map_one c).symm)
    rw [h2, orderOf_one] at hz₀
    norm_num at hz₀
  obtain ⟨v, hv, hvf⟩ := exists_unit_fixed (c z₀).1
  have hv0 := UnitVector.ne_zero ⟨v, hv⟩
  have hfix (z : Circle) : (c z).1.1 *ᵥ v = v := by
    have h2 : z = Circle.exp (Complex.arg z / 2) * Circle.exp (Complex.arg z / 2) := by
      rw [← Circle.exp_add, add_halves, Circle.exp_arg]
    generalize Circle.exp (Complex.arg z / 2) = w at h2
    have hcomm : (c z₀).1 * (c w).1 = (c w).1 * (c z₀).1 := by
      have := congrArg c (mul_comm z₀ w)
      rw [map_mul, map_mul] at this
      exact congrArg Subtype.val this
    have h3 : (c z₀).1.1 *ᵥ ((c w).1.1 *ᵥ v) = (c w).1.1 *ᵥ v := by
      rw [← mul_mulVec, hcomm, mul_mulVec, hvf]
    have h4 := eq_or_eq_neg_of_fixed h1 hv0 hvf h3 (dotProduct_mulVec_mulVec _ v v)
    have h5 : (c z).1 = (c w).1 * (c w).1 := by
      rw [h2, map_mul]
      rfl
    rw [h5, mul_mulVec]
    rcases h4 with h4 | h4
    · rw [h4, h4]
    · rw [h4, mulVec_neg, h4, neg_neg]
  obtain ⟨g, hg⟩ := exists_mulVec_eq_e₃ hv
  refine ⟨g, axisRotations_le_of_circle (isClosed_conj_smul hH g)
    ((MulAut.conj g).toMonoidHom.comp (H.subtype.comp c))
    ((MulAut.conj g).injective.comp (Subtype.val_injective.comp hc)) (fun z => ?_) fun z => ?_⟩
  · exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) H (c z).2
  · change (g * (c z).1 * g⁻¹).1 *ᵥ e₃ = e₃
    rw [← hg]
    exact conj_mulVec (hfix z)

/-- **The infinite closed subgroups of `SO(3)`** are the conjugates of `SO(2)` and `O(2)`, and
`SO(3)`. -/
theorem infinite_cases {H : Subgroup SO3} (hH : IsClosed (H : Set SO3)) [Infinite H] :
    (∃ g : SO3, MulAut.conj g • H = axisRotations) ∨
      (∃ g : SO3, MulAut.conj g • H = axisSymmetries) ∨ H = ⊤ := by
  obtain ⟨g, hg⟩ := exists_axisRotations_le_conj hH
  rcases axisRotations_le_cases hg with h | h | h
  · exact Or.inl ⟨g, h⟩
  · exact Or.inr (Or.inl ⟨g, h⟩)
  · refine Or.inr (Or.inr ?_)
    rw [← conj_inv_smul_eq h, Subgroup.eq_top_iff']
    exact fun A => mem_conj_smul.mpr trivial

lemma isClosed_normalizer_of_finite (H : Subgroup SO3) [Finite H] :
    IsClosed (Subgroup.normalizer (H : Set SO3) : Set SO3) :=
  Subgroup.isClosed_normalizer (isClosed_of_finite H)

/-- The normalizer of a finite subgroup of `SO(3)` in which not all squares commute is finite. -/
theorem finite_normalizer {H : Subgroup SO3} [Finite H] (hH : ¬ SquaresCommute H) :
    Finite (Subgroup.normalizer (H : Set SO3)) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  have hle : H ≤ Subgroup.normalizer (H : Set SO3) := Subgroup.le_normalizer
  have key {g : SO3} {K : Subgroup SO3} (hK : K ≤ axisSymmetries)
      (h : MulAut.conj g • Subgroup.normalizer (H : Set SO3) = K) : False :=
    hH (((squaresCommute_conj_iff (g := g)).mp
      (h ▸ squaresCommute_axisSymmetries.mono hK)).mono hle)
  rcases infinite_cases (isClosed_normalizer_of_finite H) with ⟨g, h⟩ | ⟨g, h⟩ | h
  · exact key axisRotations_le_axisSymmetries h
  · exact key le_rfl h
  · have h1 := eq_bot_of_finite_of_normal (Subgroup.normalizer_eq_top_iff.mp h)
    subst h1
    exact hH fun a b => (Subsingleton.elim _ _ : (_ : (⊥ : Subgroup SO3)) = _)

end TopComb.RotationGroup
