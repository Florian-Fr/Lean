module

public import TopComb.GroupTheory.RotationGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Field

/-!
# Poles of finite rotation groups

A rotation different from the identity has an axis and thus fixes two unit vectors. The poles of a
finite subgroup `H` of `SO(3)` are the unit vectors which are fixed by a nontrivial element of `H`.
The group `H` acts on its poles. Counting pairs of a pole and a nontrivial rotation which fixes it
gives, for every function `f` on `H`, the identity `sum_poles`. For `f = 1` this is the equation
`∑ (1 - 1/nᵢ) = 2 (1 - 1/|H|)`, where the sum is over the orbits of poles and `nᵢ` is the order of
the stabilizers in the orbit, see `sum_orbits_one_sub_inv`.
-/

@[expose] public section

noncomputable section

open Matrix MulAction

namespace TopComb.RotationGroup

/-- Every rotation of three-dimensional space has an axis: it fixes a unit vector. -/
theorem exists_unit_fixed (A : SO3) : ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ A.1 *ᵥ v = v := by
  have hdet : (A.1 - 1).det = 0 := by
    have h1 : A.1.det = 1 := (mem_specialOrthogonalGroup_iff.mp A.2).2
    have h2 : A.1ᵀ * (A.1 - 1) = -(A.1 - 1)ᵀ := by
      rw [Matrix.mul_sub, transpose_mul_self, Matrix.mul_one, transpose_sub, transpose_one, neg_sub]
    have h3 := congrArg Matrix.det h2
    rw [det_mul, det_transpose, h1, one_mul, det_neg, det_transpose] at h3
    simp at h3
    linarith
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv' : A.1 *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h
  have hpos : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne ?_ fun h0 => hv (dotProduct_self_eq_zero.mp h0.symm)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, ?_, by rw [mulVec_smul, hv']⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- The type of unit vectors of three-dimensional space. -/
abbrev UnitVector := {v : Fin 3 → ℝ // v ⬝ᵥ v = 1}

/-- The rotation group acts on the unit vectors. -/
instance : MulAction SO3 UnitVector where
  smul A v := ⟨A.1 *ᵥ v.1, by rw [dotProduct_mulVec_mulVec, v.2]⟩
  one_smul v := Subtype.ext (one_mulVec v.1)
  mul_smul A B v := Subtype.ext (mul_mulVec A B v.1)

lemma coe_smul_unitVector (A : SO3) (v : UnitVector) : (A • v : UnitVector).1 = A.1 *ᵥ v.1 := rfl

lemma smul_unitVector_eq_iff {A : SO3} {v w : UnitVector} : A • v = w ↔ A.1 *ᵥ v.1 = w.1 :=
  Subtype.ext_iff

lemma UnitVector.ne_zero (v : UnitVector) : v.1 ≠ 0 := fun h => by
  have := v.2
  rw [h, dotProduct_zero] at this
  exact zero_ne_one this

/-- The opposite of a unit vector. -/
instance : Neg UnitVector := ⟨fun v => ⟨-v.1, by rw [neg_dotProduct_neg, v.2]⟩⟩

lemma UnitVector.coe_neg (v : UnitVector) : (-v).1 = -v.1 := rfl

lemma UnitVector.neg_neg (v : UnitVector) : - -v = v := Subtype.ext (_root_.neg_neg v.1)

lemma UnitVector.neg_ne (v : UnitVector) : -v ≠ v := fun h =>
  v.ne_zero (self_eq_neg.mp (congrArg Subtype.val h).symm)

lemma smul_neg_unitVector (A : SO3) (v : UnitVector) : A • (-v) = -(A • v) :=
  Subtype.ext (mulVec_neg v.1 A.1)

/-- A rotation different from the identity fixes exactly two unit vectors, which are opposite to
each other. -/
theorem exists_fixed_eq_pair {A : SO3} (hA : A ≠ 1) :
    ∃ v : UnitVector, fixedBy UnitVector A = {v, -v} := by
  obtain ⟨v, hv, h⟩ := exists_unit_fixed A
  refine ⟨⟨v, hv⟩, Set.ext fun w => ⟨fun hw => ?_, ?_⟩⟩
  · have hw' : A.1 *ᵥ w.1 = w.1 := smul_unitVector_eq_iff.mp hw
    rcases eq_or_eq_neg_of_fixed hA (UnitVector.ne_zero ⟨v, hv⟩) h hw' (w.2.trans hv.symm)
      with h1 | h1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext h1)
  · rintro (rfl | rfl)
    · exact smul_unitVector_eq_iff.mpr h
    · exact smul_unitVector_eq_iff.mpr (by rw [UnitVector.coe_neg, mulVec_neg, h])

variable (H : Subgroup SO3)

/-- The poles of a group of rotations: the unit vectors which are fixed by a nontrivial element of
the group. -/
def Pole := {v : UnitVector // ∃ A ∈ H, A ≠ 1 ∧ A • v = v}

variable {H}

/-- A group of rotations acts on its poles. -/
instance : MulAction H (Pole H) where
  smul A v := ⟨A.1 • v.1, by
    obtain ⟨B, hB, h1, h2⟩ := v.2
    refine ⟨A.1 * B * A.1⁻¹, mul_mem (mul_mem A.2 hB) (inv_mem A.2), ?_, ?_⟩
    · exact fun h => h1 (conj_eq_one_iff.mp h)
    · rw [smul_smul, inv_mul_cancel_right, mul_smul, h2]⟩
  one_smul v := Subtype.ext (one_smul SO3 v.1)
  mul_smul A B v := Subtype.ext (mul_smul A.1 B.1 v.1)

lemma Pole.coe_smul (A : H) (v : Pole H) : (A • v).1 = A.1 • v.1 := rfl

/-- The opposite of a pole is a pole. -/
instance : Neg (Pole H) := ⟨fun v => ⟨-v.1, by
  obtain ⟨B, hB, h1, h2⟩ := v.2
  exact ⟨B, hB, h1, by rw [smul_neg_unitVector, h2]⟩⟩⟩

lemma Pole.coe_neg (v : Pole H) : (-v).1 = -v.1 := rfl

lemma Pole.smul_neg (A : H) (v : Pole H) : A • (-v) = -(A • v) :=
  Subtype.ext (smul_neg_unitVector A.1 v.1)

lemma Pole.stabilizer_neg (v : Pole H) : stabilizer H (-v) = stabilizer H v := by
  ext A
  rw [mem_stabilizer_iff, mem_stabilizer_iff, Pole.smul_neg]
  refine ⟨fun h => Subtype.ext ?_, fun h => by rw [h]⟩
  have h1 := congrArg (fun w : Pole H => -w.1) h
  simpa only [Pole.coe_neg, UnitVector.neg_neg] using h1

/-- A nontrivial element of a rotation group fixes exactly two poles. -/
theorem card_fixedBy_pole {A : H} (hA : A ≠ 1) : Nat.card (fixedBy (Pole H) A) = 2 := by
  have hA' : A.1 ≠ 1 := fun h => hA (Subtype.ext h)
  obtain ⟨v, hv⟩ := exists_fixed_eq_pair hA'
  have e : fixedBy (Pole H) A ≃ fixedBy UnitVector A.1 :=
    { toFun := fun w => ⟨w.1.1, congrArg Subtype.val w.2⟩
      invFun := fun w => ⟨⟨w.1, A.1, A.2, hA', w.2⟩, Subtype.ext w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, hv]
  exact (Nat.card_coe_set_eq _).trans (Set.ncard_pair (UnitVector.neg_ne v).symm)

instance [Finite H] : Finite (Pole H) := by
  have h (A : {A : H // A ≠ 1}) : Finite (fixedBy (Pole H) A.1) :=
    Nat.finite_of_card_ne_zero (by rw [card_fixedBy_pole A.2]; exact two_ne_zero)
  refine Finite.of_surjective
    (fun x : Σ A : {A : H // A ≠ 1}, fixedBy (Pole H) A.1 => x.2.1) fun v => ?_
  obtain ⟨B, hB, h1, h2⟩ := v.2
  exact ⟨⟨⟨⟨B, hB⟩, fun h => h1 (congrArg Subtype.val h)⟩, ⟨v, Subtype.ext h2⟩⟩, rfl⟩

/-- Counting pairs of a pole and a nontrivial rotation which fixes it, with weights which depend on
the rotation. -/
theorem sum_poles [Fintype H] [Fintype (Pole H)] (f : H → ℂ) :
    ∑ v : Pole H, ((∑ᶠ A : stabilizer H v, f A) - f 1) = 2 * ((∑ A : H, f A) - f 1) := by
  classical
  have h1 (v : Pole H) : (∑ᶠ A : stabilizer H v, f A) - f 1 =
      ∑ A ∈ Finset.univ.erase (1 : H), if A • v = v then f A else 0 := by
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_subtype (Finset.univ.filter fun A : H => A • v = v)
      (fun A => by simp [mem_stabilizer_iff]) f, Finset.sum_filter,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H)), ite_eq_left (one_smul H v),
      add_sub_cancel_left]
  simp_rw [h1]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ f (Finset.mem_univ (1 : H)), add_sub_cancel_left,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h2 := card_fixedBy_pole (Finset.ne_of_mem_erase hA)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
  exact_mod_cast h2

variable (H) in
/-- The set of orbits of poles. -/
abbrev PoleOrbit := Quotient (orbitRel H (Pole H))

/-- The order of the stabilizers of the poles in an orbit. -/
def poleOrder (o : PoleOrbit H) : ℕ := Nat.card (stabilizer H o.out)

lemma card_stabilizer_smul (A : H) (v : Pole H) :
    Nat.card (stabilizer H (A • v)) = Nat.card (stabilizer H v) :=
  Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel ⟨A, rfl⟩).toEquiv

lemma poleOrder_mk (v : Pole H) : poleOrder ⟦v⟧ = Nat.card (stabilizer H v) := by
  obtain ⟨A, hA⟩ : (orbitRel H (Pole H)) (⟦v⟧ : PoleOrbit H).out v := Quotient.mk_out v
  rw [poleOrder, ← hA, card_stabilizer_smul]

variable [Finite H]

/-- The stabilizers of poles are nontrivial. -/
lemma two_le_card_stabilizer (v : Pole H) : 2 ≤ Nat.card (stabilizer H v) := by
  obtain ⟨B, hB, h1, h2⟩ := v.2
  have : Nontrivial (stabilizer H v) :=
    ⟨⟨⟨B, hB⟩, Subtype.ext h2⟩, 1, fun h => h1 (congrArg (fun C => (C.1.1 : SO3)) h)⟩
  exact Finite.one_lt_card

lemma two_le_poleOrder (o : PoleOrbit H) : 2 ≤ poleOrder o := two_le_card_stabilizer _

omit [Finite H] in
lemma poleOrder_dvd (o : PoleOrbit H) : poleOrder o ∣ Nat.card H :=
  Subgroup.card_subgroup_dvd_card _

omit [Finite H] in
/-- The number of poles in an orbit is the index of the stabilizer. -/
lemma card_orbit_mul_poleOrder (v : Pole H) :
    Nat.card (orbit H v) * poleOrder ⟦v⟧ = Nat.card H := by
  rw [poleOrder_mk, Nat.card_congr (orbitEquivQuotientStabilizer H v), mul_comm,
    ← Subgroup.index_eq_card, Subgroup.card_mul_index]

/-- The sum over the nontrivial elements of `H` of a function which is invariant under conjugation,
as a sum over the orbits of poles. -/
theorem sum_orbits [Fintype H] [Fintype (PoleOrbit H)] (f : H → ℂ)
    (hf : ∀ A B : H, f (A * B * A⁻¹) = f B) :
    ∑ o : PoleOrbit H, (Nat.card H / poleOrder o : ℂ) *
      ((∑ᶠ A : stabilizer H o.out, f A) - f 1) = 2 * ((∑ A : H, f A) - f 1) := by
  classical
  have := Fintype.ofFinite (Pole H)
  let F : Pole H → ℂ := fun v => (∑ᶠ A : stabilizer H v, f A) - f 1
  have hF (A : H) (v : Pole H) : F (A • v) = F v := by
    change _ - _ = _ - _
    congr 1
    have h1 : stabilizer H (A • v) = (stabilizer H v).map (MulAut.conj A).toMonoidHom :=
      stabilizer_smul_eq_stabilizer_map_conj A v
    refine (finsum_eq_of_bijective (fun B : stabilizer H v => (⟨A * B * A⁻¹, by
      rw [h1]; exact ⟨B, B.2, rfl⟩⟩ : stabilizer H (A • v))) ⟨?_, ?_⟩ fun B => (hf A B).symm).symm
    · intro B C h
      exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
    · rintro ⟨B, hB⟩
      rw [h1] at hB
      obtain ⟨C, hC, rfl⟩ := hB
      exact ⟨⟨C, hC⟩, rfl⟩
  rw [← sum_poles f, ← Fintype.sum_fiberwise (fun v : Pole H => (⟦v⟧ : PoleOrbit H)) F]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h2 (v : {v : Pole H // (⟦v⟧ : PoleOrbit H) = o}) : F v = F o.out := by
    obtain ⟨A, hA⟩ : (orbitRel H (Pole H)) v.1 o.out := by
      rw [← Quotient.eq, Quotient.out_eq]
      exact v.2
    rw [← hA]
    exact hF A _
  rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h3 : Nat.card (orbit H o.out) = Fintype.card {v : Pole H // (⟦v⟧ : PoleOrbit H) = o} := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun v => ?_)
    rw [← orbitRel_apply, ← Quotient.eq, Quotient.out_eq]
  have h4 := card_orbit_mul_poleOrder o.out
  rw [Quotient.out_eq, h3] at h4
  have h5 : (poleOrder o : ℂ) ≠ 0 := by
    have := two_le_poleOrder o
    exact_mod_cast (by lia : poleOrder o ≠ 0)
  rw [div_eq_iff h5, Finset.card_univ]
  exact_mod_cast h4.symm

/-- The class equation of the action on the poles: if `nᵢ` are the orders of the stabilizers in the
orbits of poles, then `∑ (1 - 1/nᵢ) = 2 (1 - 1/|H|)`. -/
theorem sum_orbits_one_sub_inv [Fintype (PoleOrbit H)] :
    ∑ o : PoleOrbit H, (1 - (poleOrder o : ℚ)⁻¹) = 2 * (1 - (Nat.card H : ℚ)⁻¹) := by
  have := Fintype.ofFinite H
  have h := sum_orbits (H := H) (fun _ => 1) fun _ _ => rfl
  have hN : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 (o : PoleOrbit H) : (Nat.card H / poleOrder o : ℂ) *
      ((∑ᶠ _ : stabilizer H o.out, (1 : ℂ)) - 1) = Nat.card H * (1 - (poleOrder o : ℂ)⁻¹) := by
    have h5 : (poleOrder o : ℂ) ≠ 0 := by
      have := two_le_poleOrder o
      exact_mod_cast (by lia : poleOrder o ≠ 0)
    have h6 : ∑ᶠ _ : stabilizer H o.out, (1 : ℂ) = poleOrder o := by
      have := Fintype.ofFinite (stabilizer H o.out)
      rw [finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
        ← Nat.card_eq_fintype_card]
      rfl
    rw [h6]
    field_simp
  simp_rw [h1] at h
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at h
  have h2 : ∑ o : PoleOrbit H, (1 - (poleOrder o : ℂ)⁻¹) = 2 * (1 - (Nat.card H : ℂ)⁻¹) := by
    refine mul_left_cancel₀ hN (h.trans ?_)
    field_simp
  have h3 : ((∑ o : PoleOrbit H, (1 - (poleOrder o : ℚ)⁻¹) : ℚ) : ℂ) =
      ((2 * (1 - (Nat.card H : ℚ)⁻¹) : ℚ) : ℂ) := by
    push_cast
    exact h2
  exact Rat.cast_injective h3

end TopComb.RotationGroup
