module

public import TopComb.GroupTheory.RotationGroup.PoleTypes

/-!
# Rotation groups in normal position

A finite group of rotations is conjugate to one for which a given pole is the last basis vector
`e₃`. Then the stabilizer of `e₃` is the standard cyclic group. We describe the orbit of `e₃` by
cylindrical coordinates, and we bound the order of the group of rotations which preserve a finite
set.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Real
open scoped Pointwise

namespace TopComb.RotationGroup

lemma mem_conj_smul {g A : SO3} {H : Subgroup SO3} :
    A ∈ MulAut.conj g • H ↔ g⁻¹ * A * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply,
    inv_inv]

lemma card_conj_smul (g : SO3) (H : Subgroup SO3) :
    Nat.card (MulAut.conj g • H : Subgroup SO3) = Nat.card H :=
  Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) H).symm.toEquiv

/-- The vector with cylindrical coordinates `s`, `θ` and `c`. -/
def cyl (s c θ : ℝ) : Fin 3 → ℝ := ![s * cos θ, s * sin θ, c]

lemma cyl_two (s c θ : ℝ) : cyl s c θ 2 = c := rfl

lemma rotation_mulVec_cyl (s c θ η : ℝ) :
    (rotation η).1 *ᵥ cyl s c θ = cyl s c (η + θ) := by
  rw [rotation_mulVec, cyl, cyl, cos_add, sin_add]
  ext i
  fin_cases i <;> simp <;> ring

lemma cyl_dotProduct (s c θ η : ℝ) :
    cyl s c θ ⬝ᵥ cyl s c η = s ^ 2 * cos (θ - η) + c ^ 2 := by
  simp [cyl, dotProduct, Fin.sum_univ_three, cos_sub]
  ring

lemma exists_cyl (v : Fin 3 → ℝ) : ∃ s θ, 0 ≤ s ∧ v = cyl s (v 2) θ := by
  let z : ℂ := ⟨v 0, v 1⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, ?_⟩
  ext i
  fin_cases i
  · exact (Complex.norm_mul_cos_arg z).symm
  · exact (Complex.norm_mul_sin_arg z).symm
  · rfl

lemma dotProduct_e₃ (v : Fin 3 → ℝ) : v ⬝ᵥ e₃ = v 2 := by
  simp [dotProduct, Fin.sum_univ_three, e₃]

lemma e₃_dotProduct_self : e₃ ⬝ᵥ e₃ = 1 := dotProduct_e₃ e₃

lemma cyl_dotProduct_self (s c θ : ℝ) : cyl s c θ ⬝ᵥ cyl s c θ = s ^ 2 + c ^ 2 := by
  rw [cyl_dotProduct, sub_self, cos_zero, mul_one]

/-- The rotation group acts transitively on the unit vectors. -/
theorem exists_mulVec_eq_e₃ {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) : ∃ g : SO3, g.1 *ᵥ v = e₃ := by
  obtain ⟨s, θ, -, h⟩ := exists_cyl v
  generalize v 2 = c at h
  subst h
  rw [cyl_dotProduct_self] at hv
  let t : SO3 := ⟨!![c, 0, -s; 0, 1, 0; s, 0, c], by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    · rw [det_fin_three]
      simp
      linarith⟩
  refine ⟨t * rotation (-θ), ?_⟩
  rw [mul_mulVec, rotation_mulVec_cyl, neg_add_cancel]
  ext i
  fin_cases i
  · simp [t, cyl, e₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [t, cyl, e₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [t, cyl, e₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith

lemma rotation_eq_one_iff {m : ℕ} (hm : 0 < m) (k : ℤ) :
    rotation (k * (2 * π / m)) = 1 ↔ (m : ℤ) ∣ k := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← rotation_zero, rotation_eq_iff]
  refine exists_congr fun l => ?_
  rw [zero_add]
  constructor
  · intro h
    have h1 : (k : ℝ) = m * l := by
      have h2 : 2 * π ≠ 0 := two_pi_pos.ne'
      field_simp at h
      linarith
    exact_mod_cast h1
  · rintro rfl
    push_cast
    field_simp

/-- The standard cyclic group with index `m` has order `m`. -/
theorem card_cyclicRotations {m : ℕ} (hm : 0 < m) : Nat.card (cyclicRotations m) = m := by
  have h (k : ℤ) : rotation (2 * π / m) ^ k = 1 ↔ (m : ℤ) ∣ k := by
    rw [← rotation_int_mul, rotation_eq_one_iff hm]
  rw [cyclicRotations, Nat.card_zpowers]
  refine Nat.dvd_antisymm ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, h]
  · rw [← Int.natCast_dvd_natCast, ← h, zpow_natCast, pow_orderOf_eq_one]

lemma finite_cyclicRotations {m : ℕ} (hm : 0 < m) : Finite (cyclicRotations m) :=
  Nat.finite_of_card_ne_zero (by rw [card_cyclicRotations hm]; exact hm.ne')

lemma cyclicRotations_le_axisRotations (m : ℕ) : cyclicRotations m ≤ axisRotations := fun _ hA =>
  mem_axisRotations_iff.mpr ((mem_cyclicRotations.mp hA).imp' _ fun _ => id)

/-- The elements of the standard cyclic group with index `m` are the rotations about the last
coordinate axis whose order divides `m`. -/
lemma mem_cyclicRotations_iff_pow {m : ℕ} (hm : 0 < m) {A : SO3} (hA : A ∈ axisRotations) :
    A ∈ cyclicRotations m ↔ A ^ m = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · intro h
    have := finite_cyclicRotations hm
    have h1 := pow_card_eq_one' (x := (⟨A, h⟩ : cyclicRotations m))
    rw [card_cyclicRotations hm] at h1
    exact congrArg Subtype.val h1
  · obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.mp hA
    intro h
    rw [← zpow_natCast, ← rotation_int_mul, ← rotation_zero, rotation_eq_iff] at h
    obtain ⟨k, hk⟩ := h
    refine mem_cyclicRotations.mpr ⟨k, ?_⟩
    push_cast at hk
    congr 1
    field_simp
    linarith

/-- A finite group of rotations about the last coordinate axis is a standard cyclic group. -/
theorem eq_cyclicRotations {K : Subgroup SO3} [Finite K] (hK : K ≤ axisRotations) :
    K = cyclicRotations (Nat.card K) := by
  have hm : 0 < Nat.card K := Nat.card_pos
  have := finite_cyclicRotations hm
  refine Subgroup.eq_of_le_of_card_ge (fun A hA => ?_) (card_cyclicRotations hm).le
  rw [mem_cyclicRotations_iff_pow hm (hK hA)]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨A, hA⟩ : K)))

/-- The orbit of the last basis vector under a group of rotations. -/
def axisOrbit (H : Subgroup SO3) : Set (Fin 3 → ℝ) := (fun A : SO3 => A.1 *ᵥ e₃) '' (H : Set SO3)

lemma e₃_mem_axisOrbit (H : Subgroup SO3) : e₃ ∈ axisOrbit H := ⟨1, one_mem H, one_mulVec _⟩

lemma mulVec_mem_axisOrbit {H : Subgroup SO3} {A : SO3} (hA : A ∈ H) {v : Fin 3 → ℝ}
    (hv : v ∈ axisOrbit H) : A.1 *ᵥ v ∈ axisOrbit H := by
  obtain ⟨B, hB, rfl⟩ := hv
  exact ⟨A * B, mul_mem hA hB, mul_mulVec _ _ _⟩

lemma dotProduct_self_of_mem_axisOrbit {H : Subgroup SO3} {v : Fin 3 → ℝ}
    (hv : v ∈ axisOrbit H) : v ⬝ᵥ v = 1 := by
  obtain ⟨B, hB, rfl⟩ := hv
  exact (dotProduct_mulVec_mulVec B _ _).trans e₃_dotProduct_self

lemma finite_axisOrbit (H : Subgroup SO3) [Finite H] : (axisOrbit H).Finite :=
  (Set.toFinite _).image _

lemma le_setRotations_axisOrbit (H : Subgroup SO3) : H ≤ setRotations (axisOrbit H) := fun A hA v =>
  ⟨fun h => by
    have := mulVec_mem_axisOrbit (inv_mem hA) h
    rwa [← mul_mulVec, inv_mul_cancel, one_mulVec] at this, mulVec_mem_axisOrbit hA⟩

/-- The inner product of two elements of the orbit of the last basis vector is the last coordinate
of an element of the orbit, and it is `1` only if the two elements agree. -/
lemma exists_dotProduct_eq {H : Subgroup SO3} {u v : Fin 3 → ℝ} (hu : u ∈ axisOrbit H)
    (hv : v ∈ axisOrbit H) :
    ∃ w ∈ axisOrbit H, w 2 = u ⬝ᵥ v ∧ (w = e₃ → v = u) ∧ (w = -e₃ → v = -u) := by
  obtain ⟨A, hA, rfl⟩ := hu
  refine ⟨A⁻¹.1 *ᵥ v, mulVec_mem_axisOrbit (inv_mem hA) hv, ?_, ?_, ?_⟩
  · rw [← dotProduct_e₃ (A⁻¹.1 *ᵥ v), ← dotProduct_mulVec_mulVec A, ← mul_mulVec, mul_inv_cancel,
      one_mulVec,
      dotProduct_comm]
  · exact inv_mulVec_eq_iff.mp
  · intro h
    rw [inv_mulVec_eq_iff.mp h, mulVec_neg]

/-- The orbit of the last basis vector has as many elements as the index of the stabilizer. -/
theorem ncard_axisOrbit_mul (H : Subgroup SO3) :
    (axisOrbit H).ncard * Nat.card (H ⊓ axisRotations : Subgroup SO3) = Nat.card H := by
  let v : UnitVector := ⟨e₃, e₃_dotProduct_self⟩
  have h1 : Nat.card (stabilizer H v) = Nat.card (H ⊓ axisRotations : Subgroup SO3) :=
    Nat.card_congr
      { toFun := fun A => ⟨A.1.1, A.1.2, congrArg Subtype.val A.2⟩
        invFun := fun A => ⟨⟨A.1, A.2.1⟩, Subtype.ext A.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h2 : Nat.card (orbit H v) = (axisOrbit H).ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun w => ⟨w.1.1, ?_⟩
        invFun := fun w => ⟨⟨w.1, dotProduct_self_of_mem_axisOrbit w.2⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · obtain ⟨A, hA⟩ := w.2
      exact ⟨A.1, A.2, congrArg Subtype.val hA⟩
    · obtain ⟨A, hA, h⟩ := w.2
      exact ⟨⟨A, hA⟩, Subtype.ext h⟩
  rw [← h1, ← h2, Nat.card_congr (orbitEquivQuotientStabilizer H v), mul_comm,
    ← Subgroup.index_eq_card, Subgroup.card_mul_index]

/-- A finite rotation group is conjugate to one for which a given pole is the last basis vector, and
then the stabilizer of the last basis vector is a standard cyclic group. -/
theorem exists_conj_inf_axisRotations {H : Subgroup SO3} [Finite H] (v : UnitVector) :
    ∃ g : SO3, g • v = ⟨e₃, e₃_dotProduct_self⟩ ∧
      (MulAut.conj g • H : Subgroup SO3) ⊓ axisRotations =
        cyclicRotations (Nat.card (stabilizer H v)) := by
  obtain ⟨g, hg⟩ := exists_mulVec_eq_e₃ v.2
  refine ⟨g, Subtype.ext hg, ?_⟩
  have hg' : g⁻¹.1 *ᵥ e₃ = v.1 := inv_mulVec_eq_iff.mpr hg.symm
  let K : Subgroup SO3 := (MulAut.conj g • H : Subgroup SO3) ⊓ axisRotations
  have hf : Finite (MulAut.conj g • H : Subgroup SO3) :=
    Finite.of_equiv _ (Subgroup.equivSMul (MulAut.conj g) H).toEquiv
  have hfK : Finite K := Finite.Set.subset (MulAut.conj g • H : Subgroup SO3) fun _ h => h.1
  have hcard : Nat.card K = Nat.card (stabilizer H v) := by
    refine Nat.card_congr
      { toFun := fun A => ⟨⟨g⁻¹ * A.1 * g, mem_conj_smul.mp A.2.1⟩, Subtype.ext ?_⟩
        invFun := fun A => ⟨g * A.1.1 * g⁻¹, mem_conj_smul.mpr ?_, ?_⟩
        left_inv := fun A => Subtype.ext ?_
        right_inv := fun A => Subtype.ext (Subtype.ext ?_) }
    · change (g⁻¹ * A.1 * g).1 *ᵥ v.1 = v.1
      have h2 : A.1.1 *ᵥ e₃ = e₃ := A.2.2
      rw [mul_mulVec, mul_mulVec, hg, h2, hg']
    · rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      exact A.1.2
    · change (g * A.1.1 * g⁻¹).1 *ᵥ e₃ = e₃
      have h2 : A.1.1.1 *ᵥ v.1 = v.1 := congrArg Subtype.val A.2
      rw [mul_mulVec, mul_mulVec, hg', h2, hg]
    · change g * (g⁻¹ * A.1 * g) * g⁻¹ = A.1
      group
    · change g⁻¹ * (g * A.1.1 * g⁻¹) * g = A.1.1
      group
  rw [← hcard]
  exact eq_cyclicRotations inf_le_right

/-- The group of rotations which preserve a finite set `V` that contains two linearly independent
vectors `a`, `b` is finite, and its order is at most the number of pairs of elements of `V` with the
same inner product as `a` and `b`. -/
theorem card_setRotations_le {V : Set (Fin 3 → ℝ)} (hV : V.Finite) {a b : Fin 3 → ℝ} (ha : a ∈ V)
    (hb : b ∈ V) (hab : a ⨯₃ b ≠ 0) : Finite (setRotations V) ∧
      Nat.card (setRotations V) ≤ {p ∈ V ×ˢ V | p.1 ⬝ᵥ p.2 = a ⬝ᵥ b}.ncard := by
  let P : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := {p ∈ V ×ˢ V | p.1 ⬝ᵥ p.2 = a ⬝ᵥ b}
  have hP : P.Finite := (hV.prod hV).subset fun _ h => h.1
  have := hP.to_subtype
  let f : setRotations V → P := fun A =>
    ⟨(A.1.1 *ᵥ a, A.1.1 *ᵥ b), ⟨(A.2 a).mpr ha, (A.2 b).mpr hb⟩, dotProduct_mulVec_mulVec A.1 a b⟩
  have hf : Function.Injective f := fun A B h => by
    have h1 : A.1.1 *ᵥ a = B.1.1 *ᵥ a := congrArg (fun p => p.1.1) h
    have h2 : A.1.1 *ᵥ b = B.1.1 *ᵥ b := congrArg (fun p => p.1.2) h
    refine Subtype.ext (inv_mul_eq_one.mp (eq_one_of_fixed (A := B.1⁻¹ * A.1) ?_ ?_ hab)).symm
    · rw [mul_mulVec, inv_mulVec_eq_iff, h1]
    · rw [mul_mulVec, inv_mulVec_eq_iff, h2]
  exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans_eq
    (Nat.card_coe_set_eq P)⟩

end TopComb.RotationGroup
