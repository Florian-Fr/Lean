module

public import TopComb.GroupTheory.RotationGroup.Normalizers
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Dimensions of fixed spaces of representations of the rotation group

Let `W` be a finite dimensional complex representation of `SO(3)`. For a finite subgroup `H` with
orbits of poles represented by `v₁, …, vᵣ` we show
`∑ dim W^(Hᵢ) = 2 dim W^H + (r - 2) dim W`, where `Hᵢ` is the stabilizer of `vᵢ` in `H`.

The irreducible representation of dimension `2n + 1` has the character
`1 + 2 ∑ cos (kθ)`, `1 ≤ k ≤ n`, at the rotation by `θ`. For every representation with this
character we compute the dimensions of the fixed spaces of the finite subgroups.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Real
open scoped Pointwise

namespace TopComb.RotationGroup

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ SO3 W)

/-- The dimension of the space of vectors which are fixed by a subgroup. -/
def fixedDim (K : Subgroup SO3) : ℕ :=
  Module.finrank ℂ (Representation.invariants (ρ.comp K.subtype))

/-- The dimension of the fixed space of a finite subgroup is the average of the character. -/
theorem card_mul_fixedDim (K : Subgroup SO3) [Fintype K] :
    (Nat.card K : ℂ) * fixedDim ρ K = ∑ A : K, ρ.character A.1 := by
  have h0 : (Nat.card K : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have := invertibleOfNonzero h0
  have h := Representation.card_inv_mul_sum_char_eq_finrank (ρ.comp K.subtype)
  rw [fixedDim, ← h, mul_inv_cancel_left₀ h0]
  rfl

omit [FiniteDimensional ℂ W] in
lemma character_conj (g A : SO3) : ρ.character (g * A * g⁻¹) = ρ.character A :=
  Representation.char_conj ρ A g

/-- Conjugate subgroups have fixed spaces of the same dimension. -/
theorem fixedDim_conj (g : SO3) (K : Subgroup SO3) [Finite K] :
    fixedDim ρ (MulAut.conj g • K) = fixedDim ρ K := by
  have hf : Finite (MulAut.conj g • K : Subgroup SO3) :=
    Finite.of_equiv _ (Subgroup.equivSMul (MulAut.conj g) K).toEquiv
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (MulAut.conj g • K : Subgroup SO3)
  have h0 : (Nat.card K : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 := card_mul_fixedDim ρ (MulAut.conj g • K)
  rw [card_conj_smul] at h1
  have h2 : (fixedDim ρ (MulAut.conj g • K) : ℂ) = fixedDim ρ K := by
    refine mul_left_cancel₀ h0 ?_
    rw [h1, card_mul_fixedDim]
    exact (Fintype.sum_equiv (Subgroup.equivSMul (MulAut.conj g) K).toEquiv _ _ fun A =>
      (character_conj ρ g A.1).symm).symm
  exact_mod_cast h2

/-- The stabilizer of a pole of `H` as a group of rotations. -/
def poleGroup {H : Subgroup SO3} (v : Pole H) : Subgroup SO3 := (stabilizer H v).map H.subtype

lemma card_poleGroup {H : Subgroup SO3} (v : Pole H) :
    Nat.card (poleGroup v) = Nat.card (stabilizer H v) :=
  Nat.card_congr ((stabilizer H v).equivMapOfInjective _ H.subtype_injective).symm.toEquiv

/-- The stabilizer of a pole is conjugate to a standard cyclic group. -/
theorem exists_conj_poleGroup {H : Subgroup SO3} [Finite H] (v : Pole H) :
    ∃ g : SO3, MulAut.conj g • poleGroup v = cyclicRotations (Nat.card (stabilizer H v)) := by
  obtain ⟨g, hg, -⟩ := exists_conj_inf_axisRotations (H := H) v.1
  refine ⟨g, ?_⟩
  have hf : Finite (poleGroup v) := Finite.of_equiv _
    ((stabilizer H v).equivMapOfInjective _ H.subtype_injective).toEquiv
  have hf' : Finite (MulAut.conj g • poleGroup v : Subgroup SO3) :=
    Finite.of_equiv _ (Subgroup.equivSMul (MulAut.conj g) _).toEquiv
  have hle : MulAut.conj g • poleGroup v ≤ axisRotations := fun A hA => by
    obtain ⟨B, hB, h1⟩ := mem_conj_smul.mp hA
    have h2 : B.1 • v.1 = v.1 := congrArg Subtype.val hB
    have h3 : A = g * B.1 * g⁻¹ := by
      change B.1 = _ at h1
      rw [h1]
      group
    have h4 : g⁻¹ • (⟨e₃, e₃_dotProduct_self⟩ : UnitVector) = v.1 := by rw [← hg, inv_smul_smul]
    have h5 : A • (⟨e₃, e₃_dotProduct_self⟩ : UnitVector) = ⟨e₃, e₃_dotProduct_self⟩ := by
      rw [h3, mul_smul, mul_smul, h4, h2, hg]
    exact congrArg Subtype.val h5
  rw [eq_cyclicRotations hle, card_conj_smul, card_poleGroup]

/-- The dimensions of the fixed spaces of the stabilizers of the poles determine the dimension of
the fixed space of a finite group of rotations. -/
theorem sum_fixedDim_poleGroup {H : Subgroup SO3} [Finite H] [Fintype (PoleOrbit H)] :
    ∑ o : PoleOrbit H, fixedDim ρ (poleGroup o.out) + 2 * Module.finrank ℂ W =
      2 * fixedDim ρ H + Fintype.card (PoleOrbit H) * Module.finrank ℂ W := by
  have := Fintype.ofFinite H
  have hN : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h := sum_orbits (H := H) (fun A => ρ.character A.1) fun A B => character_conj ρ A.1 B.1
  have h1 (o : PoleOrbit H) : ∑ᶠ A : stabilizer H o.out, ρ.character A.1.1 =
      poleOrder o * fixedDim ρ (poleGroup o.out) := by
    have := Fintype.ofFinite (stabilizer H o.out)
    let e : stabilizer H o.out ≃ poleGroup o.out :=
      ((stabilizer H o.out).equivMapOfInjective _ H.subtype_injective).toEquiv
    have : Fintype (poleGroup o.out) := Fintype.ofEquiv _ e
    have h2 := card_mul_fixedDim ρ (poleGroup o.out)
    rw [card_poleGroup] at h2
    rw [finsum_eq_sum_of_fintype, poleOrder, h2]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hone : ρ.character 1 = Module.finrank ℂ W := Representation.char_one ρ
  have h3 := sum_orbits_one_sub_inv (H := H)
  have h3' : ∑ o : PoleOrbit H, (1 - (poleOrder o : ℂ)⁻¹) = 2 * (1 - (Nat.card H : ℂ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℂ)) h3
    push_cast at this
    exact this
  have h4 : ∀ o : PoleOrbit H, (Nat.card H / poleOrder o : ℂ) *
      ((∑ᶠ A : stabilizer H o.out, ρ.character A.1.1) - ρ.character (1 : H).1) =
      Nat.card H * (fixedDim ρ (poleGroup o.out) - Module.finrank ℂ W +
        (1 - (poleOrder o : ℂ)⁻¹) * Module.finrank ℂ W) := fun o => by
    have h5 : (poleOrder o : ℂ) ≠ 0 := by
      have := two_le_poleOrder o
      exact_mod_cast (by lia : poleOrder o ≠ 0)
    rw [h1, OneMemClass.coe_one, hone]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun o _ => h4 o, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, h3', ← card_mul_fixedDim, OneMemClass.coe_one, hone,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
  have h6 : (∑ o : PoleOrbit H, (fixedDim ρ (poleGroup o.out) : ℂ)) + 2 * Module.finrank ℂ W =
      2 * fixedDim ρ H + Fintype.card (PoleOrbit H) * Module.finrank ℂ W := by
    refine mul_left_cancel₀ hN ?_
    field_simp at h
    linear_combination h
  exact_mod_cast h6

/-- The value at the rotation by `θ` of the character of the irreducible representation of `SO(3)`
of dimension `2n + 1`, which is `∑ exp (ikθ)` with the sum over `-n ≤ k ≤ n`. -/
def irreducibleCharacter (n : ℕ) (θ : ℝ) : ℝ := 1 + 2 * ∑ k ∈ Finset.Ioc 0 n, cos (k * θ)

/-- A representation of `SO(3)` has the character of the irreducible representation of dimension
`2n + 1`. -/
def HasIrreducibleCharacter (n : ℕ) : Prop :=
  ∀ θ : ℝ, ρ.character (rotation θ) = (irreducibleCharacter n θ : ℂ)

lemma sum_cos_multiples {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∑ j ∈ Finset.range m, cos (k * (j * (2 * π / m))) = if m ∣ k then (m : ℝ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  split_ifs with h
  · obtain ⟨l, rfl⟩ := h
    have h1 (j : ℕ) : cos ((m * l : ℕ) * (j * (2 * π / m))) = 1 := by
      have : ((m * l : ℕ) : ℝ) * (j * (2 * π / m)) = ((l * j : ℕ) : ℝ) * (2 * π) := by
        push_cast
        field_simp
      rw [this, cos_nat_mul_two_pi]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  · have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
    set ζ := Complex.exp (2 * π * Complex.I / m) with hζd
    have h1 : ζ ^ k ≠ 1 := fun h1 => h ((hζ.pow_eq_one_iff_dvd k).mp h1)
    have h2 : ∑ j ∈ Finset.range m, (ζ ^ k) ^ j = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr h1.symm)
      rw [mul_neg_geom_sum, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    have h3 (j : ℕ) : ((ζ ^ k) ^ j).re = cos (k * (j * (2 * π / m))) := by
      have h4 : (ζ ^ k) ^ j = Complex.exp ((k * (j * (2 * π / m)) : ℝ) * Complex.I) := by
        rw [hζd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h4, Complex.exp_ofReal_mul_I_re]
    rw [← Finset.sum_congr rfl fun j _ => h3 j, ← Complex.re_sum, h2, Complex.zero_re]

variable {ρ} {n : ℕ} (hρ : HasIrreducibleCharacter ρ n)

include hρ

/-- The dimension of the representation. -/
lemma finrank_of_hasIrreducibleCharacter : Module.finrank ℂ W = 2 * n + 1 := by
  have h := hρ 0
  rw [rotation_zero, Representation.char_one] at h
  have h1 : irreducibleCharacter n 0 = ((2 * n + 1 : ℕ) : ℝ) := by
    simp [irreducibleCharacter]
    ring
  rw [h1] at h
  exact_mod_cast h

/-- The fixed space of the cyclic group of order `m` in the irreducible representation of dimension
`2n + 1` has dimension `1 + 2⌊n/m⌋`. -/
theorem fixedDim_cyclicRotations {m : ℕ} (hm : 0 < m) :
    fixedDim ρ (cyclicRotations m) = 1 + 2 * (n / m) := by
  have hfin := finite_cyclicRotations hm
  have := Fintype.ofFinite (cyclicRotations m)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := card_mul_fixedDim ρ (cyclicRotations m)
  rw [card_cyclicRotations hm] at h
  let f : Fin m → cyclicRotations m := fun j =>
    ⟨rotation ((j : ℤ) * (2 * π / m)), mem_cyclicRotations.mpr ⟨_, rfl⟩⟩
  have hf : Function.Injective f := fun i j hij => by
    have h1 : rotation (((i : ℤ) - (j : ℤ) : ℤ) * (2 * π / m)) = 1 := by
      have h2 : rotation ((i : ℤ) * (2 * π / m)) = rotation ((j : ℤ) * (2 * π / m)) :=
        congrArg Subtype.val hij
      push_cast at h2 ⊢
      rw [sub_mul, sub_eq_add_neg, rotation_add, h2, rotation_neg, mul_inv_cancel]
    have h2 := Int.eq_zero_of_abs_lt_dvd ((rotation_eq_one_iff hm _).mp h1)
      (abs_lt.mpr ⟨by lia, by lia⟩)
    exact Fin.ext (by lia)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_cyclicRotations hm]⟩
  have h1 : ∑ A : cyclicRotations m, ρ.character A.1 =
      ((∑ j ∈ Finset.range m, irreducibleCharacter n (j * (2 * π / m)) : ℝ) : ℂ) := by
    rw [← hbij.sum_comp, Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range
      (fun j => (irreducibleCharacter n (j * (2 * π / m)) : ℂ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ρ.character (rotation _) = _
    rw [hρ, Int.cast_natCast]
  have h2 : ∑ j ∈ Finset.range m, irreducibleCharacter n (j * (2 * π / m)) =
      m * (1 + 2 * (n / m : ℕ)) := by
    simp only [irreducibleCharacter]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun k _ => sum_cos_multiples hm k, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, Finset.card_range,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [h1, h2] at h
  have h3 : (fixedDim ρ (cyclicRotations m) : ℂ) = ((1 + 2 * (n / m) : ℕ) : ℂ) := by
    refine mul_left_cancel₀ hm0 (h.trans ?_)
    push_cast
    ring
  exact_mod_cast h3

/-- For a finite group of rotations with three orbits of poles and stabilizers of orders `a`, `b`
and `c`, the fixed space in the irreducible representation of dimension `2n + 1` has dimension
`1 + ⌊n/a⌋ + ⌊n/b⌋ + ⌊n/c⌋ - n`. -/
theorem HasPoleType.fixedDim_add {H : Subgroup SO3} [Finite H] {a b c : ℕ}
    (h : HasPoleType H a b c) : fixedDim ρ H + n = 1 + n / a + n / b + n / c := by
  classical
  have := Fintype.ofFinite (PoleOrbit H)
  obtain ⟨e, he⟩ := h
  have h1 (o : PoleOrbit H) : fixedDim ρ (poleGroup o.out) = 1 + 2 * (n / poleOrder o) := by
    obtain ⟨g, hg⟩ := exists_conj_poleGroup o.out
    have hf : Finite (poleGroup o.out) := Finite.of_equiv _
      ((stabilizer H o.out).equivMapOfInjective _ H.subtype_injective).toEquiv
    rw [← fixedDim_conj ρ g, hg]
    exact fixedDim_cyclicRotations hρ (by have := two_le_poleOrder o; exact this.trans_lt' two_pos)
  have h2 := sum_fixedDim_poleGroup ρ (H := H)
  rw [Finset.sum_congr rfl fun o _ => h1 o, ← e.sum_comp, Fin.sum_univ_three, he, he, he,
    ← Fintype.card_congr e, Fintype.card_fin, finrank_of_hasIrreducibleCharacter hρ] at h2
  simp only [cons_val] at h2
  lia

omit hρ in
/-- Every rotation of order two is conjugate to the rotation by `π`. -/
lemma exists_conj_rotation_pi {A : SO3} (h1 : A ≠ 1) (h2 : A * A = 1) :
    ∃ g : SO3, A = g * rotation π * g⁻¹ := by
  obtain ⟨v, hv, hAv⟩ := exists_unit_fixed A
  obtain ⟨g, hg⟩ := exists_mulVec_eq_e₃ hv
  have h3 := conj_mulVec (g := g) hAv
  rw [hg] at h3
  obtain ⟨θ, hθ⟩ := exists_rotation h3
  have h4 : A = g⁻¹ * rotation θ * g := by
    rw [← hθ]
    group
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv, h4]
  congr 2
  have h5 : rotation θ * rotation θ = 1 := by
    rw [← hθ]
    have h6 : g * A * g⁻¹ * (g * A * g⁻¹) = g * (A * A) * g⁻¹ := by group
    rw [h6, h2, mul_one, mul_inv_cancel]
  rw [← rotation_add, ← rotation_zero, rotation_eq_iff] at h5
  obtain ⟨k, hk⟩ := h5
  obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' k
  · refine absurd ?_ h1
    rw [h4]
    have h7 : rotation θ = 1 := by
      rw [← rotation_zero, rotation_eq_iff]
      exact ⟨l, by push_cast at hk; linarith⟩
    rw [h7, mul_one, inv_mul_cancel]
  · exact rotation_eq_iff.mpr ⟨l, by push_cast at hk; linarith⟩

omit [FiniteDimensional ℂ W] in
/-- The value of the character at the rotations of order two is `(-1)ⁿ`. -/
lemma character_of_mul_self {A : SO3} (h1 : A ≠ 1) (h2 : A * A = 1) :
    ρ.character A = (-1) ^ n := by
  obtain ⟨g, rfl⟩ := exists_conj_rotation_pi h1 h2
  rw [character_conj, hρ]
  have h3 : ∀ n : ℕ, irreducibleCharacter n π = (-1) ^ n := fun n => by
    induction n with
    | zero => simp [irreducibleCharacter]
    | succ n ih =>
      have h4 : irreducibleCharacter (n + 1) π =
          irreducibleCharacter n π + 2 * cos ((n + 1 : ℕ) * π) := by
        simp only [irreducibleCharacter]
        rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
        ring
      rw [h4, ih, cos_nat_mul_pi, pow_succ]
      ring
  rw [h3]
  push_cast
  rfl

omit hρ in
/-- A sum over the dihedral group is the sum over the cyclic group of the rotations about the last
coordinate axis and its other coset. -/
theorem sum_dihedralRotations {m : ℕ} [Fintype (dihedralRotations m)]
    [Fintype (cyclicRotations m)] (f : SO3 → ℂ) :
    ∑ A : dihedralRotations m, f A.1 =
      ∑ A : cyclicRotations m, f A.1 + ∑ A : cyclicRotations m, f (A.1 * flip) := by
  classical
  let g : cyclicRotations m ⊕ cyclicRotations m → dihedralRotations m :=
    Sum.elim (fun A => ⟨A.1, cyclicRotations_le_dihedralRotations m A.2⟩)
      fun A => ⟨A.1 * flip, mul_mem (cyclicRotations_le_dihedralRotations m A.2)
        (flip_mem_dihedralRotations m)⟩
  have key {A B : cyclicRotations m} (h : A.1 = B.1 * flip) : False := by
    refine flip_notMem_axisRotations (cyclicRotations_le_axisRotations m ?_)
    rw [← inv_mul_eq_iff_eq_mul.mpr h]
    exact mul_mem (inv_mem B.2) A.2
  have hg : Function.Bijective g := by
    constructor
    · rintro (A | A) (B | B) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun C => (C.1 : SO3)) h))
      · exact (key (congrArg (fun C => (C.1 : SO3)) h)).elim
      · exact (key (congrArg (fun C => (C.1 : SO3)) h).symm).elim
      · exact congrArg Sum.inr
          (Subtype.ext (mul_right_cancel (congrArg (fun C => (C.1 : SO3)) h)))
    · rintro ⟨A, hA⟩
      obtain ⟨k, rfl | rfl⟩ := mem_dihedralRotations.mp hA
      · exact ⟨Sum.inl ⟨_, mem_cyclicRotations.mpr ⟨k, rfl⟩⟩, rfl⟩
      · exact ⟨Sum.inr ⟨_, mem_cyclicRotations.mpr ⟨k, rfl⟩⟩, rfl⟩
  rw [← hg.sum_comp fun A : dihedralRotations m => f A.1, Fintype.sum_sum_type]
  rfl

omit hρ in
lemma finite_dihedralRotations {m : ℕ} (hm : 0 < m) : Finite (dihedralRotations m) := by
  have := finite_cyclicRotations hm
  refine Finite.of_surjective (fun x : cyclicRotations m ⊕ cyclicRotations m =>
    (Sum.elim (fun A => ⟨A.1, cyclicRotations_le_dihedralRotations m A.2⟩)
      (fun A => ⟨A.1 * flip, mul_mem (cyclicRotations_le_dihedralRotations m A.2)
        (flip_mem_dihedralRotations m)⟩) x : dihedralRotations m)) ?_
  rintro ⟨A, hA⟩
  obtain ⟨k, rfl | rfl⟩ := mem_dihedralRotations.mp hA
  · exact ⟨Sum.inl ⟨_, mem_cyclicRotations.mpr ⟨k, rfl⟩⟩, rfl⟩
  · exact ⟨Sum.inr ⟨_, mem_cyclicRotations.mpr ⟨k, rfl⟩⟩, rfl⟩

omit hρ in
/-- The dihedral group with index `m` has order `2m`. -/
theorem card_dihedralRotations {m : ℕ} (hm : 0 < m) : Nat.card (dihedralRotations m) = 2 * m := by
  have := finite_cyclicRotations hm
  have := finite_dihedralRotations hm
  have := Fintype.ofFinite (cyclicRotations m)
  have := Fintype.ofFinite (dihedralRotations m)
  have h := sum_dihedralRotations (m := m) fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, card_cyclicRotations hm] at h
  rw [two_mul]
  exact_mod_cast h

/-- The fixed space of the dihedral group of order `2m` in the irreducible representation of
dimension `2n + 1` has dimension `⌊n/m⌋ + 1/2 + (-1)ⁿ/2`. -/
theorem fixedDim_dihedralRotations {m : ℕ} (hm : 0 < m) :
    (fixedDim ρ (dihedralRotations m) : ℚ) = (n / m : ℕ) + 1 / 2 + (-1) ^ n / 2 := by
  have := finite_cyclicRotations hm
  have := finite_dihedralRotations hm
  have := Fintype.ofFinite (cyclicRotations m)
  have := Fintype.ofFinite (dihedralRotations m)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := card_mul_fixedDim ρ (dihedralRotations m)
  have h1 (A : cyclicRotations m) : ρ.character (A.1 * flip) = (-1) ^ n := by
    obtain ⟨k, hk⟩ := mem_cyclicRotations.mp A.2
    refine character_of_mul_self hρ (fun h2 => ?_) ?_
    · refine flip_notMem_axisRotations (cyclicRotations_le_axisRotations m ?_)
      rw [← inv_eq_of_mul_eq_one_right h2]
      exact inv_mem A.2
    · rw [hk, mul_assoc, ← mul_assoc flip, flip_mul_rotation, mul_assoc _ flip, flip_mul_self,
        mul_one, ← rotation_add, add_neg_cancel, rotation_zero]
  rw [card_dihedralRotations hm, sum_dihedralRotations, ← card_mul_fixedDim,
    fixedDim_cyclicRotations hρ hm, Finset.sum_congr rfl fun A _ => h1 A, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, card_cyclicRotations hm, nsmul_eq_mul] at h
  have h2 : (2 * fixedDim ρ (dihedralRotations m) : ℂ) = 1 + 2 * (n / m : ℕ) + (-1) ^ n := by
    refine mul_left_cancel₀ hm0 ?_
    push_cast at h
    linear_combination h
  have h3 : (2 * fixedDim ρ (dihedralRotations m) : ℚ) = 1 + 2 * (n / m : ℕ) + (-1) ^ n := by
    have h4 : ((2 * fixedDim ρ (dihedralRotations m) : ℚ) : ℂ) =
        ((1 + 2 * (n / m : ℕ) + (-1) ^ n : ℚ) : ℂ) := by
      push_cast
      exact h2
    exact Rat.cast_injective h4
  linear_combination h3 / 2

end TopComb.RotationGroup
