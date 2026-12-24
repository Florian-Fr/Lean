module

public import TopComb.GroupTheory.RotationGroup.PolyhedralGroups
public import TopComb.GroupTheory.RotationGroup.Normalizers

/-!
# The classification of the finite rotation groups

Every finite subgroup of `SO(3)` is conjugate to a cyclic group `cyclicRotations n`, `n ≥ 1`, a
dihedral group `dihedralRotations n`, `n ≥ 2`, or to the group of rotations of a regular
tetrahedron, octahedron or icosahedron (`finite_cases`).

In the group `O(2)` the squares commute with each other. This separates the cyclic and dihedral
groups from the three polyhedral groups: two finite subgroups of `SO(3)` of the same order in which
not all squares commute are conjugate (`exists_conj_eq_of_not_squaresCommute`).
-/

@[expose] public section

noncomputable section

open Matrix MulAction Real
open scoped Pointwise

namespace TopComb.RotationGroup

/-- The tetrahedral group: the rotations which preserve a regular tetrahedron. -/
def tetrahedralRotations : Subgroup SO3 := setRotations tetrahedron

/-- The octahedral group: the rotations which preserve a regular octahedron. -/
def octahedralRotations : Subgroup SO3 := setRotations octahedron

/-- The icosahedral group: the rotations which preserve a regular icosahedron. -/
def icosahedralRotations : Subgroup SO3 := setRotations icosahedron

/-- The condition that the squares of the elements of a group commute with each other. -/
def SquaresCommute (K : Type*) [Group K] : Prop := ∀ a b : K, Commute (a * a) (b * b)

lemma SquaresCommute.of_injective {K L : Type*} [Group K] [Group L] (h : SquaresCommute L)
    (f : K →* L) (hf : Function.Injective f) : SquaresCommute K := fun a b =>
  hf (by simpa only [map_mul] using (h (f a) (f b)).eq)

lemma SquaresCommute.mono {K H : Subgroup SO3} (h : SquaresCommute H) (hle : K ≤ H) :
    SquaresCommute K :=
  h.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

lemma squaresCommute_conj_iff {g : SO3} {H : Subgroup SO3} :
    SquaresCommute (MulAut.conj g • H : Subgroup SO3) ↔ SquaresCommute H :=
  ⟨fun h => h.of_injective (Subgroup.equivSMul (MulAut.conj g) H).toMonoidHom
    (Subgroup.equivSMul (MulAut.conj g) H).injective,
  fun h => h.of_injective (Subgroup.equivSMul (MulAut.conj g) H).symm.toMonoidHom
    (Subgroup.equivSMul (MulAut.conj g) H).symm.injective⟩

lemma mul_self_mem_axisRotations {A : SO3} (hA : A ∈ axisSymmetries) :
    A * A ∈ axisRotations := by
  change (A * A).1 *ᵥ e₃ = e₃
  rcases hA with h | h
  · rw [mul_mulVec, h, h]
  · rw [mul_mulVec, h, mulVec_neg, h, neg_neg]

lemma mul_comm_of_mem_axisRotations {A B : SO3} (hA : A ∈ axisRotations)
    (hB : B ∈ axisRotations) : A * B = B * A := by
  obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.mp hA
  obtain ⟨η, rfl⟩ := mem_axisRotations_iff.mp hB
  rw [← rotation_add, ← rotation_add, add_comm]

/-- The squares in `O(2)` commute with each other. -/
theorem squaresCommute_axisSymmetries : SquaresCommute axisSymmetries := fun A B =>
  Subtype.ext (mul_comm_of_mem_axisRotations (mul_self_mem_axisRotations A.2)
    (mul_self_mem_axisRotations B.2))

lemma conj_smul_conj_smul (g h : SO3) (H : Subgroup SO3) :
    MulAut.conj g • MulAut.conj h • H = MulAut.conj (g * h) • H := by
  rw [smul_smul, ← map_mul]

lemma conj_inv_smul_eq {g : SO3} {H K : Subgroup SO3} (h : MulAut.conj g • H = K) :
    MulAut.conj g⁻¹ • K = H := by
  rw [← h, conj_smul_conj_smul, inv_mul_cancel, map_one, one_smul]

variable {H : Subgroup SO3}

lemma card_stabilizer_coe (v : Pole H) :
    Nat.card (stabilizer H v.1) = Nat.card (stabilizer H v) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun A => by
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)

/-- A pole of a finite rotation group can be moved to the last basis vector. -/
theorem Pole.exists_conj [Finite H] (v : Pole H) :
    ∃ g : SO3, (MulAut.conj g • H : Subgroup SO3) ⊓ axisRotations =
        cyclicRotations (Nat.card (stabilizer H v)) ∧
      ((∃ A : H, A • v = -v) → -e₃ ∈ axisOrbit (MulAut.conj g • H)) := by
  obtain ⟨g, hg, h⟩ := exists_conj_inf_axisRotations (H := H) v.1
  refine ⟨g, by rw [h, card_stabilizer_coe], ?_⟩
  rintro ⟨A, hA⟩
  have hg1 : g.1 *ᵥ v.1.1 = e₃ := congrArg Subtype.val hg
  have hA1 : A.1.1 *ᵥ v.1.1 = -v.1.1 := congrArg (fun w : Pole H => w.1.1) hA
  refine ⟨g * A.1 * g⁻¹, mem_conj_smul.mpr ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
    exact A.2
  · change (g * A.1 * g⁻¹).1 *ᵥ e₃ = -e₃
    rw [mul_mulVec, mul_mulVec, inv_mulVec_eq_iff.mpr hg1.symm, hA1, mulVec_neg, hg1]

lemma HasPoleType.exists_conj [Finite H] {a b c : ℕ} (h : HasPoleType H a b c) (i : Fin 3)
    (hi : ∀ j, ![a, b, c] j = ![a, b, c] i → j = i) :
    ∃ g : SO3, (MulAut.conj g • H : Subgroup SO3) ⊓ axisRotations =
      cyclicRotations (![a, b, c] i) ∧ -e₃ ∈ axisOrbit (MulAut.conj g • H) := by
  obtain ⟨v, hv⟩ := h.exists_pole i
  obtain ⟨g, hg, hneg⟩ := v.exists_conj
  exact ⟨g, by rw [hg, hv], hneg (h.exists_smul_eq i hi hv (by rw [Pole.stabilizer_neg, hv]))⟩

/-- **The finite rotation groups**: every finite subgroup of `SO(3)` is conjugate to a cyclic group,
a dihedral group, or to the tetrahedral, octahedral or icosahedral group. -/
theorem finite_cases (H : Subgroup SO3) [Finite H] :
    (∃ n, 1 ≤ n ∧ ∃ g : SO3, MulAut.conj g • H = cyclicRotations n) ∨
      (∃ n, 2 ≤ n ∧ ∃ g : SO3, MulAut.conj g • H = dihedralRotations n) ∨
      (Nat.card H = 12 ∧ ∃ g : SO3, MulAut.conj g • H = tetrahedralRotations) ∨
      (Nat.card H = 24 ∧ ∃ g : SO3, MulAut.conj g • H = octahedralRotations) ∨
      (Nat.card H = 60 ∧ ∃ g : SO3, MulAut.conj g • H = icosahedralRotations) := by
  by_cases hH : H = ⊥
  · refine Or.inl ⟨1, le_rfl, 1, ?_⟩
    rw [map_one, one_smul, hH, eq_comm, ← Subgroup.card_eq_one, card_cyclicRotations one_pos]
  have key {K : Subgroup SO3} {g : SO3} (h : ∃ g', MulAut.conj g' • MulAut.conj g • H = K) :
      ∃ g', MulAut.conj g' • H = K :=
    h.elim fun g' h => ⟨g' * g, by rw [← conj_smul_conj_smul, h]⟩
  rcases poleType_cases hH with ⟨v, hv⟩ | ⟨k, hk, hN, h⟩ | ⟨hN, h⟩ | ⟨hN, h⟩ | ⟨hN, h⟩
  · refine Or.inl ⟨Nat.card H, Nat.card_pos, ?_⟩
    obtain ⟨g, hg, -⟩ := v.exists_conj
    have hc : Nat.card (stabilizer H v) = Nat.card H := by rw [hv]; exact Subgroup.card_top
    have := finite_conj (H := H) g
    refine ⟨g, ?_⟩
    rw [← hc, ← hg, eq_comm, inf_eq_left]
    have h1 := congrArg (fun K : Subgroup SO3 => Nat.card K) hg
    simp only [hc] at h1
    exact inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left
      (by rw [h1, card_cyclicRotations Nat.card_pos, card_conj_smul]))
  · refine Or.inr (Or.inl ⟨k, hk, ?_⟩)
    obtain ⟨v, hv⟩ := h.exists_pole 2
    obtain ⟨g, hg, -⟩ := v.exists_conj
    rw [hv] at hg
    exact key (g := g) (exists_conj_eq_dihedralRotations hk hg (by rw [card_conj_smul, hN]))
  · refine Or.inr (Or.inr (Or.inl ⟨hN, ?_⟩))
    obtain ⟨v, hv⟩ := h.exists_pole 2
    obtain ⟨g, hg, -⟩ := v.exists_conj
    rw [hv] at hg
    exact key (g := g) (exists_conj_eq_tetrahedron hg (by rw [card_conj_smul, hN]))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, ?_⟩)))
    obtain ⟨g, hg, hneg⟩ := h.exists_conj 2 (by decide)
    exact key (g := g) (exists_conj_eq_octahedron hg (by rw [card_conj_smul, hN]) hneg)
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hN, ?_⟩)))
    obtain ⟨g, hg, hneg⟩ := h.exists_conj 2 (by decide)
    exact key (g := g) (exists_conj_eq_icosahedron hg (by rw [card_conj_smul, hN]) hneg)

/-- A finite rotation group in which not all squares commute is conjugate to one of the three
polyhedral groups. -/
theorem polyhedral_cases [Finite H] (hsq : ¬ SquaresCommute H) :
    (Nat.card H = 12 ∧ ∃ g : SO3, MulAut.conj g • H = tetrahedralRotations) ∨
      (Nat.card H = 24 ∧ ∃ g : SO3, MulAut.conj g • H = octahedralRotations) ∨
      (Nat.card H = 60 ∧ ∃ g : SO3, MulAut.conj g • H = icosahedralRotations) := by
  rcases finite_cases H with ⟨n, -, g, h⟩ | ⟨n, -, g, h⟩ | h
  · refine absurd ((squaresCommute_conj_iff (g := g)).mp ?_) hsq
    rw [h]
    exact squaresCommute_axisSymmetries.mono fun A hA =>
      Or.inl (cyclicRotations_le_axisRotations n hA)
  · refine absurd ((squaresCommute_conj_iff (g := g)).mp ?_) hsq
    rw [h]
    exact squaresCommute_axisSymmetries.mono (dihedralRotations_le_axisSymmetries n)
  · exact h

/-- Two finite rotation groups of the same order in which not all squares commute are conjugate. -/
theorem exists_conj_eq_of_not_squaresCommute {K : Subgroup SO3} [Finite H] [Finite K]
    (hH : ¬ SquaresCommute H) (hK : ¬ SquaresCommute K) (h : Nat.card H = Nat.card K) :
    ∃ g : SO3, MulAut.conj g • H = K := by
  have key {L : Subgroup SO3} : (∃ g : SO3, MulAut.conj g • H = L) →
      (∃ g : SO3, MulAut.conj g • K = L) → ∃ g : SO3, MulAut.conj g • H = K := by
    rintro ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g'⁻¹ * g, by rw [← conj_smul_conj_smul, hg, conj_inv_smul_eq hg']⟩
  rcases polyhedral_cases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases polyhedral_cases hK with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    first | exact key h2 h4 | (rw [h1, h3] at h; norm_num at h)

end TopComb.RotationGroup
