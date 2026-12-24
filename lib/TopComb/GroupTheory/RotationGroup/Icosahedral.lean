module

public import TopComb.GroupTheory.RotationGroup.KleinFour
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The icosahedral group

Let `φ` be the golden ratio. The twelve vectors `±(0, φ, 1)`, `±(0, φ, -1)`, `±(1, 0, φ)`,
`±(-1, 0, φ)`, `±(φ, 1, 0)`, `±(φ, -1, 0)` are the vertices of a regular icosahedron. The group of
rotations which preserve them contains a rotation of order five and two rotations whose squares do
not commute. By the classification of the finite rotation groups it is conjugate to the icosahedral
group.

* `card_icosahedralRotations`: the icosahedral group has order `60`;
* `normalizer_icosahedral`: it is its own normalizer;
* `exists_conj_tetrahedral_le_icosahedral`: it contains a conjugate of the tetrahedral group;
* `nonempty_icosahedral_mulEquiv`: it is isomorphic to the alternating group `A(5)`.
-/

@[expose] public section

noncomputable section

open Matrix Real Set Equiv
open scoped Pointwise goldenRatio

namespace TopComb.RotationGroup

/-! ### The vertices of a regular icosahedron -/

/-- Six vertices of a regular icosahedron; the other vertices are their opposites. -/
def goldenVector : Fin 6 → Fin 3 → ℝ :=
  ![![0, φ, 1], ![0, φ, -1], ![1, 0, φ], ![-1, 0, φ], ![φ, 1, 0], ![φ, -1, 0]]

/-- The twelve vertices of a regular icosahedron. -/
def goldenVertices : Set (Fin 3 → ℝ) := {v | ∃ i, v = goldenVector i ∨ v = -goldenVector i}

lemma finite_goldenVertices : goldenVertices.Finite := by
  refine ((Set.finite_range goldenVector).union
    (Set.finite_range fun i => -goldenVector i)).subset ?_
  rintro v ⟨i, rfl | rfl⟩
  exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]

lemma mem_setRotations_goldenVertices {A : SO3}
    (h : ∀ i, A.1 *ᵥ goldenVector i ∈ goldenVertices) : A ∈ setRotations goldenVertices := by
  refine mem_setRotations_of_finite finite_goldenVertices ?_
  rintro v ⟨i, rfl | rfl⟩
  · exact h i
  · obtain ⟨j, hj | hj⟩ := h i
    · exact ⟨j, Or.inr (by rw [mulVec_neg, hj])⟩
    · exact ⟨j, Or.inl (by rw [mulVec_neg, hj, neg_neg])⟩

/-- The rotation which permutes the coordinates cyclically. -/
def cyclicPermutation : SO3 :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [det_fin_three]
      simp⟩

lemma cyclicPermutation_mulVec (v : Fin 3 → ℝ) :
    cyclicPermutation.1 *ᵥ v = ![v 2, v 0, v 1] := by
  ext i
  fin_cases i <;> simp [cyclicPermutation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma cyclicPermutation_pow_three : cyclicPermutation ^ 3 = 1 := by
  refine ext_mulVec fun v => ?_
  rw [pow_succ, pow_two, mul_mulVec, mul_mulVec, cyclicPermutation_mulVec,
    cyclicPermutation_mulVec, cyclicPermutation_mulVec, one_mulVec]
  ext i
  fin_cases i <;> simp

lemma cyclicPermutation_ne_one : cyclicPermutation ≠ 1 := fun h => by
  have h1 := cyclicPermutation_mulVec ![1, 0, 0]
  rw [h, one_mulVec] at h1
  have h2 := congrFun h1 0
  simp at h2

/-- The rotation by `2π/5` about the axis through `(1, 0, φ)`. -/
def goldenRotation : SO3 :=
  ⟨!![1 / 2, -φ / 2, (φ - 1) / 2; φ / 2, (φ - 1) / 2, -(1 / 2); (φ - 1) / 2, 1 / 2, φ / 2], by
    have h := goldenRatio_sq
    generalize φ = t at h ⊢
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
    · rw [det_fin_three]
      simp
      nlinarith⟩

lemma goldenRotation_mulVec (v : Fin 3 → ℝ) : goldenRotation.1 *ᵥ v =
    ![(v 0 - φ * v 1 + (φ - 1) * v 2) / 2, (φ * v 0 + (φ - 1) * v 1 - v 2) / 2,
      ((φ - 1) * v 0 + v 1 + φ * v 2) / 2] := by
  ext i
  fin_cases i <;> simp [goldenRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma vec_eq {a b c a' b' c' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    ![a, b, c] = ![a', b', c'] := by rw [h1, h2, h3]

private lemma neg_vec (a b c : ℝ) : -![a, b, c] = ![-a, -b, -c] := by
  ext i
  fin_cases i <;> rfl

lemma goldenRotation_mulVec_goldenVector :
    goldenRotation.1 *ᵥ goldenVector 0 = goldenVector 3 ∧
      goldenRotation.1 *ᵥ goldenVector 1 = -goldenVector 5 ∧
      goldenRotation.1 *ᵥ goldenVector 2 = goldenVector 2 ∧
      goldenRotation.1 *ᵥ goldenVector 3 = -goldenVector 1 ∧
      goldenRotation.1 *ᵥ goldenVector 4 = goldenVector 0 ∧
      goldenRotation.1 *ᵥ goldenVector 5 = goldenVector 4 := by
  have h := goldenRatio_sq
  simp only [goldenRotation_mulVec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact vec_eq (by
      change (0 - φ * φ + (φ - 1) * 1) / 2 = -1
      linear_combination -(1 / 2) * h) (by
      change (φ * 0 + (φ - 1) * φ - 1) / 2 = 0
      linear_combination (1 / 2) * h) (by
      change ((φ - 1) * 0 + φ + φ * 1) / 2 = φ
      ring)
  · exact (vec_eq (by
      change (0 - φ * φ + (φ - 1) * (-1)) / 2 = -φ
      linear_combination -(1 / 2) * h) (by
      change (φ * 0 + (φ - 1) * φ - (-1)) / 2 = - -1
      linear_combination (1 / 2) * h) (by
      change ((φ - 1) * 0 + φ + φ * (-1)) / 2 = -0
      ring)).trans
      (neg_vec φ (-1) 0).symm
  · exact vec_eq (by
      change (1 - φ * 0 + (φ - 1) * φ) / 2 = 1
      linear_combination (1 / 2) * h) (by
      change (φ * 1 + (φ - 1) * 0 - φ) / 2 = 0
      ring) (by
      change ((φ - 1) * 1 + 0 + φ * φ) / 2 = φ
      linear_combination (1 / 2) * h)
  · exact (vec_eq (by
      change ((-1) - φ * 0 + (φ - 1) * φ) / 2 = -0
      linear_combination (1 / 2) * h) (by
      change (φ * (-1) + (φ - 1) * 0 - φ) / 2 = -φ
      ring) (by
      change ((φ - 1) * (-1) + 0 + φ * φ) / 2 = - -1
      linear_combination (1 / 2) * h)).trans
      (neg_vec 0 φ (-1)).symm
  · exact vec_eq (by
      change (φ - φ * 1 + (φ - 1) * 0) / 2 = 0
      ring) (by
      change (φ * φ + (φ - 1) * 1 - 0) / 2 = φ
      linear_combination (1 / 2) * h) (by
      change ((φ - 1) * φ + 1 + φ * 0) / 2 = 1
      linear_combination (1 / 2) * h)
  · exact vec_eq (by
      change (φ - φ * (-1) + (φ - 1) * 0) / 2 = φ
      ring) (by
      change (φ * φ + (φ - 1) * (-1) - 0) / 2 = 1
      linear_combination (1 / 2) * h) (by
      change ((φ - 1) * φ + (-1) + φ * 0) / 2 = 0
      linear_combination (1 / 2) * h)

lemma goldenRotation_mem : goldenRotation ∈ setRotations goldenVertices := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := goldenRotation_mulVec_goldenVector
  refine mem_setRotations_goldenVertices fun i => ?_
  fin_cases i
  · exact ⟨3, Or.inl h0⟩
  · exact ⟨5, Or.inr h1⟩
  · exact ⟨2, Or.inl h2⟩
  · exact ⟨1, Or.inr h3⟩
  · exact ⟨0, Or.inl h4⟩
  · exact ⟨4, Or.inl h5⟩

lemma cyclicPermutation_mem : cyclicPermutation ∈ setRotations goldenVertices := by
  refine mem_setRotations_goldenVertices fun i => ?_
  rw [cyclicPermutation_mulVec]
  fin_cases i
  exacts [⟨2, Or.inl rfl⟩, ⟨3, Or.inl rfl⟩, ⟨4, Or.inl rfl⟩, ⟨5, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩,
    ⟨1, Or.inl rfl⟩]

lemma rotation_pi_mem : rotation π ∈ setRotations goldenVertices := by
  refine mem_setRotations_goldenVertices fun i => ?_
  rw [rotation_pi_mulVec]
  fin_cases i
  · exact ⟨1, Or.inr ((vec_eq rfl rfl (neg_neg 1).symm).trans (neg_vec 0 φ (-1)).symm)⟩
  · exact ⟨0, Or.inr ((vec_eq rfl rfl rfl).trans (neg_vec 0 φ 1).symm)⟩
  · exact ⟨3, Or.inl (vec_eq rfl neg_zero rfl)⟩
  · exact ⟨2, Or.inl (vec_eq (neg_neg 1) neg_zero rfl)⟩
  · exact ⟨4, Or.inr ((vec_eq rfl rfl neg_zero.symm).trans (neg_vec φ 1 0).symm)⟩
  · exact ⟨5, Or.inr ((vec_eq rfl rfl neg_zero.symm).trans (neg_vec φ (-1) 0).symm)⟩

lemma goldenVector_cross_ne_zero : goldenVector 0 ⨯₃ goldenVector 2 ≠ 0 := fun h => by
  have h1 := congrFun h 1
  simp [goldenVector, cross_apply] at h1

lemma goldenRotation_pow_five : goldenRotation ^ 5 = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := goldenRotation_mulVec_goldenVector
  have key (v : Fin 3 → ℝ) : (goldenRotation ^ 5).1 *ᵥ v = goldenRotation.1 *ᵥ goldenRotation.1 *ᵥ
      goldenRotation.1 *ᵥ goldenRotation.1 *ᵥ goldenRotation.1 *ᵥ v := by
    simp only [pow_succ, pow_zero, one_mul, mul_mulVec]
  refine eq_one_of_fixed ?_ ?_ goldenVector_cross_ne_zero
  · rw [key, h0, h3, mulVec_neg, h1, neg_neg, h5, h4]
  · rw [key, h2, h2, h2, h2, h2]

lemma goldenRotation_ne_one : goldenRotation ≠ 1 := fun h => by
  have h0 := goldenRotation_mulVec_goldenVector.1
  rw [h, one_mulVec] at h0
  have h1 := congrFun h0 0
  simp [goldenVector] at h1

instance finite_setRotations_goldenVertices : Finite (setRotations goldenVertices) :=
  (card_setRotations_le finite_goldenVertices ⟨0, Or.inl rfl⟩ ⟨2, Or.inl rfl⟩
    goldenVector_cross_ne_zero).1

/-- The squares of the cyclic permutation `c` of the coordinates and of `R c`, for the rotation `R`
by `π` about the last coordinate axis, do not commute. -/
lemma not_squaresCommute_of_cyclicPermutation {K : Subgroup SO3} (h1 : cyclicPermutation ∈ K)
    (h2 : rotation π ∈ K) : ¬ SquaresCommute K := fun h => by
  have h3 := congrArg (fun A : K => A.1.1 *ᵥ e₃)
    (h ⟨_, h1⟩ ⟨_, mul_mem h2 h1⟩).eq
  change (cyclicPermutation * cyclicPermutation * (rotation π * cyclicPermutation *
    (rotation π * cyclicPermutation))).1 *ᵥ e₃ = (rotation π * cyclicPermutation *
    (rotation π * cyclicPermutation) * (cyclicPermutation * cyclicPermutation)).1 *ᵥ e₃ at h3
  simp only [mul_mulVec, cyclicPermutation_mulVec, rotation_pi_mulVec] at h3
  have h4 := congrFun h3 0
  simp [e₃] at h4
  norm_num at h4

lemma not_squaresCommute_goldenVertices : ¬ SquaresCommute (setRotations goldenVertices) :=
  not_squaresCommute_of_cyclicPermutation cyclicPermutation_mem rotation_pi_mem

/-- The group of rotations which preserve the twelve vectors has order `60`. -/
theorem card_setRotations_goldenVertices : Nat.card (setRotations goldenVertices) = 60 := by
  have h5 : 5 ∣ Nat.card (setRotations goldenVertices) := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h := Subgroup.orderOf_dvd_natCard _ goldenRotation_mem
    rwa [orderOf_eq_prime goldenRotation_pow_five goldenRotation_ne_one] at h
  rcases polyhedral_cases not_squaresCommute_goldenVertices with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at h5
    norm_num at h5
  · rw [h] at h5
    norm_num at h5
  · exact h

/-- The group of rotations which preserve the twelve vectors is conjugate to the icosahedral
group. -/
theorem exists_conj_goldenVertices :
    ∃ g : SO3, MulAut.conj g • setRotations goldenVertices = icosahedralRotations := by
  have h := card_setRotations_goldenVertices
  rcases polyhedral_cases not_squaresCommute_goldenVertices with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · rw [h] at h1
    norm_num at h1
  · rw [h] at h1
    norm_num at h1
  · exact h1

/-- The icosahedral group has order `60`. -/
theorem card_icosahedralRotations : Nat.card icosahedralRotations = 60 := by
  obtain ⟨g, hg⟩ := exists_conj_goldenVertices
  rw [← hg, card_conj_smul, card_setRotations_goldenVertices]

instance finite_icosahedralRotations : Finite icosahedralRotations :=
  finite_of_natCard_eq (by norm_num) card_icosahedralRotations

lemma not_squaresCommute_icosahedral : ¬ SquaresCommute icosahedralRotations := by
  obtain ⟨g, hg⟩ := exists_conj_goldenVertices
  rw [← hg, squaresCommute_conj_iff]
  exact not_squaresCommute_goldenVertices

/-- **The icosahedral group is its own normalizer.** -/
theorem normalizer_icosahedral :
    Subgroup.normalizer (icosahedralRotations : Set SO3) = icosahedralRotations :=
  normalizer_eq_self_of_card not_squaresCommute_icosahedral (Or.inr card_icosahedralRotations)

/-! ### Subgroups of the icosahedral group -/

lemma cyclicPermutation_mem_octahedral : cyclicPermutation ∈ octahedralRotations := by
  refine mem_setRotations_of_finite ?_ fun v hv => ?_
  · exact (Set.toFinite {e₃, -e₃, ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]}).subset
      fun v hv => mem_octahedron_iff.mp hv
  · rw [mem_octahedron_iff] at hv ⊢
    rw [cyclicPermutation_mulVec]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (vec_eq rfl neg_zero neg_zero))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((neg_vec 0 0 1).trans (vec_eq neg_zero neg_zero rfl)).symm)

lemma dihedralRotations_two_le_goldenVertices :
    dihedralRotations 2 ≤ setRotations goldenVertices := by
  have h1 : cyclicPermutation * rotation π * cyclicPermutation⁻¹ = flip := by
    rw [mul_inv_eq_iff_eq_mul]
    refine ext_mulVec fun v => ?_
    rw [mul_mulVec, mul_mulVec, cyclicPermutation_mulVec, rotation_pi_mulVec, flip_mulVec,
      cyclicPermutation_mulVec]
    rfl
  have h2 : flip ∈ setRotations goldenVertices := by
    rw [← h1]
    exact mul_mem (mul_mem cyclicPermutation_mem rotation_pi_mem) (inv_mem cyclicPermutation_mem)
  intro A hA
  rcases mem_dihedralRotations_two.mp hA with rfl | rfl | rfl | rfl
  exacts [one_mem _, rotation_pi_mem, h2, mul_mem rotation_pi_mem h2]

lemma dihedralRotations_two_le_octahedral : dihedralRotations 2 ≤ octahedralRotations := by
  rw [← normalizer_dihedralRotations_two]
  exact Subgroup.le_normalizer

/-- The rotations which preserve the twelve vectors and the coordinate axes form a group of order
`12` in which not all squares commute. -/
lemma card_goldenVertices_inf_octahedral :
    Nat.card (setRotations goldenVertices ⊓ octahedralRotations : Subgroup SO3) = 12 := by
  let K : Subgroup SO3 := setRotations goldenVertices ⊓ octahedralRotations
  have h1 : Nat.card K ∣ 60 := by
    rw [← card_setRotations_goldenVertices]
    exact Subgroup.card_dvd_of_le inf_le_left
  have h2 : Nat.card K ∣ 24 := by
    rw [← card_octahedralRotations]
    exact Subgroup.card_dvd_of_le inf_le_right
  have h3 : 3 ∣ Nat.card K := by
    have h := Subgroup.orderOf_dvd_natCard K
      ⟨cyclicPermutation_mem, cyclicPermutation_mem_octahedral⟩
    rwa [orderOf_eq_prime cyclicPermutation_pow_three cyclicPermutation_ne_one] at h
  have h4 : 4 ∣ Nat.card K := by
    have h : Nat.card (dihedralRotations 2) = 4 := card_dihedralRotations two_pos
    rw [← h]
    exact Subgroup.card_dvd_of_le
      (le_inf dihedralRotations_two_le_goldenVertices dihedralRotations_two_le_octahedral)
  have h5 : Nat.card K ∣ 12 := (Nat.dvd_gcd h1 h2).trans (by norm_num)
  exact Nat.dvd_antisymm h5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h4)

/-- The icosahedral group contains a conjugate of the tetrahedral group. -/
theorem exists_conj_tetrahedral_le_icosahedral :
    ∃ g : SO3, MulAut.conj g • tetrahedralRotations ≤ icosahedralRotations := by
  obtain ⟨g, hg⟩ := exists_conj_goldenVertices
  let K : Subgroup SO3 := setRotations goldenVertices ⊓ octahedralRotations
  have hK : Nat.card K = 12 := card_goldenVertices_inf_octahedral
  have hfin := finite_of_natCard_eq (by norm_num) hK
  have hKs : ¬ SquaresCommute K := not_squaresCommute_of_cyclicPermutation
    ⟨cyclicPermutation_mem, cyclicPermutation_mem_octahedral⟩
    ⟨rotation_pi_mem, dihedralRotations_two_le_octahedral rotation_pi_mem_dihedralRotations_two⟩
  obtain ⟨g', hg'⟩ := exists_conj_eq_of_not_squaresCommute not_squaresCommute_tetrahedral hKs
    (card_tetrahedralRotations.trans hK.symm)
  refine ⟨g * g', ?_⟩
  rw [← conj_smul_conj_smul, hg', ← hg, Subgroup.pointwise_smul_le_pointwise_smul_iff]
  exact inf_le_left

/-- A nontrivial finite subgroup of `SO(3)` which is normalized by a group of order `60` in which
not all squares commute has more than `12` elements. -/
lemma card_gt_of_le_normalizer {H N : Subgroup SO3} [Finite N]
    (hH : ¬ SquaresCommute H) (hc : Nat.card H = 60) (hN : N ≠ ⊥)
    (h : H ≤ Subgroup.normalizer (N : Set SO3)) : 12 < Nat.card N := by
  by_contra hle
  have key {g : SO3} {L : Subgroup SO3} (hL : MulAut.conj g • N = L)
      (hL' : Subgroup.normalizer (L : Set SO3) ≤ axisSymmetries) : False := by
    refine hH ((squaresCommute_conj_iff (g := g)).mp (squaresCommute_axisSymmetries.mono ?_))
    refine le_trans ?_ hL'
    rw [← hL, normalizer_conj_smul]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h
  rcases finite_cases N with ⟨n, hn, g, hg⟩ | ⟨n, hn, g, hg⟩ | ⟨h1, g, hg⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rcases (by lia : n = 1 ∨ 2 ≤ n) with rfl | hn
    · have h1 := card_conj_smul g N
      rw [hg, card_cyclicRotations one_pos] at h1
      exact hN (Subgroup.card_eq_one.mp h1.symm)
    · exact key hg (normalizer_cyclicRotations hn).le
  · rcases (by lia : n = 2 ∨ 3 ≤ n) with rfl | hn
    · have h1 : Nat.card H ∣ 24 := by
        rw [← card_octahedralRotations, ← normalizer_dihedralRotations_two, ← hg,
          normalizer_conj_smul, card_conj_smul]
        exact Subgroup.card_dvd_of_le h
      rw [hc] at h1
      norm_num at h1
    · exact key hg ((normalizer_dihedralRotations hn).le.trans
        (dihedralRotations_le_axisSymmetries _))
  · obtain ⟨g', -, hg'⟩ := exists_conj_normalizer_tetrahedral
    have h1 : Nat.card H ∣ 24 := by
      rw [← card_octahedralRotations, ← hg', ← hg, normalizer_conj_smul, card_conj_smul,
        normalizer_conj_smul, card_conj_smul]
      exact Subgroup.card_dvd_of_le h
    rw [hc] at h1
    norm_num at h1
  · lia
  · lia

/-- A subgroup normalizes the images of its normal subgroups. -/
lemma le_normalizer_map_subtype {G : Type*} [Group G] {H : Subgroup G} (N : Subgroup H)
    (hN : N.Normal) : H ≤ Subgroup.normalizer ((N.map H.subtype : Subgroup G) : Set G) :=
  (le_of_eq H.range_subtype.symm).trans (MonoidHom.range_eq_map H.subtype ▸
    (Subgroup.map_mono (le_of_eq N.normalizer_eq_top.symm)).trans
      (Subgroup.le_normalizer_map H.subtype))

/-- In a rotation group of order `60` in which not all squares commute, every nontrivial normal
subgroup has more than `12` elements. -/
lemma card_gt_of_normal {H : Subgroup SO3} [Finite H] (hH : ¬ SquaresCommute H)
    (hc : Nat.card H = 60) (N : Subgroup H) (hN : N.Normal) (hne : N ≠ ⊥) : 12 < Nat.card N := by
  have h1 : Nat.card (N.map H.subtype) = Nat.card N :=
    Nat.card_congr (N.equivMapOfInjective _ H.subtype_injective).symm.toEquiv
  have hNf : Finite (N.map H.subtype) :=
    Nat.finite_of_card_ne_zero (by rw [h1]; exact Nat.card_pos.ne')
  rw [← h1]
  exact card_gt_of_le_normalizer hH hc
    (fun h => hne ((Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).mp h))
    (le_normalizer_map_subtype N hN)

/-- A group of order `60` with a subgroup of order `12`, in which every nontrivial normal subgroup
has more than `12` elements, is isomorphic to `A(5)`. -/
theorem nonempty_mulEquiv_alternatingGroup_five {I : Type*} [Group I] (hI : Nat.card I = 60)
    {S : Subgroup I} (hS : Nat.card S = 12)
    (h : ∀ N : Subgroup I, N.Normal → N ≠ ⊥ → 12 < Nat.card N) :
    Nonempty (I ≃* alternatingGroup (Fin 5)) := by
  have hfI : Finite I := Nat.finite_of_card_ne_zero (by rw [hI]; norm_num)
  have hSi : Nat.card (I ⧸ S) = 5 := by
    have h1 := Subgroup.card_mul_index S
    rw [hS, hI] at h1
    change S.index = 5
    lia
  let f : I →* Perm (I ⧸ S) := MulAction.toPermHom I (I ⧸ S)
  have hf : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker]
    by_contra hne
    have h1 := h _ S.normalCore_normal hne
    have h2 := Subgroup.card_le_of_le (Subgroup.normalCore_le S)
    lia
  classical
  have := Fintype.ofFinite (I ⧸ S)
  have hidx : f.range.index = 2 := by
    have h1 := Subgroup.card_mul_index f.range
    rw [Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv, hI, Nat.card_perm, hSi] at h1
    have h2 : Nat.factorial 5 = 120 := rfl
    lia
  have hr : f.range = alternatingGroup (I ⧸ S) := Perm.eq_alternatingGroup_of_index_eq_two hidx
  let e : I ⧸ S ≃ Fin 5 := Finite.equivFinOfCardEq hSi
  exact ⟨((MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hr)).trans e.altCongrHom⟩

/-- **The icosahedral group is isomorphic to the alternating group `A(5)`.** -/
theorem nonempty_icosahedral_mulEquiv :
    Nonempty (icosahedralRotations ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨g, hg⟩ := exists_conj_tetrahedral_le_icosahedral
  refine nonempty_mulEquiv_alternatingGroup_five card_icosahedralRotations
    (S := (MulAut.conj g • tetrahedralRotations).subgroupOf icosahedralRotations) ?_
    (card_gt_of_normal not_squaresCommute_icosahedral card_icosahedralRotations)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hg).toEquiv, card_conj_smul,
    card_tetrahedralRotations]

end TopComb.RotationGroup
