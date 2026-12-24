module

public import TopComb.GroupTheory.RotationGroup.ClosedSubgroups
public import TopComb.GroupTheory.RotationGroup.SymmetricGroupFour
public import TopComb.GroupTheory.RotationGroup.FixedDimensions

/-!
# Normalizers of the dihedral group of order four and of the polyhedral groups

* `normalizer_octahedral`, `normalizer_dihedralRotations_two`: the octahedral group is its own
  normalizer, and it is the normalizer of the dihedral group `D₂` of order four;
* `exists_conj_normalizer_tetrahedral`: the normalizer of the tetrahedral group is conjugate to the
  octahedral group;
* `exists_conj_of_commute`: two different commuting rotations of order two can be moved to the
  generators of `D₂`.
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped Pointwise

namespace TopComb.RotationGroup

variable {H : Subgroup SO3}

/-! ### Rotations of order two -/

lemma rotation_pi_mul_self : rotation π * rotation π = 1 := by
  rw [← rotation_add, ← rotation_zero, rotation_eq_iff]
  exact ⟨1, by rw [Int.cast_one]; ring⟩

lemma rotation_pi_ne_one : rotation π ≠ 1 := fun h => by
  have h1 := (rotation_eq_one_iff (m := 2) (by norm_num) 1).mp (by
    rw [← h]
    congr 1
    push_cast
    ring)
  norm_num at h1

lemma flip_ne_one : flip ≠ 1 := fun h => flip_notMem_axisRotations (h ▸ one_mem _)

/-- The only rotation of order two about the last coordinate axis is the rotation by `π`. -/
lemma eq_rotation_pi {A : SO3} (hA : A ∈ axisRotations) (h1 : A ≠ 1) (h2 : A * A = 1) :
    A = rotation π := by
  obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.mp hA
  rw [← rotation_add, ← rotation_zero, rotation_eq_iff] at h2
  obtain ⟨k, hk⟩ := h2
  have hθ : θ = k * π := by linarith
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · refine absurd ?_ h1
    rw [← rotation_zero, rotation_eq_iff]
    exact ⟨l, by rw [hθ]; push_cast; ring⟩
  · rw [rotation_eq_iff]
    exact ⟨l, by rw [hθ]; push_cast; ring⟩

lemma conj_mul_conj_self {A g : SO3} (h : A * A = 1) : g * A * g⁻¹ * (g * A * g⁻¹) = 1 := by
  have h1 : g * A * g⁻¹ * (g * A * g⁻¹) = g * (A * A) * g⁻¹ := by group
  rw [h1, h, mul_one, mul_inv_cancel]

/-- A rotation of order two is determined by its axis. -/
lemma eq_of_mul_self_of_fixed {A B : SO3} (hA1 : A ≠ 1) (hB1 : B ≠ 1) (hA2 : A * A = 1)
    (hB2 : B * B = 1) {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hA : A.1 *ᵥ v = v)
    (hB : B.1 *ᵥ v = v) : A = B := by
  obtain ⟨g, hg⟩ := exists_mulVec_eq_e₃ hv
  have key {C : SO3} (h1 : C ≠ 1) (h2 : C * C = 1) (h : C.1 *ᵥ v = v) :
      g * C * g⁻¹ = rotation π := by
    refine eq_rotation_pi ?_ (fun h => h1 (conj_eq_one_iff.mp h)) ?_
    · change (g * C * g⁻¹).1 *ᵥ e₃ = e₃
      rw [← hg]
      exact conj_mulVec h
    · exact conj_mul_conj_self h2
  exact mul_left_cancel (mul_right_cancel ((key hA1 hA2 hA).trans (key hB1 hB2 hB).symm))

lemma rotation_mul_flip_conj (θ η : ℝ) :
    rotation θ * (rotation η * flip) * (rotation θ)⁻¹ = rotation (2 * θ + η) * flip := by
  rw [← rotation_neg, mul_assoc, mul_assoc, flip_mul_rotation, neg_neg, ← mul_assoc, ← mul_assoc,
    ← rotation_add, ← rotation_add]
  congr 2
  ring

/-- Two different commuting rotations of order two can be moved to the rotation by `π` about the
last coordinate axis and to the half turn about the first coordinate axis. -/
theorem exists_conj_of_commute {A B : SO3} (hA1 : A ≠ 1) (hA2 : A * A = 1) (hB1 : B ≠ 1)
    (hB2 : B * B = 1) (hne : A ≠ B) (hAB : A * B = B * A) :
    ∃ g : SO3, g * A * g⁻¹ = rotation π ∧ g * B * g⁻¹ = flip := by
  obtain ⟨g, hg⟩ := exists_conj_rotation_pi hA1 hA2
  let C := g⁻¹ * B * g
  have hC1 : C ≠ 1 := fun h => hB1 (by
    have h1 : B = g * C * g⁻¹ := by simp only [C]; group
    rw [h1, h, mul_one, mul_inv_cancel])
  have hC2 : C * C = 1 := by
    have h1 : C * C = g⁻¹ * (B * B) * g := by simp only [C]; group
    rw [h1, hB2, mul_one, inv_mul_cancel]
  have hR : g⁻¹ * A * g = rotation π := by rw [hg]; group
  have hC3 : C ≠ rotation π := fun h => hne (by
    have h1 : B = g * C * g⁻¹ := by simp only [C]; group
    rw [h1, h, hg])
  have hC4 : C * rotation π * C⁻¹ = rotation π := by
    rw [← hR, mul_inv_eq_iff_eq_mul]
    have h1 : C * (g⁻¹ * A * g) = g⁻¹ * (B * A) * g := by simp only [C]; group
    have h2 : g⁻¹ * A * g * C = g⁻¹ * (A * B) * g := by simp only [C]; group
    rw [h1, h2, hAB]
  have hC5 : C ∈ axisSymmetries := mem_axisSymmetries_of_conj (rotation_mulVec_e₃ π)
    rotation_pi_ne_one (by rw [hC4]; exact rotation_mulVec_e₃ π)
  obtain ⟨θ, h | h⟩ := mem_axisSymmetries_iff.mp hC5
  · exact absurd (eq_rotation_pi (mem_axisRotations_iff.mpr ⟨θ, h⟩) hC1 hC2) hC3
  · refine ⟨rotation (-(θ / 2)) * g⁻¹, ?_, ?_⟩
    · have h1 : rotation (-(θ / 2)) * g⁻¹ * A * (rotation (-(θ / 2)) * g⁻¹)⁻¹ =
          rotation (-(θ / 2)) * (g⁻¹ * A * g) * (rotation (-(θ / 2)))⁻¹ := by group
      rw [h1, hR, ← rotation_neg, ← rotation_add, ← rotation_add]
      congr 1
      ring
    · have h1 : rotation (-(θ / 2)) * g⁻¹ * B * (rotation (-(θ / 2)) * g⁻¹)⁻¹ =
          rotation (-(θ / 2)) * C * (rotation (-(θ / 2)))⁻¹ := by simp only [C]; group
      rw [h1, h, rotation_mul_flip_conj]
      have h2 : 2 * -(θ / 2) + θ = 0 := by ring
      rw [h2, rotation_zero, one_mul]

/-! ### The dihedral group of order four -/

/-- The four elements of `D₂`. -/
lemma mem_dihedralRotations_two {A : SO3} : A ∈ dihedralRotations 2 ↔
    A = 1 ∨ A = rotation π ∨ A = flip ∨ A = rotation π * flip := by
  have h2 (k : ℤ) : rotation (k * (2 * π / (2 : ℕ))) = 1 ∨
      rotation (k * (2 * π / (2 : ℕ))) = rotation π := by
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · left
      rw [← rotation_zero, rotation_eq_iff]
      exact ⟨l, by push_cast; ring⟩
    · right
      rw [rotation_eq_iff]
      exact ⟨l, by push_cast; ring⟩
  constructor
  · intro h
    obtain ⟨k, rfl | rfl⟩ := mem_dihedralRotations.mp h
    · rcases h2 k with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases h2 k with h | h
      · exact Or.inr (Or.inr (Or.inl (by rw [h, one_mul])))
      · exact Or.inr (Or.inr (Or.inr (by rw [h])))
  · have h1 : rotation π ∈ dihedralRotations 2 := by
      have h := rotation_mem_dihedralRotations 2 1
      rwa [Int.cast_one, one_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero] at h
    rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact h1
    · exact flip_mem_dihedralRotations 2
    · exact mul_mem h1 (flip_mem_dihedralRotations 2)

lemma rotation_pi_mem_dihedralRotations_two : rotation π ∈ dihedralRotations 2 :=
  mem_dihedralRotations_two.mpr (Or.inr (Or.inl rfl))

/-- The square of an element of `D₂` is the identity. -/
lemma mul_self_of_mem_dihedralRotations_two {A : SO3} (hA : A ∈ dihedralRotations 2) :
    A * A = 1 := by
  rcases mem_dihedralRotations_two.mp hA with rfl | rfl | rfl | rfl
  · exact one_mul 1
  · exact rotation_pi_mul_self
  · exact flip_mul_self
  · rw [mul_assoc, ← mul_assoc flip, flip_mul_rotation, mul_assoc _ flip, flip_mul_self, mul_one,
      ← rotation_add, add_neg_cancel, rotation_zero]

lemma mem_octahedron_iff {v : Fin 3 → ℝ} : v ∈ octahedron ↔
    v = e₃ ∨ v = -e₃ ∨ v = ![1, 0, 0] ∨ v = ![-1, 0, 0] ∨ v = ![0, 1, 0] ∨ v = ![0, -1, 0] := by
  have key (l : ℤ) (i : ℕ) (t : ℝ) (ht : (i : ℝ) * (π / 2) = t) :
      cyl 1 0 (((4 * l + i : ℤ) : ℝ) * (2 * π / (4 : ℕ))) = ![cos t, sin t, 0] := by
    have h : ((4 * l + i : ℤ) : ℝ) * (2 * π / (4 : ℕ)) = t + l * (2 * π) := by
      rw [← ht]
      push_cast
      ring
    rw [h, cyl, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, one_mul, one_mul]
  have h0 (l : ℤ) := key l 0 0 (by norm_num)
  have h1 (l : ℤ) := key l 1 (π / 2) (by norm_num)
  have h2 (l : ℤ) := key l 2 π (by push_cast; ring)
  have h3 (l : ℤ) := key l 3 (π / 2 + π) (by push_cast; ring)
  rw [cos_zero, sin_zero] at h0
  rw [cos_pi_div_two, sin_pi_div_two] at h1
  rw [cos_pi, sin_pi] at h2
  rw [cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two, neg_zero] at h3
  constructor
  · rintro ((h | h) | ⟨k, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ?_)
      change cyl _ _ _ = _ ∨ cyl _ _ _ = _ ∨ cyl _ _ _ = _ ∨ cyl _ _ _ = _
      obtain ⟨l, rfl | rfl | rfl | rfl⟩ : ∃ l : ℤ, k = 4 * l + (0 : ℕ) ∨ k = 4 * l + (1 : ℕ) ∨
          k = 4 * l + (2 : ℕ) ∨ k = 4 * l + (3 : ℕ) := ⟨k / 4, by lia⟩
      · exact Or.inl (h0 l)
      · exact Or.inr (Or.inr (Or.inl (h1 l)))
      · exact Or.inr (Or.inl (h2 l))
      · exact Or.inr (Or.inr (Or.inr (h3 l)))
  · rintro (h | h | h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨_, (h0 0).trans h.symm⟩
    · exact Or.inr ⟨_, (h2 0).trans h.symm⟩
    · exact Or.inr ⟨_, (h1 0).trans h.symm⟩
    · exact Or.inr ⟨_, (h3 0).trans h.symm⟩

lemma rotation_pi_mulVec (v : Fin 3 → ℝ) : (rotation π).1 *ᵥ v = ![-v 0, -v 1, v 2] := by
  rw [rotation_mulVec, cos_pi, sin_pi]
  ext i
  fin_cases i <;> simp

lemma rotation_pi_mul_flip_mulVec (v : Fin 3 → ℝ) :
    (rotation π * flip).1 *ᵥ v = ![-v 0, v 1, -v 2] := by
  rw [mul_mulVec, flip_mulVec, rotation_pi_mulVec]
  ext i
  fin_cases i <;> simp

/-- The vertices of the regular octahedron are the unit vectors which are fixed by a nontrivial
element of `D₂`. -/
lemma mem_octahedron_iff_exists_fixed {v : Fin 3 → ℝ} : v ∈ octahedron ↔
    v ⬝ᵥ v = 1 ∧ ∃ A ∈ dihedralRotations 2, A ≠ 1 ∧ A.1 *ᵥ v = v := by
  have h2 : rotation π * flip ≠ 1 := fun h => by
    have h1 := congrArg (fun A : SO3 => A.1 *ᵥ e₃) h
    simp only [mul_mulVec, flip_mulVec_e₃, mulVec_neg, rotation_mulVec_e₃, one_mulVec] at h1
    exact e₃_ne_zero (self_eq_neg.mp h1.symm)
  have hR := rotation_pi_mem_dihedralRotations_two
  have hF := flip_mem_dihedralRotations 2
  rw [mem_octahedron_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨e₃_dotProduct_self, _, hR, rotation_pi_ne_one, rotation_mulVec_e₃ π⟩
    · exact ⟨by rw [neg_dotProduct_neg, e₃_dotProduct_self], _, hR, rotation_pi_ne_one,
        by rw [mulVec_neg, rotation_mulVec_e₃]⟩
    · exact ⟨by simp [dotProduct, Fin.sum_univ_three], _, hF, flip_ne_one, by
        rw [flip_mulVec]; simp⟩
    · exact ⟨by simp [dotProduct, Fin.sum_univ_three], _, hF, flip_ne_one, by
        rw [flip_mulVec]; simp⟩
    · exact ⟨by simp [dotProduct, Fin.sum_univ_three], _, mul_mem hR hF, h2, by
        rw [rotation_pi_mul_flip_mulVec]; simp⟩
    · exact ⟨by simp [dotProduct, Fin.sum_univ_three], _, mul_mem hR hF, h2, by
        rw [rotation_pi_mul_flip_mulVec]; simp⟩
  · rintro ⟨hv, A, hA, hA1, hAv⟩
    have hv' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hv
    have key {a b c : ℝ} (ha : v 0 = a) (hb : v 1 = b) (hc : v 2 = c) : v = ![a, b, c] := by
      ext i
      fin_cases i
      exacts [ha, hb, hc]
    rcases mem_dihedralRotations_two.mp hA with rfl | rfl | rfl | rfl
    · exact absurd rfl hA1
    · rw [rotation_pi_mulVec] at hAv
      have h0 : v 0 = 0 := self_eq_neg.mp (congrFun hAv 0).symm
      have h1 : v 1 = 0 := self_eq_neg.mp (congrFun hAv 1).symm
      rw [h0, h1, mul_zero, zero_add, zero_add, mul_self_eq_one_iff] at hv'
      rcases hv' with h | h
      · exact Or.inl (key h0 h1 h)
      · refine Or.inr (Or.inl ((key h0 h1 h).trans ?_))
        ext i
        fin_cases i <;> simp [e₃]
    · rw [flip_mulVec] at hAv
      have h0 : v 1 = 0 := self_eq_neg.mp (congrFun hAv 1).symm
      have h1 : v 2 = 0 := self_eq_neg.mp (congrFun hAv 2).symm
      rw [h0, h1, mul_zero, add_zero, add_zero, mul_self_eq_one_iff] at hv'
      rcases hv' with h | h
      · exact Or.inr (Or.inr (Or.inl (key h h0 h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (key h h0 h1))))
    · rw [rotation_pi_mul_flip_mulVec] at hAv
      have h0 : v 0 = 0 := self_eq_neg.mp (congrFun hAv 0).symm
      have h1 : v 2 = 0 := self_eq_neg.mp (congrFun hAv 2).symm
      rw [h0, h1, mul_zero, add_zero, zero_add, mul_self_eq_one_iff] at hv'
      rcases hv' with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key h0 h h1)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (key h0 h h1)))))

/-- **The normalizer of the dihedral group `D₂` of order four is the octahedral group.** -/
theorem normalizer_dihedralRotations_two :
    Subgroup.normalizer (dihedralRotations 2 : Set SO3) = octahedralRotations := by
  refine le_antisymm (fun g hg => ?_) (le_normalizer_of_conj_mem fun g hg A hA => ?_)
  · refine mem_setRotations_of_finite ?_ fun v hv => ?_
    · refine (Set.toFinite {e₃, -e₃, ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]}).subset ?_
      exact fun v hv => mem_octahedron_iff.mp hv
    · rw [mem_octahedron_iff_exists_fixed] at hv ⊢
      obtain ⟨h1, A, hA, hA1, hAv⟩ := hv
      exact ⟨by rw [dotProduct_mulVec_mulVec, h1], g * A * g⁻¹,
        (Subgroup.mem_normalizer_iff.mp hg A).mp hA, fun h => hA1 (conj_eq_one_iff.mp h),
        conj_mulVec hAv⟩
  · by_cases hA1 : A = 1
    · rw [hA1, mul_one, mul_inv_cancel]
      exact one_mem _
    have hA2 := mul_self_of_mem_dihedralRotations_two hA
    obtain ⟨v, hv, hAv⟩ := exists_unit_fixed A
    have hv' : v ∈ octahedron := mem_octahedron_iff_exists_fixed.mpr ⟨hv, A, hA, hA1, hAv⟩
    obtain ⟨h1, B, hB, hB1, hBv⟩ := mem_octahedron_iff_exists_fixed.mp ((hg v).mpr hv')
    have h2 : g * A * g⁻¹ = B :=
      eq_of_mul_self_of_fixed (fun h => hA1 (conj_eq_one_iff.mp h)) hB1
        (conj_mul_conj_self hA2) (mul_self_of_mem_dihedralRotations_two hB) h1 (conj_mulVec hAv) hBv
    rw [h2]
    exact hB

/-! ### Normalizers of the polyhedral groups -/

lemma normalizer_conj_smul (g : SO3) (H : Subgroup SO3) :
    Subgroup.normalizer ((MulAut.conj g • H : Subgroup SO3) : Set SO3) =
      MulAut.conj g • Subgroup.normalizer (H : Set SO3) :=
  (Subgroup.map_equiv_normalizer_eq H (MulAut.conj g)).symm

/-- The normalizer of a finite rotation group in which not all squares commute has order `12`, `24`
or `60`, and this order is a multiple of the order of the group. -/
lemma card_normalizer_cases [Finite H] (hH : ¬ SquaresCommute H) :
    Nat.card H ∣ Nat.card (Subgroup.normalizer (H : Set SO3)) ∧
      ¬ SquaresCommute (Subgroup.normalizer (H : Set SO3)) ∧
      (Nat.card (Subgroup.normalizer (H : Set SO3)) = 12 ∨
        Nat.card (Subgroup.normalizer (H : Set SO3)) = 24 ∨
        Nat.card (Subgroup.normalizer (H : Set SO3)) = 60) := by
  have hle : H ≤ Subgroup.normalizer (H : Set SO3) := Subgroup.le_normalizer
  have h1 : ¬ SquaresCommute (Subgroup.normalizer (H : Set SO3)) := fun h => hH (h.mono hle)
  have := finite_normalizer hH
  exact ⟨Subgroup.card_dvd_of_le hle, h1, (polyhedral_cases h1).imp And.left
    (Or.imp And.left And.left)⟩

lemma normalizer_eq_self_of_card [Finite H] (hH : ¬ SquaresCommute H)
    (hc : Nat.card H = 24 ∨ Nat.card H = 60) : Subgroup.normalizer (H : Set SO3) = H := by
  obtain ⟨h1, h2, h3⟩ := card_normalizer_cases hH
  have := finite_normalizer hH
  refine (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer ?_).symm
  rcases hc with hc | hc <;> rw [hc] at h1 ⊢ <;> rcases h3 with h | h | h <;> rw [h] at h1 ⊢ <;>
    norm_num at h1

/-- **The octahedral group is its own normalizer.** -/
theorem normalizer_octahedral :
    Subgroup.normalizer (octahedralRotations : Set SO3) = octahedralRotations :=
  normalizer_eq_self_of_card not_squaresCommute_octahedral (Or.inl card_octahedralRotations)

/-- **The normalizer of the tetrahedral group is conjugate to the octahedral group**: some conjugate
of the tetrahedral group is contained in the octahedral group, and the octahedral group is the
normalizer of this conjugate. -/
theorem exists_conj_normalizer_tetrahedral :
    ∃ g : SO3, MulAut.conj g • tetrahedralRotations ≤ octahedralRotations ∧
      Subgroup.normalizer ((MulAut.conj g • tetrahedralRotations : Subgroup SO3) : Set SO3) =
        octahedralRotations := by
  obtain ⟨g, hg⟩ := exists_conj_tetrahedral_le
  refine ⟨g, hg, ?_⟩
  let K : Subgroup SO3 := MulAut.conj g • tetrahedralRotations
  have hK : Finite K := finite_conj g
  have hKs : ¬ SquaresCommute K := fun h =>
    not_squaresCommute_tetrahedral ((squaresCommute_conj_iff (g := g)).mp h)
  have hKc : Nat.card K = 12 := (card_conj_smul g _).trans card_tetrahedralRotations
  have hn : (K.subgroupOf octahedralRotations).Normal := by
    refine Subgroup.normal_of_index_eq_two ?_
    have h1 := Subgroup.card_mul_index (K.subgroupOf octahedralRotations)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hg).toEquiv, hKc,
      card_octahedralRotations] at h1
    lia
  have hle : octahedralRotations ≤ Subgroup.normalizer (K : Set SO3) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hg).mp hn
  have := finite_normalizer hKs
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  have h1 := Subgroup.card_dvd_of_le hle
  rw [card_octahedralRotations] at h1 ⊢
  rcases (card_normalizer_cases hKs).2.2 with h | h | h <;> rw [h] at h1 ⊢ <;> norm_num at h1

/-- The normalizer of the tetrahedral group is isomorphic to `S(4)`. -/
theorem nonempty_normalizer_tetrahedral_mulEquiv :
    Nonempty (Subgroup.normalizer (tetrahedralRotations : Set SO3) ≃* Equiv.Perm (Fin 4)) := by
  obtain ⟨g, -, hg⟩ := exists_conj_normalizer_tetrahedral
  rw [normalizer_conj_smul] at hg
  obtain ⟨e⟩ := nonempty_octahedral_mulEquiv
  rw [← hg] at e
  exact ⟨(Subgroup.equivSMul (MulAut.conj g) _).trans e⟩

end TopComb.RotationGroup
