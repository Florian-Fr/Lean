module

public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Subgroups of the rotation group of three-dimensional space

We consider the group `SO(3)` of orthogonal real `3 × 3`-matrices of determinant one.

* `eq_one_of_fixed`, `exists_smul_of_fixed`: a rotation different from the identity has a
  one-dimensional space of fixed vectors.
* `rotation θ`, `flip`: the rotation by `θ` about the last coordinate axis and the half turn about
  the first coordinate axis.
* `axisRotations`, `axisSymmetries`: the subgroups `SO(2)` and `O(2)` of `SO(3)`, which consist of
  the rotations which fix the last basis vector, respectively which preserve the line spanned by it.
* `cyclicRotations n`, `dihedralRotations n`: the cyclic group of order `n` and the dihedral group
  of order `2n`.
* `setRotations S`: the rotations which preserve a set `S` of vectors.
-/

@[expose] public section

noncomputable section

open Matrix Real

namespace TopComb.RotationGroup

/-- The group `SO(3)` of rotations of three-dimensional Euclidean space. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

lemma ext_mulVec {A B : SO3} (h : ∀ v, A.1 *ᵥ v = B.1 *ᵥ v) : A = B :=
  Subtype.ext (Matrix.ext_of_mulVec_single fun _ => h _)

lemma mul_mulVec (A B : SO3) (v : Fin 3 → ℝ) : (A * B).1 *ᵥ v = A.1 *ᵥ (B.1 *ᵥ v) := by
  rw [mulVec_mulVec]
  rfl

lemma one_mulVec (v : Fin 3 → ℝ) : (1 : SO3).1 *ᵥ v = v := Matrix.one_mulVec v

lemma inv_mulVec_eq_iff {A : SO3} {v w : Fin 3 → ℝ} : A⁻¹.1 *ᵥ v = w ↔ v = A.1 *ᵥ w := by
  constructor
  · rintro rfl
    rw [← mul_mulVec, mul_inv_cancel, one_mulVec]
  · rintro rfl
    rw [← mul_mulVec, inv_mul_cancel, one_mulVec]

lemma transpose_mul_self (A : SO3) : A.1ᵀ * A.1 = 1 :=
  (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp A.2).1

lemma dotProduct_mulVec_mulVec (A : SO3) (v w : Fin 3 → ℝ) :
    (A.1 *ᵥ v) ⬝ᵥ (A.1 *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_mul_self, Matrix.one_mulVec]

lemma mulVec_cross (A : SO3) (v w : Fin 3 → ℝ) :
    (A.1 *ᵥ v) ⨯₃ (A.1 *ᵥ w) = A.1 *ᵥ (v ⨯₃ w) :=
  Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup A.2 v w

/-- A rotation which fixes two vectors with nonzero cross product is the identity. -/
theorem eq_one_of_fixed {A : SO3} {v w : Fin 3 → ℝ} (hv : A.1 *ᵥ v = v) (hw : A.1 *ᵥ w = w)
    (h : v ⨯₃ w ≠ 0) : A = 1 := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![v, w, v ⨯₃ w])ᵀ
  have hdet : P.det = (v ⨯₃ w) ⬝ᵥ (v ⨯₃ w) := by
    rw [det_transpose, det_fin_three]
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  have hne : IsUnit P.det := by
    rw [hdet, isUnit_iff_ne_zero]
    exact fun h0 => h (dotProduct_self_eq_zero.mp h0)
  have hAP : A.1 * P = P := by
    refine Matrix.ext_col fun j => ?_
    change A.1 *ᵥ (Matrix.of ![v, w, v ⨯₃ w] j) = Matrix.of ![v, w, v ⨯₃ w] j
    fin_cases j
    · exact hv
    · exact hw
    · change A.1 *ᵥ (v ⨯₃ w) = v ⨯₃ w
      rw [← mulVec_cross, hv, hw]
  refine Subtype.ext ?_
  have := congrArg (· * P⁻¹) hAP
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hne] using this

/-- Vectors with zero cross product are proportional. -/
lemma exists_smul_of_cross_eq_zero {v w : Fin 3 → ℝ} (hv : v ≠ 0) (h : v ⨯₃ w = 0) :
    ∃ c : ℝ, w = c • v := by
  have h0 : v ⬝ᵥ v ≠ 0 := fun h0 => hv (dotProduct_self_eq_zero.mp h0)
  refine ⟨(v ⬝ᵥ w) / (v ⬝ᵥ v), ?_⟩
  have h1 := congrFun h 0
  have h2 := congrFun h 1
  have h3 := congrFun h 2
  simp only [cross_apply, Matrix.cons_val, Pi.zero_apply] at h1 h2 h3
  ext i
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h0]
  simp only [dotProduct, Fin.sum_univ_three]
  fin_cases i
  · change w 0 * _ = _ * v 0
    linear_combination v 2 * h2 - v 1 * h3
  · change w 1 * _ = _ * v 1
    linear_combination v 0 * h3 - v 2 * h1
  · change w 2 * _ = _ * v 2
    linear_combination v 1 * h1 - v 0 * h2

/-- The vectors fixed by a rotation different from the identity are proportional. -/
theorem exists_smul_of_fixed {A : SO3} (hA : A ≠ 1) {v w : Fin 3 → ℝ} (hv0 : v ≠ 0)
    (hv : A.1 *ᵥ v = v) (hw : A.1 *ᵥ w = w) : ∃ c : ℝ, w = c • v :=
  exists_smul_of_cross_eq_zero hv0 (by_contra fun h => hA (eq_one_of_fixed hv hw h))

/-- If a rotation different from the identity fixes two nonzero vectors of the same length, then
they agree up to sign. -/
theorem eq_or_eq_neg_of_fixed {A : SO3} (hA : A ≠ 1) {v w : Fin 3 → ℝ} (hv0 : v ≠ 0)
    (hv : A.1 *ᵥ v = v) (hw : A.1 *ᵥ w = w) (h : w ⬝ᵥ w = v ⬝ᵥ v) : w = v ∨ w = -v := by
  obtain ⟨c, rfl⟩ := exists_smul_of_fixed hA hv0 hv hw
  have h0 : v ⬝ᵥ v ≠ 0 := fun h0 => hv0 (dotProduct_self_eq_zero.mp h0)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  have hc : c * c = 1 := mul_right_cancel₀ h0 (h.trans (one_mul _).symm)
  rcases mul_self_eq_one_iff.mp hc with rfl | rfl
  · exact Or.inl (one_smul _ _)
  · exact Or.inr (neg_one_smul _ _)

/-- The conjugate `g A g⁻¹` fixes the image under `g` of a vector fixed by `A`. -/
lemma conj_mulVec {A g : SO3} {v : Fin 3 → ℝ} (hv : A.1 *ᵥ v = v) :
    (g * A * g⁻¹).1 *ᵥ (g.1 *ᵥ v) = g.1 *ᵥ v := by
  rw [← mul_mulVec, inv_mul_cancel_right, mul_mulVec, hv]

/-- The last vector of the standard basis. -/
def e₃ : Fin 3 → ℝ := ![0, 0, 1]

lemma e₃_ne_zero : e₃ ≠ 0 := fun h => one_ne_zero (congrFun h 2)

/-- The rotation by the angle `θ` about the last coordinate axis. -/
def rotation (θ : ℝ) : SO3 :=
  ⟨!![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1], by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [sin_sq_add_cos_sq θ]
    · rw [det_fin_three]
      simp
      nlinarith [sin_sq_add_cos_sq θ]⟩

/-- The half turn about the first coordinate axis. -/
def flip : SO3 :=
  ⟨!![1, 0, 0; 0, -1, 0; 0, 0, -1], by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [det_fin_three]
      simp⟩

lemma rotation_mulVec (θ : ℝ) (v : Fin 3 → ℝ) : (rotation θ).1 *ᵥ v =
    ![cos θ * v 0 - sin θ * v 1, sin θ * v 0 + cos θ * v 1, v 2] := by
  ext i
  fin_cases i <;> simp [rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

lemma flip_mulVec (v : Fin 3 → ℝ) : flip.1 *ᵥ v = ![v 0, -v 1, -v 2] := by
  ext i
  fin_cases i <;> simp [flip, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma rotation_add (θ η : ℝ) : rotation (θ + η) = rotation θ * rotation η :=
  ext_mulVec fun v => by
    rw [mul_mulVec, rotation_mulVec, rotation_mulVec, rotation_mulVec, cos_add, sin_add]
    ext i
    fin_cases i <;> simp <;> ring

lemma rotation_zero : rotation 0 = 1 :=
  ext_mulVec fun v => by
    rw [rotation_mulVec, one_mulVec]
    ext i
    fin_cases i <;> simp

/-- The rotations about the last coordinate axis as a homomorphism on the additive group of real
numbers. -/
def rotationHom : Multiplicative ℝ →* SO3 where
  toFun θ := rotation θ.toAdd
  map_one' := rotation_zero
  map_mul' _ _ := rotation_add _ _

lemma rotation_neg (θ : ℝ) : rotation (-θ) = (rotation θ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← rotation_add, neg_add_cancel, rotation_zero]

lemma rotation_int_mul (k : ℤ) (θ : ℝ) : rotation (k * θ) = rotation θ ^ k := by
  have := map_zpow rotationHom (Multiplicative.ofAdd θ) k
  rw [← ofAdd_zsmul, zsmul_eq_mul] at this
  exact this

lemma rotation_mulVec_e₃ (θ : ℝ) : (rotation θ).1 *ᵥ e₃ = e₃ := by
  rw [rotation_mulVec]
  ext i
  fin_cases i <;> simp [e₃]

lemma flip_mulVec_e₃ : flip.1 *ᵥ e₃ = -e₃ := by
  rw [flip_mulVec]
  ext i
  fin_cases i <;> simp [e₃]

lemma flip_mul_self : flip * flip = 1 :=
  ext_mulVec fun v => by
    rw [mul_mulVec, flip_mulVec, flip_mulVec, one_mulVec]
    ext i
    fin_cases i <;> simp

lemma flip_inv : flip⁻¹ = flip := inv_eq_of_mul_eq_one_right flip_mul_self

lemma flip_mul_rotation (θ : ℝ) : flip * rotation θ = rotation (-θ) * flip :=
  ext_mulVec fun v => by
    rw [mul_mulVec, mul_mulVec, flip_mulVec, flip_mulVec, rotation_mulVec, rotation_mulVec]
    ext i
    fin_cases i <;> simp
    ring

lemma rotation_eq_iff {θ η : ℝ} : rotation θ = rotation η ↔ ∃ k : ℤ, θ = η + 2 * π * k := by
  constructor
  · intro h
    have h1 := congrArg (fun A : SO3 => (A.1 *ᵥ ![1, 0, 0])) h
    simp only [rotation_mulVec] at h1
    have hc : cos θ = cos η := by simpa using congrFun h1 0
    have hs : sin θ = sin η := by simpa using congrFun h1 1
    have h2 : cos (θ - η) = 1 := by
      rw [cos_sub, hc, hs]
      nlinarith [sin_sq_add_cos_sq η]
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp h2
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    refine ext_mulVec fun v => ?_
    have h1 : η + 2 * π * k = η + k * (2 * π) := by ring
    rw [rotation_mulVec, rotation_mulVec, h1, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- A rotation which fixes the last basis vector is a rotation by some angle about the last
coordinate axis. -/
theorem exists_rotation {A : SO3} (hA : A.1 *ᵥ e₃ = e₃) : ∃ θ, A = rotation θ := by
  have hinv : A⁻¹.1 *ᵥ e₃ = e₃ := inv_mulVec_eq_iff.mpr hA.symm
  let u : Fin 3 → ℝ := A.1 *ᵥ ![1, 0, 0]
  have hu2 : u 2 = 0 := by
    have h := dotProduct_mulVec_mulVec A ![1, 0, 0] e₃
    rw [hA] at h
    simpa [dotProduct, Fin.sum_univ_three, e₃] using h
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := dotProduct_mulVec_mulVec A ![1, 0, 0] ![1, 0, 0]
    change u ⬝ᵥ u = _ at h
    simp only [dotProduct, Fin.sum_univ_three, hu2] at h
    simp at h
    linarith
  let z : ℂ := ⟨u 0, u 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hu, sqrt_one]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hc : cos z.arg = u 0 := by rw [Complex.cos_arg hz0, hz, div_one]
  have hs : sin z.arg = u 1 := by rw [Complex.sin_arg, hz, div_one]
  refine ⟨z.arg, ?_⟩
  have h1 : (rotation z.arg).1 *ᵥ ![1, 0, 0] = u := by
    rw [rotation_mulVec, hc, hs]
    ext i
    fin_cases i <;> simp [hu2]
  have h2 : (rotation z.arg)⁻¹ * A = 1 := by
    refine eq_one_of_fixed (v := ![1, 0, 0]) (w := e₃) ?_ ?_ ?_
    · rw [mul_mulVec, inv_mulVec_eq_iff, h1]
    · rw [mul_mulVec, inv_mulVec_eq_iff, rotation_mulVec_e₃, hA]
    · intro h
      have := congrFun h 1
      simp [cross_apply, e₃] at this
  exact (inv_mul_eq_one.mp h2).symm

/-- The subgroup `SO(2)` of `SO(3)`: the rotations which fix the last basis vector. -/
def axisRotations : Subgroup SO3 where
  carrier := {A | A.1 *ᵥ e₃ = e₃}
  mul_mem' {A B} (hA hB) := by
    change (A * B).1 *ᵥ e₃ = e₃
    rw [mul_mulVec, hB, hA]
  one_mem' := one_mulVec _
  inv_mem' {A} hA := inv_mulVec_eq_iff.mpr (Eq.symm hA)

lemma mem_axisRotations {A : SO3} : A ∈ axisRotations ↔ A.1 *ᵥ e₃ = e₃ := Iff.rfl

lemma mem_axisRotations_iff {A : SO3} : A ∈ axisRotations ↔ ∃ θ, A = rotation θ :=
  ⟨exists_rotation, fun ⟨θ, h⟩ => h ▸ rotation_mulVec_e₃ θ⟩

/-- The subgroup `O(2)` of `SO(3)`: the rotations which preserve the last coordinate axis. -/
def axisSymmetries : Subgroup SO3 where
  carrier := {A | A.1 *ᵥ e₃ = e₃ ∨ A.1 *ᵥ e₃ = -e₃}
  mul_mem' {A B} (hA hB) := by
    change (A * B).1 *ᵥ e₃ = e₃ ∨ (A * B).1 *ᵥ e₃ = -e₃
    rw [mul_mulVec]
    rcases hB with h | h <;> rcases hA with h' | h' <;> simp [h, h', mulVec_neg]
  one_mem' := Or.inl (one_mulVec _)
  inv_mem' {A} hA := by
    rcases hA with h | h
    · exact Or.inl (inv_mulVec_eq_iff.mpr h.symm)
    · exact Or.inr (inv_mulVec_eq_iff.mpr (by rw [mulVec_neg, h, neg_neg]))

lemma mem_axisSymmetries {A : SO3} :
    A ∈ axisSymmetries ↔ A.1 *ᵥ e₃ = e₃ ∨ A.1 *ᵥ e₃ = -e₃ := Iff.rfl

lemma mem_axisSymmetries_iff {A : SO3} :
    A ∈ axisSymmetries ↔ ∃ θ, A = rotation θ ∨ A = rotation θ * flip := by
  constructor
  · rintro (h | h)
    · exact (exists_rotation h).imp fun _ => Or.inl
    · obtain ⟨θ, hθ⟩ := exists_rotation (A := A * flip) (by
        rw [mul_mulVec, flip_mulVec_e₃, mulVec_neg, h, neg_neg])
      exact ⟨θ, Or.inr (by rw [← hθ, mul_assoc, flip_mul_self, mul_one])⟩
  · rintro ⟨θ, rfl | rfl⟩
    · exact Or.inl (rotation_mulVec_e₃ θ)
    · refine Or.inr ?_
      rw [mul_mulVec, flip_mulVec_e₃, mulVec_neg, rotation_mulVec_e₃]

/-- The cyclic group of rotations about the last coordinate axis which is generated by the rotation
by `2π/n`. -/
def cyclicRotations (n : ℕ) : Subgroup SO3 := Subgroup.zpowers (rotation (2 * π / n))

/-- The dihedral group which is generated by the rotation by `2π/n` about the last coordinate axis
and the half turn about the first coordinate axis. -/
def dihedralRotations (n : ℕ) : Subgroup SO3 :=
  Subgroup.closure {rotation (2 * π / n), flip}

lemma mem_cyclicRotations {n : ℕ} {A : SO3} :
    A ∈ cyclicRotations n ↔ ∃ k : ℤ, A = rotation (k * (2 * π / n)) := by
  simp only [cyclicRotations, Subgroup.mem_zpowers_iff, rotation_int_mul, eq_comm]

lemma mem_dihedralRotations {n : ℕ} {A : SO3} : A ∈ dihedralRotations n ↔
    ∃ k : ℤ, A = rotation (k * (2 * π / n)) ∨ A = rotation (k * (2 * π / n)) * flip := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, Or.inl (by rw [Int.cast_one, one_mul])⟩
      · exact ⟨0, Or.inr (by rw [Int.cast_zero, zero_mul, rotation_zero, one_mul])⟩
    | one => exact ⟨0, Or.inl (by rw [Int.cast_zero, zero_mul, rotation_zero])⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, rfl | rfl⟩ := hx <;> obtain ⟨l, rfl | rfl⟩ := hy
      · exact ⟨k + l, Or.inl (by rw [← rotation_add]; push_cast; ring_nf)⟩
      · exact ⟨k + l, Or.inr (by rw [← mul_assoc, ← rotation_add]; push_cast; ring_nf)⟩
      · refine ⟨k - l, Or.inr ?_⟩
        rw [mul_assoc, flip_mul_rotation, ← mul_assoc, ← rotation_add]
        push_cast
        ring_nf
      · refine ⟨k - l, Or.inl ?_⟩
        rw [mul_assoc, ← mul_assoc flip, flip_mul_rotation, mul_assoc _ flip, flip_mul_self,
          mul_one, ← rotation_add]
        push_cast
        ring_nf
    | inv x _ hx =>
      obtain ⟨k, rfl | rfl⟩ := hx
      · exact ⟨-k, Or.inl (by rw [← rotation_neg]; push_cast; ring_nf)⟩
      · exact ⟨k, Or.inr (by rw [_root_.mul_inv_rev, flip_inv, ← rotation_neg, flip_mul_rotation,
          neg_neg])⟩
  · have h1 : rotation (2 * π / n) ∈ dihedralRotations n :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have h2 : flip ∈ dihedralRotations n :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    rintro ⟨k, rfl | rfl⟩
    · rw [rotation_int_mul]
      exact zpow_mem h1 k
    · rw [rotation_int_mul]
      exact mul_mem (zpow_mem h1 k) h2

lemma cyclicRotations_le_dihedralRotations (n : ℕ) : cyclicRotations n ≤ dihedralRotations n :=
  fun _ hA => mem_dihedralRotations.mpr ((mem_cyclicRotations.mp hA).imp fun _ => Or.inl)

/-- The rotations which preserve a set of vectors. -/
def setRotations (S : Set (Fin 3 → ℝ)) : Subgroup SO3 where
  carrier := {A | ∀ v, A.1 *ᵥ v ∈ S ↔ v ∈ S}
  mul_mem' {A B} (hA hB) v := by rw [mul_mulVec, hA, hB]
  one_mem' v := by rw [one_mulVec]
  inv_mem' {A} hA v := by rw [← hA (A⁻¹.1 *ᵥ v), ← mul_mulVec, mul_inv_cancel, one_mulVec]

lemma mem_setRotations {S : Set (Fin 3 → ℝ)} {A : SO3} :
    A ∈ setRotations S ↔ ∀ v, A.1 *ᵥ v ∈ S ↔ v ∈ S := Iff.rfl

lemma mulVec_injective (A : SO3) : Function.Injective fun v => A.1 *ᵥ v := fun v w h => by
  have := congrArg (fun u => A⁻¹.1 *ᵥ u) h
  simpa only [← mul_mulVec, inv_mul_cancel, one_mulVec] using this

/-- A rotation which maps a finite set into itself preserves it. -/
lemma mem_setRotations_of_finite {S : Set (Fin 3 → ℝ)} (hS : S.Finite) {A : SO3}
    (h : ∀ v ∈ S, A.1 *ᵥ v ∈ S) : A ∈ setRotations S := by
  have h1 : (fun v => A.1 *ᵥ v) '' S = S :=
    Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr h)
      (Set.ncard_image_of_injective S (mulVec_injective A)).ge hS
  refine fun v => ⟨fun hv => ?_, h v⟩
  rw [← h1] at hv
  obtain ⟨w, hw, h2⟩ := hv
  exact mulVec_injective A h2 ▸ hw

end TopComb.RotationGroup
