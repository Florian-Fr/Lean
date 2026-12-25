module

public import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryInverse
public import TopComb.CechBorel.InvolutionExamples.SpecialUnitaryCohomology
public import TopComb.Cech.DiskProduct
public import TopComb.CechBorel.FixedPointExercises.ComplexProjectiveCohomology

/-!
# The symmetric matrices in `SU(3)`

Let `Y` be the space of the symmetric matrices in `SU(3)`, homeomorphic to `SU(3)/SO(3)`, and let
`C ⊆ Y` be the set of the matrices `S` with `S e₁ ∈ ℂ e₁`.

* `TopComb.specialUnitaryConj`: the complex conjugation `A ↦ Ā` of `SU(3)`.
* `TopComb.injOn_symmetricColumn`: the first column `Y → S⁵` is injective outside `C`.
* `TopComb.cylinderPoint`: the map `[0, 1] × S³ × [-1, 1] → Y`, `(t, z, s) ↦ A S_t Aᵀ` with
  `S_t = [[t, i √(1 - t²), 0], [i √(1 - t²), t, 0], [0, 0, 1]]` and `A = diag(n⁻², n B_z)`,
  `n = exp(iπ(s + 1)/4)`, where `B_z ∈ SU(2)` depends linearly on `z`; it is onto
  (`TopComb.exists_cylinderPoint`), and for a fixed `s` the points with `t = 1` are identified along
  the orbits of the circle on `S³`, the fibres of the Hopf map (`TopComb.cylinderPoint_eq`).

This is the geometric part of the calculation of the cohomology of `SU(3)/SO(3)` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Section VII.8, p. 414).
-/

@[expose] public section

noncomputable section

open Matrix Metric Function Set

namespace TopComb

/-- **The complex conjugation** `A ↦ Ā` of `SU(3)`. -/
def specialUnitaryConj : specialUnitaryGroup (Fin 3) ℂ →* specialUnitaryGroup (Fin 3) ℂ where
  toFun A := ⟨A.1.map (starRingEnd ℂ), by
    obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 A.2
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · have h := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℂ ↦ B.map (starRingEnd ℂ))
        (mem_unitaryGroup_iff.1 h1)
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
      exact h
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h2, map_one]⟩
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero _) (map_one _))
  map_mul' _ _ := Subtype.ext Matrix.map_mul

theorem coe_specialUnitaryConj (A : specialUnitaryGroup (Fin 3) ℂ) :
    (specialUnitaryConj A).1 = A.1.map (starRingEnd ℂ) := rfl

theorem specialUnitaryConj_conj (A : specialUnitaryGroup (Fin 3) ℂ) :
    specialUnitaryConj (specialUnitaryConj A) = A :=
  Subtype.ext (by ext i j; exact Complex.conj_conj _)

theorem continuous_specialUnitaryConj : Continuous specialUnitaryConj :=
  (continuous_subtype_val.matrix_map Complex.continuous_conj).subtype_mk _

/-- **The symmetric matrices in `SU(3)`.** -/
abbrev SymmetricUnitary : Type := {S : specialUnitaryGroup (Fin 3) ℂ // S.1ᵀ = S.1}

/-- A symmetric matrix `M` with `M M* = 1` and `det M = 1`, as an element of `SU(3)`. -/
def SymmetricUnitary.mk' (M : Matrix (Fin 3) (Fin 3) ℂ) (h1 : M * star M = 1) (h2 : M.det = 1)
    (h3 : Mᵀ = M) : SymmetricUnitary :=
  ⟨⟨M, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 h1, h2⟩⟩, h3⟩

namespace SymmetricUnitary

variable (S : SymmetricUnitary)

theorem apply_comm (i j : Fin 3) : S.1.1 i j = S.1.1 j i := (congrFun₂ S.2 i j).symm

/-- The adjugate matrix of `S` is `S̄`. -/
theorem adjugate_apply (i j : Fin 3) : S.1.1.adjugate i j = star (S.1.1 i j) := by
  obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 S.1.2
  have h : S.1.1.adjugate = star S.1.1 := by
    calc S.1.1.adjugate = S.1.1.adjugate * (S.1.1 * star S.1.1) := by
          rw [mem_unitaryGroup_iff.1 h1, mul_one]
      _ = star S.1.1 := by rw [← mul_assoc, adjugate_mul, h2, one_smul, one_mul]
  rw [h, star_apply, S.apply_comm]

/-- The rows of `S` are orthonormal. -/
theorem sum_mul_star (i j : Fin 3) : S.1.1 i 0 * star (S.1.1 j 0) + S.1.1 i 1 * star (S.1.1 j 1) +
    S.1.1 i 2 * star (S.1.1 j 2) = if i = j then 1 else 0 := by
  have h := congrFun₂ (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 S.1.2).1) i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h
  exact h

/-- **The first column** of `S`, a point of `S⁵ ⊆ ℂ³`. -/
def column (S : SymmetricUnitary) : UnitVectorThree := firstColumn S.1

theorem column_apply (i : Fin 3) : S.column.1 i = S.1.1 i 0 := by
  refine (congrFun (ofLp_firstColumn S.1) i).trans ?_
  rw [mulVec_single_one]
  rfl

end SymmetricUnitary

/-- The circle `S⁵ ∩ ℂ e₁`. -/
def firstAxis : Set UnitVectorThree := {v | v.1 1 = 0 ∧ v.1 2 = 0}

open SymmetricUnitary

theorem SymmetricUnitary.ext_apply {S S' : SymmetricUnitary} (h : ∀ i j, S.1.1 i j = S'.1.1 i j) :
    S = S' :=
  Subtype.ext (Subtype.ext (Matrix.ext h))

theorem mul_star_add_ne_zero {p q : ℂ} (h : ¬ (p = 0 ∧ q = 0)) : p * star p + q * star q ≠ 0 := by
  intro h0
  have h1 : ((Complex.normSq p + Complex.normSq q : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, ← h0]
    simp only [Complex.star_def]
    ring
  have h2 := Complex.ofReal_eq_zero.1 h1
  have h3 := Complex.normSq_nonneg p
  have h4 := Complex.normSq_nonneg q
  exact h ⟨Complex.normSq_eq_zero.1 (by linarith), Complex.normSq_eq_zero.1 (by linarith)⟩

theorem mem_preimage_firstAxis (S : SymmetricUnitary) :
    S ∈ column ⁻¹' firstAxis ↔ S.1.1 1 0 = 0 ∧ S.1.1 2 0 = 0 := by
  rw [← column_apply, ← column_apply]
  rfl

/-- **A symmetric matrix in `SU(3)` is determined by its first column** `v` if `v ∉ ℂ e₁`. -/
theorem injOn_symmetricColumn : InjOn column (column ⁻¹' firstAxis)ᶜ := by
  intro S hS S' _ h
  have hc : ∀ i, S.1.1 i 0 = S'.1.1 i 0 := fun i ↦ by
    rw [← column_apply, ← column_apply, h]
  have a1 := S.adjugate_apply 0 1
  have a2 := S.adjugate_apply 0 2
  have b1 := S'.adjugate_apply 0 1
  have b2 := S'.adjugate_apply 0 2
  have c1 := S.sum_mul_star 1 0
  have c2 := S.sum_mul_star 2 0
  have d1 := S'.sum_mul_star 1 0
  have d2 := S'.sum_mul_star 2 0
  simp only [adjugate_fin_three, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val,
    S.apply_comm 0 1, S.apply_comm 0 2, S.apply_comm 2 1, S'.apply_comm 0 1,
    S'.apply_comm 0 2, S'.apply_comm 2 1, ← hc, ite_eq_right (by decide : (1 : Fin 3) ≠ 0),
    ite_eq_right (by decide : (2 : Fin 3) ≠ 0)] at a1 a2 b1 b2 c1 c2 d1 d2
  have hN := mul_star_add_ne_zero fun h => hS ((mem_preimage_firstAxis S).2 h)
  have e11 : S.1.1 1 1 = S'.1.1 1 1 := mul_left_cancel₀ hN (by
    linear_combination S.1.1 1 0 * (c1 - d1) - star (S.1.1 2 0) * (a2 - b2))
  have e12 : S.1.1 1 2 = S'.1.1 1 2 := mul_left_cancel₀ hN (by
    linear_combination S.1.1 2 0 * (c1 - d1) + star (S.1.1 1 0) * (a2 - b2))
  have e22 : S.1.1 2 2 = S'.1.1 2 2 := mul_left_cancel₀ hN (by
    linear_combination S.1.1 2 0 * (c2 - d2) - star (S.1.1 1 0) * (a1 - b1))
  refine ext_apply fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact hc 0
  · exact (S.apply_comm 0 1).trans ((hc 1).trans (S'.apply_comm 1 0))
  · exact (S.apply_comm 0 2).trans ((hc 2).trans (S'.apply_comm 2 0))
  · exact hc 1
  · exact e11
  · exact e12
  · exact hc 2
  · exact (S.apply_comm 2 1).trans (e12.trans (S'.apply_comm 1 2))
  · exact e22

theorem Circle.mul_star_self (m : Circle) : (m : ℂ) * star (m : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

/-- The path `t ↦ exp(iπ(t + 1)/2)`, `-1 ≤ t ≤ 1`, from `1` to `-1`. -/
def halfCircle (t : Cech.Seg) : Circle := Circle.exp (Real.pi * (t + 1) / 2)

theorem continuous_halfCircle : Continuous halfCircle := by
  unfold halfCircle
  fun_prop

theorem star_halfCircle_sq (t : Cech.Seg) :
    star (halfCircle t : ℂ) ^ 2 = -Complex.exp (-(Real.pi * t * Complex.I)) := by
  have h (z : ℂ) : -Complex.exp z = Complex.exp (z - Real.pi * Complex.I) := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [h, halfCircle, Circle.coe_exp, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem exists_halfCircle_eq {a : ℂ} (ha : a * star a = 1) :
    ∃ t : Cech.Seg, star (halfCircle t : ℂ) ^ 2 = a := by
  have hn : ‖a‖ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at ha
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 (by exact_mod_cast ha)
  have h1 := Complex.neg_pi_lt_arg (-a)
  have h2 := Complex.arg_le_pi (-a)
  have hp := Real.pi_pos
  refine ⟨⟨-(Complex.arg (-a) / Real.pi), ?_, ?_⟩, ?_⟩
  · rw [neg_le_neg_iff, div_le_one hp]
    exact h2
  · rw [neg_le, le_div_iff₀ hp]
    linarith
  · have h3 := Complex.norm_mul_exp_arg_mul_I (-a)
    rw [norm_neg, hn, Complex.ofReal_one, one_mul] at h3
    rw [star_halfCircle_sq, neg_eq_iff_eq_neg]
    refine Eq.trans ?_ h3
    congr 1
    push_cast
    field_simp

theorem halfCircle_eq_iff {s t : Cech.Seg} (hs : |(s : ℝ)| < 1)
    (h : star (halfCircle s : ℂ) ^ 2 = star (halfCircle t : ℂ) ^ 2) : s = t := by
  rw [star_halfCircle_sq, star_halfCircle_sq, neg_inj, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (t : ℝ) = s + 2 * n := by
    have h2 : (Real.pi * Complex.I) * (t : ℂ) = (Real.pi * Complex.I) * (s + 2 * n) := by
      linear_combination hn
    exact_mod_cast mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
      Complex.I_ne_zero) h2
  have h3 := abs_lt.1 hs
  have h4 := t.2
  have h5 : n < 1 := by exact_mod_cast (by linarith [h4.2] : (n : ℝ) < 1)
  have h6 : -1 < n := by exact_mod_cast (by linarith [h4.1] : (-1 : ℝ) < n)
  obtain rfl : n = 0 := by omega
  exact Subtype.ext (by simpa using h1.symm)

theorem star_halfCircle_sq_eq_one_iff (t : Cech.Seg) :
    star (halfCircle t : ℂ) ^ 2 = 1 ↔ |(t : ℝ)| = 1 := by
  constructor
  · intro h
    by_contra h'
    have h1 : |(t : ℝ)| < 1 := lt_of_le_of_ne (abs_le.2 t.2) h'
    have h2 := halfCircle_eq_iff (t := ⟨1, by norm_num⟩) h1 (h.trans (by
      rw [star_halfCircle_sq]
      simp [Complex.exp_neg]))
    rw [h2] at h1
    simp at h1
  · intro h
    rw [star_halfCircle_sq]
    rcases eq_or_eq_neg_of_abs_eq h with h | h <;> rw [h] <;> simp [Complex.exp_neg]

/-- The set `C` of the symmetric matrices `S` in `SU(3)` with `S e₁ ∈ ℂ e₁`. -/
abbrev blockSet : Set SymmetricUnitary := column ⁻¹' firstAxis

/-- The entries of the matrices of `C`: `S₀₀ S₂₂ = S̄₁₁` and `S₀₀ S₁₂ = -S̄₁₂`, by the adjugate
matrix, and `|S₁₁|² + |S₁₂|² = 1`. -/
theorem entries_of_mem_blockSet {S : SymmetricUnitary} (hS : S ∈ blockSet) :
    S.1.1 0 0 * S.1.1 2 2 = star (S.1.1 1 1) ∧ -(S.1.1 0 0 * S.1.1 1 2) = star (S.1.1 1 2) ∧
      S.1.1 1 1 * star (S.1.1 1 1) + S.1.1 1 2 * star (S.1.1 1 2) = 1 := by
  obtain ⟨h1, h2⟩ := (mem_preimage_firstAxis S).1 hS
  have e1 := S.adjugate_apply 1 1
  have e2 := S.adjugate_apply 1 2
  have e3 := S.sum_mul_star 1 1
  simp only [adjugate_fin_three, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val,
    h1, h2, S.apply_comm 0 2, mul_zero, zero_mul, sub_zero, add_zero,
    zero_add, ite_eq_left] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

/-- A matrix `S ∈ C` is determined by `S₀₀`, `S₁₁` and `S₁₂`. -/
theorem eq_of_mem_blockSet {S S' : SymmetricUnitary} (hS : S ∈ blockSet) (hS' : S' ∈ blockSet)
    (h0 : S.1.1 0 0 = S'.1.1 0 0) (h11 : S.1.1 1 1 = S'.1.1 1 1)
    (h12 : S.1.1 1 2 = S'.1.1 1 2) : S = S' := by
  obtain ⟨h1, h2⟩ := (mem_preimage_firstAxis S).1 hS
  obtain ⟨h1', h2'⟩ := (mem_preimage_firstAxis S').1 hS'
  have hu := S.sum_mul_star 0 0
  rw [S.apply_comm 0 1, S.apply_comm 0 2, h1, h2, zero_mul, add_zero, add_zero,
    ite_eq_left rfl] at hu
  have h22 : S.1.1 2 2 = S'.1.1 2 2 := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hu) (by
    rw [(entries_of_mem_blockSet hS).1, h11, ← (entries_of_mem_blockSet hS').1, h0])
  refine ext_apply fun i j => ?_
  fin_cases i <;> fin_cases j
  exacts [h0, (S.apply_comm 0 1).trans ((h1.trans h1'.symm).trans (S'.apply_comm 1 0)),
    (S.apply_comm 0 2).trans ((h2.trans h2'.symm).trans (S'.apply_comm 2 0)), h1.trans h1'.symm,
    h11, h12, h2.trans h2'.symm, (S.apply_comm 2 1).trans (h12.trans (S'.apply_comm 1 2)), h22]

/-! ### The parametrization -/

/-- The constant `1/√2`. -/
def invSqrtTwo : ℂ := ((√2 : ℝ) : ℂ)⁻¹

theorem two_mul_invSqrtTwo_sq : 2 * invSqrtTwo ^ 2 = 1 := by
  rw [invSqrtTwo, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
  norm_num

theorem star_invSqrtTwo : star invSqrtTwo = invSqrtTwo := by
  rw [invSqrtTwo, Complex.star_def, map_inv₀, Complex.conj_ofReal]

/-- The unit sphere `S³` of `ℂ²`. -/
abbrev UnitVectorTwo : Type := Cech.HopfSphere 1

/-- The entry `α = (z₀ + z̄₁)/√2` of the matrix `B_z = [[α, -β̄], [β, ᾱ]]` in `SU(2)`. -/
def hopfFst (z : UnitVectorTwo) : ℂ := invSqrtTwo * (z.1 0 + star (z.1 1))

/-- The entry `β = i (z̄₀ - z₁)/√2` of the matrix `B_z = [[α, -β̄], [β, ᾱ]]` in `SU(2)`. -/
def hopfSnd (z : UnitVectorTwo) : ℂ := Complex.I * invSqrtTwo * (star (z.1 0) - z.1 1)

theorem sum_mul_star_unitVectorTwo (z : UnitVectorTwo) :
    z.1 0 * star (z.1 0) + z.1 1 * star (z.1 1) = 1 := by
  have h := EuclideanSpace.norm_sq_eq z.1
  rw [mem_sphere_zero_iff_norm.1 z.2, one_pow, Fin.sum_univ_two] at h
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast h.symm

theorem star_hopfFst (z : UnitVectorTwo) :
    star (hopfFst z) = invSqrtTwo * (star (z.1 0) + z.1 1) := by
  rw [hopfFst, star_mul', star_add, star_star, star_invSqrtTwo]

theorem star_hopfSnd (z : UnitVectorTwo) :
    star (hopfSnd z) = -(Complex.I * invSqrtTwo * (z.1 0 - star (z.1 1))) := by
  rw [hopfSnd, star_mul', star_mul', star_sub, star_star, star_invSqrtTwo, Complex.star_def,
    Complex.conj_I]
  ring

theorem sum_mul_star_frame (z : UnitVectorTwo) :
    hopfFst z * star (hopfFst z) + hopfSnd z * star (hopfSnd z) = 1 := by
  rw [star_hopfFst, star_hopfSnd, hopfFst, hopfSnd]
  linear_combination 2 * invSqrtTwo ^ 2 * sum_mul_star_unitVectorTwo z + two_mul_invSqrtTwo_sq -
    invSqrtTwo ^ 2 * (star (z.1 0) - z.1 1) * (z.1 0 - star (z.1 1)) * Complex.I_sq

theorem frame_injective {z w : UnitVectorTwo} (h1 : hopfFst z = hopfFst w)
    (h2 : hopfSnd z = hopfSnd w) : z = w := by
  have h2' := congrArg star h2
  rw [star_hopfSnd, star_hopfSnd] at h2'
  rw [hopfFst, hopfFst] at h1
  have e0 : z.1 0 = w.1 0 := by
    linear_combination invSqrtTwo * h1 + Complex.I * invSqrtTwo * h2' +
      invSqrtTwo ^ 2 * (z.1 0 - star (z.1 1) - w.1 0 + star (w.1 1)) * Complex.I_sq -
        (z.1 0 - w.1 0) * two_mul_invSqrtTwo_sq
  have e1 : star (z.1 1) = star (w.1 1) := by
    linear_combination invSqrtTwo * h1 - Complex.I * invSqrtTwo * h2' -
      invSqrtTwo ^ 2 * (z.1 0 - star (z.1 1) - w.1 0 + star (w.1 1)) * Complex.I_sq -
        (star (z.1 1) - star (w.1 1)) * two_mul_invSqrtTwo_sq
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [e0, star_injective e1]

/-- The matrix `diag(n⁻², n B_z)` in `SU(3)`. -/
def hopfMatrix (n : Circle) (z : UnitVectorTwo) : specialUnitaryGroup (Fin 3) ℂ :=
  ⟨!![star (n : ℂ) ^ 2, 0, 0; 0, n * hopfFst z, -(n * star (hopfSnd z));
      0, n * hopfSnd z, n * star (hopfFst z)], by
    have hn := Circle.mul_star_self n
    have hz := sum_mul_star_frame z
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [star_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, of_apply, cons_val', cons_val_zero,
          cons_val_one, cons_val, star_mul', star_neg, star_pow, star_star, star_zero,
          Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
          mul_zero, zero_mul, add_zero, zero_add]
      · linear_combination (n * star (n : ℂ) + 1) * hn
      · linear_combination n * star (n : ℂ) * hz + hn
      · ring
      · ring
      · linear_combination n * star (n : ℂ) * hz + hn
    · rw [det_fin_three]
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
      linear_combination (n * star (n : ℂ)) ^ 2 * hz + (n * star (n : ℂ) + 1) * hn⟩

theorem sqrt_one_sub_sq (t : unitInterval) :
    ((t : ℝ) : ℂ) ^ 2 + ((√(1 - (t : ℝ) ^ 2) : ℝ) : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [t.2.1, t.2.2])]
  push_cast
  ring

/-- The path `s ↦ exp(iπ(s + 1)/4)`, `-1 ≤ s ≤ 1`, with `n(s)² = TopComb.halfCircle s`. -/
def quarterCircle (s : Cech.Seg) : Circle := Circle.exp (Real.pi * (s + 1) / 4)

theorem quarterCircle_sq (s : Cech.Seg) : (quarterCircle s : ℂ) ^ 2 = halfCircle s := by
  rw [quarterCircle, halfCircle, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The matrix `S_t = [[t, i √(1 - t²), 0], [i √(1 - t²), t, 0], [0, 0, 1]]` in `SU(3)`. -/
def arcMatrix (t : unitInterval) : SymmetricUnitary :=
  .mk' !![(t : ℝ), (√(1 - (t : ℝ) ^ 2) : ℝ) * Complex.I, 0;
      (√(1 - (t : ℝ) ^ 2) : ℝ) * Complex.I, (t : ℝ), 0; 0, 0, 1] (by
    have hb := sqrt_one_sub_sq t
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [star_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val, star_mul', star_zero, star_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, mul_zero, zero_mul, add_zero,
        zero_add, mul_one]
    · linear_combination hb - ((√(1 - (t : ℝ) ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination hb - ((√(1 - (t : ℝ) ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq) (by
    rw [det_fin_three]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
    linear_combination sqrt_one_sub_sq t - ((√(1 - (t : ℝ) ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq) (by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl)

/-- The matrix `A S Aᵀ`. -/
def congruent (A : specialUnitaryGroup (Fin 3) ℂ) (S : SymmetricUnitary) : SymmetricUnitary :=
  ⟨A * S.1 * (specialUnitaryConj A)⁻¹, by
    have h : (A * S.1 * (specialUnitaryConj A)⁻¹).1 = A.1 * S.1.1 * A.1ᵀ := by
      refine congrArg (A.1 * S.1.1 * ·) ?_
      ext i j
      exact Complex.conj_conj _
    rw [h, transpose_mul, transpose_mul, transpose_transpose, S.2, Matrix.mul_assoc]⟩

theorem coe_congruent (A : specialUnitaryGroup (Fin 3) ℂ) (S : SymmetricUnitary) :
    (congruent A S).1.1 = A.1 * S.1.1 * A.1ᵀ := by
  refine congrArg (A.1 * S.1.1 * ·) ?_
  ext i j
  exact Complex.conj_conj _

/-- **The parametrization of the symmetric matrices in `SU(3)`**: `(t, z, s) ↦ A S_t Aᵀ` with
`A = diag(n⁻², n B_z)` and `n = exp(iπ(s + 1)/4)`. -/
def cylinderPoint (t : unitInterval) (z : UnitVectorTwo) (s : Cech.Seg) : SymmetricUnitary :=
  congruent (hopfMatrix (quarterCircle s) z) (arcMatrix t)

section Entries

variable (t : unitInterval) (z : UnitVectorTwo) (s : Cech.Seg)

theorem cylinderPoint_zero_zero :
    (cylinderPoint t z s).1.1 0 0 = star (halfCircle s : ℂ) ^ 2 * (t : ℝ) := by
  rw [cylinderPoint, coe_congruent, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hopfMatrix, arcMatrix, SymmetricUnitary.mk',
    transpose_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val,
    ← quarterCircle_sq, star_pow]
  ring

theorem cylinderPoint_one_zero : (cylinderPoint t z s).1.1 1 0 =
    star (quarterCircle s : ℂ) * ((√(1 - (t : ℝ) ^ 2) : ℝ) * Complex.I) * hopfFst z := by
  rw [cylinderPoint, coe_congruent, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hopfMatrix, arcMatrix, SymmetricUnitary.mk',
    transpose_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
  linear_combination star (quarterCircle s : ℂ) * ((√(1 - (t : ℝ) ^ 2) : ℝ) * Complex.I) *
    hopfFst z * Circle.mul_star_self (quarterCircle s)

theorem cylinderPoint_two_zero : (cylinderPoint t z s).1.1 2 0 =
    star (quarterCircle s : ℂ) * ((√(1 - (t : ℝ) ^ 2) : ℝ) * Complex.I) * hopfSnd z := by
  rw [cylinderPoint, coe_congruent, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hopfMatrix, arcMatrix, SymmetricUnitary.mk',
    transpose_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
  linear_combination star (quarterCircle s : ℂ) * ((√(1 - (t : ℝ) ^ 2) : ℝ) * Complex.I) *
    hopfSnd z * Circle.mul_star_self (quarterCircle s)

end Entries

/-- **The Hopf map is onto**: for `|u|² + y² = 1` there is `z ∈ S³` with `2 z₀ z̄₁ = u` and
`|z₀|² - |z₁|² = y`. -/
theorem exists_hopf_eq {u : ℂ} {y : ℝ} (h : u * star u + (y : ℂ) ^ 2 = 1) : ∃ z : UnitVectorTwo,
    2 * z.1 0 * star (z.1 1) = u ∧ z.1 0 * star (z.1 0) - z.1 1 * star (z.1 1) = y := by
  suffices h : ∃ a b : ℂ, a * star a + b * star b = 1 ∧ 2 * a * star b = u ∧
      a * star a - b * star b = y by
    obtain ⟨a, b, h, h1, h2⟩ := h
    refine ⟨⟨!₂[a, b], ?_⟩, h1, h2⟩
    rw [mem_sphere_zero_iff_norm]
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h
  have h' : ‖u‖ ^ 2 + y ^ 2 = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h
  by_cases hy : y = -1
  · have h0 : u = 0 := norm_eq_zero.1 (by rw [hy] at h'; nlinarith [norm_nonneg u])
    exact ⟨0, 1, by simp, by simp [h0], by simp [hy]⟩
  · have h0 : 0 < 1 + y := by
      have h1 : -1 ≤ y := by nlinarith [sq_nonneg ‖u‖]
      linarith [lt_of_le_of_ne h1 (Ne.symm hy)]
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, r ≠ 0 ∧ 2 * r ^ 2 = 1 + y := by
      refine ⟨√((1 + y) / 2), (Real.sqrt_pos.2 (by linarith)).ne', ?_⟩
      rw [Real.sq_sqrt (by linarith)]
      ring
    have hr1 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    have hr2 : 2 * (r : ℂ) ^ 2 = 1 + y := by exact_mod_cast hr'
    have hrs : star (r : ℂ) = r := Complex.conj_ofReal r
    have hb : star u / (2 * r) * (u / (2 * r)) = 1 - (r : ℂ) ^ 2 := by
      field_simp
      linear_combination h + (2 * (r : ℂ) ^ 2 - 1 + y) * hr2
    refine ⟨r, star u / (2 * r), ?_⟩
    simp only [star_div₀, star_mul', star_star, star_ofNat, hrs, hb]
    exact ⟨by ring, by field_simp, by linear_combination hr2⟩

/-- For `t = 1` the parametrization is `diag(m⁻², m T)` with
`T = [[2 z₀ z̄₁, i y], [i y, 2 z̄₀ z₁]]`, `y = |z₀|² - |z₁|²`. -/
theorem cylinderPoint_one (z : UnitVectorTwo) (s : Cech.Seg) : cylinderPoint 1 z s ∈ blockSet ∧
    (cylinderPoint 1 z s).1.1 1 1 = halfCircle s * (2 * z.1 0 * star (z.1 1)) ∧
    (cylinderPoint 1 z s).1.1 1 2 =
      halfCircle s * ((z.1 0 * star (z.1 0) - z.1 1 * star (z.1 1)) * Complex.I) := by
  have hr := two_mul_invSqrtTwo_sq
  have hI := Complex.I_sq
  have hb : ((√(1 - ((1 : unitInterval) : ℝ) ^ 2) : ℝ) : ℂ) = 0 := by simp
  have ha : (arcMatrix 1).1.1 = 1 := by
    ext i j
    simp only [arcMatrix, SymmetricUnitary.mk', hb, zero_mul]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨(mem_preimage_firstAxis _).2 ⟨by rw [cylinderPoint_one_zero, hb]; ring,
    by rw [cylinderPoint_two_zero, hb]; ring⟩, ?_, ?_⟩ <;>
  · rw [cylinderPoint, coe_congruent, ha, mul_one, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [hopfMatrix, transpose_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val, star_hopfFst, star_hopfSnd, ← quarterCircle_sq]
    simp only [hopfFst, hopfSnd]
    first
    | linear_combination 2 * (quarterCircle s : ℂ) ^ 2 * z.1 0 * star (z.1 1) * hr +
        (quarterCircle s : ℂ) ^ 2 * invSqrtTwo ^ 2 * (z.1 0 - star (z.1 1)) ^ 2 * hI
    | linear_combination (quarterCircle s : ℂ) ^ 2 * Complex.I *
        (z.1 0 * star (z.1 0) - z.1 1 * star (z.1 1)) * hr

theorem cylinderPoint_smul (g : Circle) (z : UnitVectorTwo) (s : Cech.Seg) :
    cylinderPoint 1 (g • z) s = cylinderPoint 1 z s := by
  have hg := Circle.mul_star_self g
  have h (i : Fin 2) : (g • z).1 i = (g : ℂ) * z.1 i := rfl
  obtain ⟨h1, h2, h3⟩ := cylinderPoint_one (g • z) s
  obtain ⟨h1', h2', h3'⟩ := cylinderPoint_one z s
  refine eq_of_mem_blockSet h1 h1' ?_ ?_ ?_
  · rw [cylinderPoint_zero_zero, cylinderPoint_zero_zero]
  · rw [h2, h2', h 0, h 1, star_mul']
    linear_combination halfCircle s * (2 * z.1 0 * star (z.1 1)) * hg
  · rw [h3, h3', h 0, h 1, star_mul', star_mul']
    linear_combination halfCircle s * Complex.I *
      (z.1 0 * star (z.1 0) - z.1 1 * star (z.1 1)) * hg

/-- **The fibres of the Hopf map** are the orbits of the circle. -/
theorem exists_smul_eq_of_cylinderPoint_eq {z w : UnitVectorTwo} {s : Cech.Seg}
    (h : cylinderPoint 1 z s = cylinderPoint 1 w s) : ∃ g : Circle, g • w = z := by
  have hz := sum_mul_star_unitVectorTwo z
  have hw := sum_mul_star_unitVectorTwo w
  have hm := Circle.coe_ne_zero (halfCircle s)
  have h1 : 2 * w.1 0 * star (w.1 1) = 2 * z.1 0 * star (z.1 1) := mul_left_cancel₀ hm (by
    rw [← (cylinderPoint_one z s).2.1, ← (cylinderPoint_one w s).2.1, h])
  have h2 : w.1 0 * star (w.1 0) - w.1 1 * star (w.1 1) =
      z.1 0 * star (z.1 0) - z.1 1 * star (z.1 1) :=
    mul_right_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ hm (by
      rw [← (cylinderPoint_one z s).2.2, ← (cylinderPoint_one w s).2.2, h]))
  have h3 := congrArg star h1
  simp only [star_mul', star_star, star_ofNat] at h3
  let g : ℂ := z.1 0 * star (w.1 0) + z.1 1 * star (w.1 1)
  have g0 : g * w.1 0 = z.1 0 := by
    change (z.1 0 * star (w.1 0) + z.1 1 * star (w.1 1)) * w.1 0 = z.1 0
    linear_combination z.1 0 / 2 * (h2 + hw + hz) + z.1 1 / 2 * h1
  have g1 : g * w.1 1 = z.1 1 := by
    change (z.1 0 * star (w.1 0) + z.1 1 * star (w.1 1)) * w.1 1 = z.1 1
    linear_combination z.1 1 / 2 * (hw + hz - h2) + z.1 0 / 2 * h3
  have hg : g * star g = 1 := by
    have e : star g = star (z.1 0) * w.1 0 + star (z.1 1) * w.1 1 := by
      simp only [g, star_add, star_mul', star_star]
    rw [e]
    linear_combination star (z.1 0) * g0 + star (z.1 1) * g1 + hz
  refine ⟨⟨g, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
  · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hg
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg g) two_ne_zero).1 (by exact_mod_cast hg)
  · fin_cases i
    exacts [g0, g1]

theorem exists_frame_eq {a b : ℂ} (h : a * star a + b * star b = 1) :
    ∃ z, hopfFst z = a ∧ hopfSnd z = b := by
  have hr := two_mul_invSqrtTwo_sq
  have hI := Complex.I_sq
  have h0 : star (invSqrtTwo * (a + Complex.I * star b)) =
      invSqrtTwo * (star a - Complex.I * b) := by
    rw [star_mul', star_add, star_mul', star_star, star_invSqrtTwo,
      show star Complex.I = -Complex.I from Complex.conj_I]
    ring
  have h1 : star (invSqrtTwo * (star a + Complex.I * b)) =
      invSqrtTwo * (a - Complex.I * star b) := by
    rw [star_mul', star_add, star_mul', star_star, star_invSqrtTwo,
      show star Complex.I = -Complex.I from Complex.conj_I]
    ring
  refine ⟨⟨!₂[invSqrtTwo * (a + Complex.I * star b), invSqrtTwo * (star a + Complex.I * b)], ?_⟩,
    ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj, ← Complex.star_def]
    refine (congrArg₂ (fun u v => invSqrtTwo * (a + Complex.I * star b) * u +
      invSqrtTwo * (star a + Complex.I * b) * v) h0 h1).trans ?_
    rw [Complex.ofReal_one]
    linear_combination (a * star a + b * star b) * hr + h -
      2 * invSqrtTwo ^ 2 * b * star b * hI
  · refine (congrArg (fun u => invSqrtTwo * (invSqrtTwo * (a + Complex.I * star b) + u))
      h1).trans ?_
    linear_combination a * hr
  · refine (congrArg (fun u => Complex.I * invSqrtTwo *
      (u - invSqrtTwo * (star a + Complex.I * b))) h0).trans ?_
    linear_combination b * hr - 2 * invSqrtTwo ^ 2 * b * hI

/-- The set `R` of the symmetric matrices `S` in `SU(3)` with `S₀₀` real and not negative. -/
def nonnegSet : Set SymmetricUnitary := {S | ∃ t : unitInterval, S.1.1 0 0 = (t : ℝ)}

theorem one_sub_sq_pos {t : unitInterval} (ht : t ≠ 1) : 0 < 1 - (t : ℝ) ^ 2 := by
  have h : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
  nlinarith [t.2.1]

/-- **The parametrization is onto**: a symmetric matrix with `S₀₀ = m(s)⁻² t` is of the form
`cylinderPoint t z s`. -/
theorem exists_cylinderPoint_eq {S : SymmetricUnitary} {t : unitInterval} {s : Cech.Seg}
    (h : S.1.1 0 0 = star (halfCircle s : ℂ) ^ 2 * (t : ℝ)) : ∃ z, cylinderPoint t z s = S := by
  have hm := Circle.mul_star_self (halfCircle s)
  have h0 := S.sum_mul_star 0 0
  rw [S.apply_comm 0 1, S.apply_comm 0 2, ite_eq_left rfl, h, star_mul', star_pow, star_star,
    show star (((t : ℝ) : ℂ)) = (t : ℝ) from Complex.conj_ofReal _] at h0
  have h1 : S.1.1 1 0 * star (S.1.1 1 0) + S.1.1 2 0 * star (S.1.1 2 0) = 1 - (t : ℝ) ^ 2 := by
    linear_combination h0 - (halfCircle s * star (halfCircle s : ℂ) + 1) * (t : ℝ) ^ 2 * hm
  by_cases ht : t = 1
  · subst ht
    have hS : S ∈ blockSet := by
      rw [mem_preimage_firstAxis]
      by_contra h'
      exact mul_star_add_ne_zero h' (h1.trans (by simp))
    obtain ⟨-, e2, e3⟩ := entries_of_mem_blockSet hS
    have h' : S.1.1 0 0 = star (halfCircle s : ℂ) ^ 2 := by simp [h]
    rw [h'] at e2
    obtain ⟨y, hy⟩ : ∃ y : ℝ, (y : ℂ) * Complex.I = star (halfCircle s : ℂ) * S.1.1 1 2 := by
      have h2 := Complex.re_add_im (star (halfCircle s : ℂ) * S.1.1 1 2)
      have h3 : star (star (halfCircle s : ℂ) * S.1.1 1 2) =
          -(star (halfCircle s : ℂ) * S.1.1 1 2) := by
        rw [star_mul', star_star, ← e2]
        linear_combination (-star (halfCircle s : ℂ) * S.1.1 1 2) * hm
      have h4 : (star (halfCircle s : ℂ) * S.1.1 1 2).re =
        -(star (halfCircle s : ℂ) * S.1.1 1 2).re := congrArg Complex.re h3
      rw [self_eq_neg.1 h4, Complex.ofReal_zero, zero_add] at h2
      exact ⟨_, h2⟩
    obtain ⟨z, hz1, hz2⟩ := exists_hopf_eq (u := star (halfCircle s : ℂ) * S.1.1 1 1) (y := y) (by
      rw [star_mul', star_star]
      linear_combination e3 + S.1.1 1 1 * star (S.1.1 1 1) * hm + S.1.1 1 2 * e2 -
        (y * Complex.I + star (halfCircle s : ℂ) * S.1.1 1 2) * hy + (y : ℂ) ^ 2 * Complex.I_sq)
    obtain ⟨h1, h2, h3⟩ := cylinderPoint_one z s
    refine ⟨z, eq_of_mem_blockSet h1 hS ?_ ?_ ?_⟩
    · rw [cylinderPoint_zero_zero, h]
    · rw [h2, hz1]
      linear_combination S.1.1 1 1 * hm
    · rw [h3, hz2, hy]
      linear_combination S.1.1 1 2 * hm
  · have hb := sqrt_one_sub_sq t
    have hb0 : ((√(1 - (t : ℝ) ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_sub_sq_pos ht)).ne'
    have hbs : star ((√(1 - (t : ℝ) ^ 2) : ℝ) : ℂ) = (√(1 - (t : ℝ) ^ 2) : ℝ) :=
      Complex.conj_ofReal _
    have hn := Circle.mul_star_self (quarterCircle s)
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    have hI2 := Complex.I_sq
    have e1 := cylinderPoint_one_zero t
    have e2 := cylinderPoint_two_zero t
    generalize ((√(1 - (t : ℝ) ^ 2) : ℝ) : ℂ) = b at hb hb0 hbs e1 e2
    obtain ⟨z, hz1, hz2⟩ := exists_frame_eq (a := -Complex.I * quarterCircle s * S.1.1 1 0 / b)
      (b := -Complex.I * quarterCircle s * S.1.1 2 0 / b) (by
        simp only [star_div₀, star_mul', star_neg, hbs, hI, neg_neg]
        field_simp
        linear_combination -(S.1.1 1 0 * star (S.1.1 1 0) + S.1.1 2 0 * star (S.1.1 2 0)) *
          (Complex.I ^ 2 * hn + hI2) + h1 - hb)
    replace e1 : (cylinderPoint t z s).1.1 1 0 = S.1.1 1 0 := by
      rw [e1, hz1]
      field_simp
      linear_combination -S.1.1 1 0 * (Complex.I ^ 2 * hn + hI2)
    replace e2 : (cylinderPoint t z s).1.1 2 0 = S.1.1 2 0 := by
      rw [e2, hz2]
      field_simp
      linear_combination -S.1.1 2 0 * (Complex.I ^ 2 * hn + hI2)
    have h2 : ¬ (S.1.1 1 0 = 0 ∧ S.1.1 2 0 = 0) := fun h' => hb0 (by
      rw [h'.1, h'.2] at h1
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hb - h1))
    refine ⟨z, (injOn_symmetricColumn (fun hS => h2 ((mem_preimage_firstAxis _).1 hS))
      (fun hS => h2 (by rw [← e1, ← e2]; exact (mem_preimage_firstAxis _).1 hS))
      (Subtype.ext (WithLp.ofLp_injective 2 (funext fun i => ?_)))).symm⟩
    rw [column_apply, column_apply]
    fin_cases i
    exacts [h.trans (cylinderPoint_zero_zero t z s).symm, e1.symm, e2.symm]

theorem norm_star_halfCircle_mul (s : Cech.Seg) (t : unitInterval) :
    ‖star (halfCircle s : ℂ) ^ 2 * (t : ℝ)‖ = t := by
  rw [norm_mul, norm_pow, norm_star, Circle.norm_coe, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg t.2.1]

theorem exists_cylinderPoint (S : SymmetricUnitary) : ∃ t z s, cylinderPoint t z s = S := by
  have h0 := S.sum_mul_star 0 0
  rw [S.apply_comm 0 1, S.apply_comm 0 2, ite_eq_left rfl] at h0
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h0
  have h1 : ‖S.1.1 0 0‖ ^ 2 + ‖S.1.1 1 0‖ ^ 2 + ‖S.1.1 2 0‖ ^ 2 = 1 := by exact_mod_cast h0
  have h2 : ‖S.1.1 0 0‖ ≤ 1 := by
    nlinarith [sq_nonneg ‖S.1.1 1 0‖, sq_nonneg ‖S.1.1 2 0‖, norm_nonneg (S.1.1 0 0)]
  obtain ⟨s, hs⟩ := exists_halfCircle_eq (a := Complex.exp (Complex.arg (S.1.1 0 0) * Complex.I))
    (by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one])
  obtain ⟨z, hz⟩ := exists_cylinderPoint_eq (S := S) (t := ⟨‖S.1.1 0 0‖, norm_nonneg _, h2⟩)
    (s := s) (by rw [hs, mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I _).symm)
  exact ⟨_, z, s, hz⟩

/-- **The points that go to `R`** are those with `t = 0` or `s = ±1`. -/
theorem cylinderPoint_mem_nonnegSet (t : unitInterval) (z : UnitVectorTwo) (s : Cech.Seg) :
    cylinderPoint t z s ∈ nonnegSet ↔ |(s : ℝ)| = 1 ∨ t = 0 := by
  constructor
  · rintro ⟨t', h⟩
    rw [cylinderPoint_zero_zero] at h
    by_cases ht : t = 0
    · exact Or.inr ht
    · have h1 := congrArg norm h
      rw [norm_star_halfCircle_mul, Complex.norm_real, Real.norm_of_nonneg t'.2.1] at h1
      have h2 : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => ht (Subtype.ext h)
      refine Or.inl ((star_halfCircle_sq_eq_one_iff s).1 (mul_right_cancel₀ h2 ?_))
      rw [h, one_mul, h1]
  · rintro (h | rfl)
    · exact ⟨t, by rw [cylinderPoint_zero_zero, (star_halfCircle_sq_eq_one_iff s).2 h, one_mul]⟩
    · exact ⟨0, by rw [cylinderPoint_zero_zero]; simp⟩

/-- **The identifications of the parametrization** for a fixed `s`. -/
theorem cylinderPoint_eq {t t' : unitInterval} {z z' : UnitVectorTwo} {s : Cech.Seg}
    (h : cylinderPoint t z s = cylinderPoint t' z' s) :
    t = t' ∧ (z = z' ∨ t = 1 ∧ ∃ g : Circle, g • z' = z) := by
  have h1 := congrArg (fun S : SymmetricUnitary => ‖S.1.1 0 0‖) h
  simp only [cylinderPoint_zero_zero, norm_star_halfCircle_mul] at h1
  obtain rfl : t = t' := Subtype.ext h1
  refine ⟨rfl, ?_⟩
  by_cases h3 : t = 1
  · subst h3
    exact Or.inr ⟨rfl, exists_smul_eq_of_cylinderPoint_eq h⟩
  · have h4 : star (quarterCircle s : ℂ) * ((√(1 - (t : ℝ) ^ 2) : ℝ) * Complex.I) ≠ 0 :=
      mul_ne_zero (star_ne_zero.2 (Circle.coe_ne_zero _)) (mul_ne_zero
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_sub_sq_pos h3)).ne') Complex.I_ne_zero)
    have h5 := congrArg (fun S : SymmetricUnitary => S.1.1 1 0) h
    have h6 := congrArg (fun S : SymmetricUnitary => S.1.1 2 0) h
    simp only [cylinderPoint_one_zero, cylinderPoint_two_zero] at h5 h6
    exact Or.inl (frame_injective (mul_left_cancel₀ h4 h5) (mul_left_cancel₀ h4 h6))

/-- The parameter `s` is determined for `t ≠ 0`, `s ≠ ±1`. -/
theorem segment_eq_of_cylinderPoint_eq {t t' : unitInterval} {z z' : UnitVectorTwo}
    {s s' : Cech.Seg} (hs : |(s : ℝ)| ≠ 1) (ht : t ≠ 0)
    (h : cylinderPoint t z s = cylinderPoint t' z' s') : s = s' := by
  have h0 := congrArg (fun S : SymmetricUnitary => S.1.1 0 0) h
  simp only [cylinderPoint_zero_zero] at h0
  have h1 := congrArg norm h0
  rw [norm_star_halfCircle_mul, norm_star_halfCircle_mul] at h1
  rw [← h1] at h0
  exact halfCircle_eq_iff (lt_of_le_of_ne (abs_le.2 s.2) hs)
    (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 fun h => ht (Subtype.ext h)) h0)

theorem continuous_cylinderPoint : Continuous fun p : unitInterval × UnitVectorTwo × Cech.Seg =>
    cylinderPoint p.1 p.2.1 p.2.2 := by
  have h1 : Continuous fun p : unitInterval × UnitVectorTwo × Cech.Seg =>
      hopfMatrix (quarterCircle p.2.2) p.2.1 := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have hn : Continuous fun p : unitInterval × UnitVectorTwo × Cech.Seg =>
        (quarterCircle p.2.2 : ℂ) := by
      unfold quarterCircle
      fun_prop
    have ha : Continuous fun p : unitInterval × UnitVectorTwo × Cech.Seg => hopfFst p.2.1 := by
      unfold hopfFst
      fun_prop
    have hb : Continuous fun p : unitInterval × UnitVectorTwo × Cech.Seg => hopfSnd p.2.1 := by
      unfold hopfSnd
      fun_prop
    fin_cases i <;> fin_cases j
    exacts [hn.star.pow 2, continuous_const, continuous_const, continuous_const, hn.mul ha,
      (hn.mul hb.star).neg, continuous_const, hn.mul hb, hn.mul ha.star]
  have h2 : Continuous fun p : unitInterval × UnitVectorTwo × Cech.Seg => (arcMatrix p.1).1 := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have ht : Continuous fun p : unitInterval × UnitVectorTwo × Cech.Seg =>
        ((p.1 : ℝ) : ℂ) := by fun_prop
    have hb : Continuous fun p : unitInterval × UnitVectorTwo × Cech.Seg =>
        ((√(1 - (p.1 : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by fun_prop
    fin_cases i <;> fin_cases j
    exacts [ht, hb, continuous_const, hb, ht, continuous_const, continuous_const,
      continuous_const, continuous_const]
  exact ((h1.mul h2).mul (continuous_specialUnitaryConj.comp h1).inv).subtype_mk _

end TopComb
