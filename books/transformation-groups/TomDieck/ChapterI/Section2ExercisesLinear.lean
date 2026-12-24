module

public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
public import TauCeti.LinearAlgebra.Matrix.Realify
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceModels
public import TopComb.TransformationGroups.HomogeneousExamples.Basic
public import TopComb.TransformationGroups.OrbitSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Chapter I, Section 2: exercises on orthogonal groups

Exercises 12, 14 and 15 of (2.19) in Chapter I of T. tom Dieck, *Transformation Groups* (p. 21).

The orthogonal group `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`, which acts on
`EuclideanSpace ℝ (Fin n)` by multiplication of matrices and columns; `SO(3)` is
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`. The subgroup `O(m)` of `O(k + m)` of the matrices `1 ⊕ B`
is the range of `TauCeti.UnitaryGroup.fromBlocksOne ℝ k m`.
-/

@[expose] public section

open Set Topology MulAction Matrix

namespace TomDieck

/-! ### Exercise 12: the conjugacy classes of `SO(3)` -/

section SpecialOrthogonalThree

/-- The matrix with first column and first row `e₀` and the block `(a, -c; c, a)`. -/
def axisRotation (a c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, a, -c; 0, c, a]

theorem axisRotation_mem {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) :
    axisRotation a c ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith
  · rw [axisRotation, det_fin_three]
    simp; linarith

/-- An element of `SO(3)` which fixes `e₀` is one of the matrices `axisRotation a c`. -/
theorem eq_axisRotation {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (h0 : Q *ᵥ Pi.single 0 1 = Pi.single 0 1) :
    Q = axisRotation (Q 1 1) (Q 2 1) ∧ Q 1 1 ^ 2 + Q 2 1 ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 hQ
  have hc : ∀ i, Q i 0 = (Pi.single 0 1 : Fin 3 → ℝ) i := fun i => by
    rw [← h0]; simp
  have c0 : Q 0 0 = 1 := by simpa using hc 0
  have c1 : Q 1 0 = 0 := by simpa using hc 1
  have c2 : Q 2 0 = 0 := by simpa using hc 2
  have ho : ∀ i j, Q 0 i * Q 0 j + Q 1 i * Q 1 j + Q 2 i * Q 2 j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    rw [← (mem_orthogonalGroup_iff' _ _).1 h1]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  have r1 : Q 0 1 = 0 := by simpa [c0, c1, c2] using ho 0 1
  have r2 : Q 0 2 = 0 := by simpa [c0, c1, c2] using ho 0 2
  have h11 : Q 1 1 ^ 2 + Q 2 1 ^ 2 = 1 := by have := ho 1 1; simp [r1] at this; linarith
  have h22 : Q 1 2 ^ 2 + Q 2 2 ^ 2 = 1 := by have := ho 2 2; simp [r2] at this; linarith
  have hd : Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1 = 1 := by
    rw [det_fin_three] at h2; simp only [c0, c1, c2, r1, r2] at h2; linarith
  have hs : (Q 1 1 - Q 2 2) ^ 2 + (Q 1 2 + Q 2 1) ^ 2 = 0 := by linarith
  have e1 : Q 1 1 - Q 2 2 = 0 := by nlinarith [sq_nonneg (Q 1 1 - Q 2 2), sq_nonneg (Q 1 2 + Q 2 1)]
  have e2 : Q 1 2 + Q 2 1 = 0 := by nlinarith [sq_nonneg (Q 1 1 - Q 2 2), sq_nonneg (Q 1 2 + Q 2 1)]
  refine ⟨?_, h11⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotation, c0, c1, c2, r1, r2] <;> linarith

/-- For every unit vector `u` of `ℝ³` there is an element of `SO(3)` which maps `e₀` to `u`. -/
theorem exists_mem_specialOrthogonalGroup_mulVec {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∃ P ∈ specialOrthogonalGroup (Fin 3) ℝ, P *ᵥ Pi.single 0 1 = u.ofLp := by
  have hON : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => u) := by
    constructor
    · intro i; exact hu
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hON.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = u := hb 0 rfl
  let P : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => b j i
  have hP : P ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [Matrix.one_apply, ← this, PiLp.inner_apply]
    simp [P, Matrix.mul_apply, mul_comm]
  have hdet : P.det * P.det = 1 := by
    have := congrArg det ((mem_orthogonalGroup_iff' _ _).1 hP)
    rwa [det_mul, det_transpose, det_one] at this
  have hPe : P *ᵥ Pi.single 0 1 = u.ofLp := by
    funext i
    have : P i 0 = u.ofLp i := by rw [← hb0]; rfl
    simpa using this
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, P.det]
  have hS : S ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Matrix.diagonal, hdet]
  refine ⟨P * S, mem_specialOrthogonalGroup_iff.2 ⟨mul_mem hP hS, ?_⟩, ?_⟩
  · rw [det_mul, det_diagonal]; simp [Fin.prod_univ_three, hdet]
  · rw [← mulVec_mulVec, ← hPe]
    congr 1
    funext i
    fin_cases i <;> simp [S, Matrix.diagonal]

/-- Every element of `SO(3)` has a fixed unit vector. -/
theorem exists_norm_eq_one_mulVec_eq {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ A *ᵥ u.ofLp = u.ofLp := by
  obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 hA
  have h0 : (A - 1).det = 0 := by
    have e1 : (A - 1)ᵀ * A = 1 - A := by
      rw [transpose_sub, transpose_one, sub_mul, (mem_orthogonalGroup_iff' _ _).1 h1, one_mul]
    have e2 := congrArg det e1
    rw [det_mul, det_transpose, h2, mul_one, ← neg_sub A 1, det_neg] at e2
    simp only [Fintype.card_fin] at e2
    linarith
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hAv
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
  refine ⟨‖w‖⁻¹ • w, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)], ?_⟩
  change A *ᵥ (‖w‖⁻¹ • v) = ‖w‖⁻¹ • v
  rw [mulVec_smul, hAv]

/-- Every element of `SO(3)` is conjugate in `SO(3)` to a matrix `axisRotation a c` with `c ≥ 0`. -/
theorem exists_isConj_axisRotation (A : specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ (a c : ℝ) (h : a ^ 2 + c ^ 2 = 1),
      0 ≤ c ∧ IsConj A ⟨axisRotation a c, axisRotation_mem h⟩ := by
  obtain ⟨u, hu, hAu⟩ := exists_norm_eq_one_mulVec_eq A.2
  obtain ⟨P, hP, hPu⟩ := exists_mem_specialOrthogonalGroup_mulVec hu
  let g : specialOrthogonalGroup (Fin 3) ℝ := ⟨P, hP⟩
  let Q : specialOrthogonalGroup (Fin 3) ℝ := g⁻¹ * A * g
  have hQ0 : Q.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    have h1 : (g⁻¹ * g).1 *ᵥ (Pi.single 0 1 : Fin 3 → ℝ) = Pi.single 0 1 := by
      rw [inv_mul_cancel]; exact one_mulVec _
    change (g⁻¹.1 * A.1 * P) *ᵥ _ = _
    rw [← mulVec_mulVec, hPu, ← mulVec_mulVec, hAu, ← hPu, mulVec_mulVec]
    exact h1
  obtain ⟨hQ, hac⟩ := eq_axisRotation Q.2 hQ0
  have hconj : IsConj A ⟨axisRotation (Q.1 1 1) (Q.1 2 1), axisRotation_mem hac⟩ :=
    isConj_iff.2 ⟨g⁻¹, by rw [inv_inv]; exact Subtype.ext hQ⟩
  obtain hc | hc := le_total 0 (Q.1 2 1)
  · exact ⟨_, _, hac, hc, hconj⟩
  · refine ⟨Q.1 1 1, -Q.1 2 1, by rw [neg_sq]; exact hac, by linarith, hconj.trans ?_⟩
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
    have hF : F ∈ specialOrthogonalGroup (Fin 3) ℝ := by
      rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [F, det_fin_three]
    refine isConj_iff.2 ⟨⟨F, hF⟩, mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)⟩
    change F * axisRotation _ _ = axisRotation _ _ * F
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, axisRotation, Matrix.mul_apply, Fin.sum_univ_three]

theorem trace_axisRotation (a c : ℝ) : (axisRotation a c).trace = 1 + 2 * a := by
  simp [axisRotation, trace_fin_three]; ring

theorem trace_eq_of_isConj {A B : specialOrthogonalGroup (Fin 3) ℝ} (h : IsConj A B) :
    A.1.trace = B.1.trace := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  change _ = (g.1 * A.1 * g⁻¹.1).trace
  rw [trace_mul_comm, ← Matrix.mul_assoc]
  have : g⁻¹.1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  rw [this, Matrix.one_mul]

/-- Two elements of `SO(3)` are conjugate if and only if they have the same trace. -/
theorem isConj_iff_trace_eq {A B : specialOrthogonalGroup (Fin 3) ℝ} :
    IsConj A B ↔ A.1.trace = B.1.trace := by
  refine ⟨trace_eq_of_isConj, fun h => ?_⟩
  obtain ⟨a, c, hac, hc, hA⟩ := exists_isConj_axisRotation A
  obtain ⟨a', c', hac', hc', hB⟩ := exists_isConj_axisRotation B
  rw [trace_eq_of_isConj hA, trace_eq_of_isConj hB, trace_axisRotation, trace_axisRotation] at h
  obtain rfl : a = a' := by linarith
  obtain rfl : c = c' := (sq_eq_sq₀ hc hc').1 (by linarith)
  exact hA.trans hB.symm

/-- **Exercise I.(2.19).12** (p. 21). The space of conjugacy classes of `SO(3)` is a closed
interval: the trace induces a homeomorphism `Conj(SO(3)) ≅ [-1, 3]`. -/
theorem exercise_I_2_19_12 :
    ∃ e : orbitRel.Quotient (ConjAct (specialOrthogonalGroup (Fin 3) ℝ))
        (specialOrthogonalGroup (Fin 3) ℝ) ≃ₜ Icc (-1 : ℝ) 3,
      ∀ A : specialOrthogonalGroup (Fin 3) ℝ, (e (Quotient.mk _ A) : ℝ) = A.1.trace := by
  let f : specialOrthogonalGroup (Fin 3) ℝ → Icc (-1 : ℝ) 3 := fun A => ⟨A.1.trace, by
    obtain ⟨a, c, hac, -, hA⟩ := exists_isConj_axisRotation A
    rw [trace_eq_of_isConj hA, trace_axisRotation]
    constructor <;> nlinarith [sq_nonneg c]⟩
  have hf : Continuous f := (continuous_subtype_val.matrix_trace).subtype_mk _
  have hs : Function.Surjective f := fun t => by
    have ht : ((t.1 - 1) / 2) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
    refine ⟨⟨axisRotation ((t.1 - 1) / 2) √(1 - ((t.1 - 1) / 2) ^ 2), axisRotation_mem ?_⟩,
      Subtype.ext ?_⟩
    · rw [Real.sq_sqrt (by linarith)]; ring
    · change (axisRotation _ _).trace = _
      rw [trace_axisRotation]; ring
  exact ⟨TopComb.orbitSpaceHomeomorph f (hf.isClosedMap.isQuotientMap hf hs) fun A B => by
    rw [ConjAct.mem_orbit_conjAct, isConj_iff_trace_eq, Subtype.ext_iff], fun _ => rfl⟩

end SpecialOrthogonalThree

/-! ### Exercise 14: orthogonal complex structures -/

section ComplexStructures

variable {n : ℕ}

/-- The space of the orthogonal complex structures on `ℝ²ⁿ`: the elements `J ∈ O(2n)` with
`J² = -1`. The coordinates of `ℝ²ⁿ` are indexed by two copies of `{1, …, n}`. -/
abbrev OrthogonalComplexStructure (n : ℕ) : Type :=
  {J : orthogonalGroup (Fin n ⊕ Fin n) ℝ // J.1 * J.1 = -1}

/-- The action `(A, J) ↦ A J A⁻¹` of `O(2n)` on the space of orthogonal complex structures. -/
noncomputable abbrev complexStructureMulAction (n : ℕ) :
    MulAction (orthogonalGroup (Fin n ⊕ Fin n) ℝ) (OrthogonalComplexStructure n) where
  smul A J := ⟨A * J.1 * A⁻¹, by
    have h : (A * J.1 * A⁻¹) * (A * J.1 * A⁻¹) = A * (J.1 * J.1) * A⁻¹ := by group
    change ((A * J.1 * A⁻¹) * (A * J.1 * A⁻¹)).1 = -1
    rw [h]
    change A.1 * (J.1.1 * J.1.1) * A⁻¹.1 = -1
    rw [J.2, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
    exact congrArg (- ·) (congrArg Subtype.val (mul_inv_cancel A))⟩
  one_smul J := Subtype.ext (by change 1 * J.1 * 1⁻¹ = J.1; group)
  mul_smul A B J := Subtype.ext (by
    change A * B * J.1 * (A * B)⁻¹ = A * (B * J.1 * B⁻¹) * A⁻¹; group)

/-- The standard complex structure of `ℝ²ⁿ`, the multiplication by `i` on `ℂⁿ`. -/
def standardComplexStructure (n : ℕ) : OrthogonalComplexStructure n :=
  ⟨⟨fromBlocks 0 (-1) 1 0, by
    rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
    simp⟩, by
    change fromBlocks 0 (-1) 1 0 * fromBlocks 0 (-1) 1 0 = -1
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
    simp⟩

theorem orthogonal_mulVec_dotProduct {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A ∈ orthogonalGroup m ℝ) (x y : m → ℝ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).1 hA,
    one_mulVec]

/-- For an orthogonal complex structure `J` and `k ≤ n` there are vectors `v₁, …, v_k` such that
`v₁, …, v_k, J v₁, …, J v_k` are orthonormal. -/
theorem exists_complexFrame (J : OrthogonalComplexStructure n) (k : ℕ) (hk : k ≤ n) :
    ∃ v : Fin k → Fin n ⊕ Fin n → ℝ, ∀ i j, v i ⬝ᵥ v j = (if i = j then 1 else 0) ∧
      v i ⬝ᵥ (J.1.1 *ᵥ v j) = 0 := by
  have hJJ : ∀ x, J.1.1 *ᵥ (J.1.1 *ᵥ x) = -x := fun x => by
    rw [mulVec_mulVec, J.2, neg_mulVec, one_mulVec]
  have hskew : ∀ x y, x ⬝ᵥ (J.1.1 *ᵥ y) = -((J.1.1 *ᵥ x) ⬝ᵥ y) := fun x y => by
    rw [← orthogonal_mulVec_dotProduct J.1.2 x, hJJ, dotProduct_neg]
  induction k with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih (by omega)
    let L : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin k ⊕ Fin k → ℝ) :=
      (Matrix.of (Sum.elim v fun i => J.1.1 *ᵥ v i)).mulVecLin
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp; omega))
    have hw1 : ∀ i, v i ⬝ᵥ w = 0 := fun i => congrFun (LinearMap.mem_ker.1 hw) (.inl i)
    have hw2 : ∀ i, (J.1.1 *ᵥ v i) ⬝ᵥ w = 0 := fun i =>
      congrFun (LinearMap.mem_ker.1 hw) (.inr i)
    have hpos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
      fun h => hw0 (dotProduct_self_eq_zero.1 h.symm)
    let u : Fin n ⊕ Fin n → ℝ := (√(w ⬝ᵥ w))⁻¹ • w
    have hu : u ⬝ᵥ u = 1 := by
      simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hu1 : ∀ i, v i ⬝ᵥ u = 0 := fun i => by simp [u, dotProduct_smul, hw1]
    have hu2 : ∀ i, (J.1.1 *ᵥ v i) ⬝ᵥ u = 0 := fun i => by simp [u, dotProduct_smul, hw2]
    have hu3 : u ⬝ᵥ (J.1.1 *ᵥ u) = 0 := by
      have := hskew u u
      rw [dotProduct_comm (J.1.1 *ᵥ u)] at this
      linarith
    refine ⟨Fin.snoc v u, fun i j => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [hu, hu3]
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j).ne', ite_false]
        exact ⟨by rw [dotProduct_comm, hu1], by rw [dotProduct_comm, hu2]⟩
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last i).ne, ite_false]
        exact ⟨hu1 i, by rw [hskew, hu2, neg_zero]⟩
      | cast j =>
        simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        exact hv i j

/-- Every orthogonal complex structure is conjugate to the standard one. -/
theorem exists_mul_standardComplexStructure (J : OrthogonalComplexStructure n) :
    ∃ P : orthogonalGroup (Fin n ⊕ Fin n) ℝ, P * (standardComplexStructure n).1 * P⁻¹ = J.1 := by
  obtain ⟨v, hv⟩ := exists_complexFrame J n le_rfl
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    .of fun x j => Sum.elim (fun i => v i x) (fun i => (J.1.1 *ᵥ v i) x) j
  have hP : P ∈ orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    have h : (Pᵀ * P) i j = (fun x => P x i) ⬝ᵥ fun x => P x j := rfl
    rw [h, Matrix.one_apply]
    obtain i | i := i <;> obtain j | j := j
    · simpa [P] using (hv i j).1
    · simpa [P] using (hv i j).2
    · have := (hv j i).2
      rw [dotProduct_comm] at this
      simpa [P] using this
    · have := (hv i j).1
      rw [← orthogonal_mulVec_dotProduct J.1.2] at this
      simpa [P] using this
  refine ⟨⟨P, hP⟩, mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)⟩
  change P * fromBlocks 0 (-1) 1 0 = J.1.1 * P
  ext x j
  have h : (J.1.1 * P) x j = (J.1.1 *ᵥ fun x => P x j) x := rfl
  rw [h, Matrix.mul_apply, Fintype.sum_sum_type]
  obtain j | j := j
  · simp [P, Matrix.one_apply]
  · have hJJ : J.1.1 *ᵥ (J.1.1 *ᵥ v j) = -v j := by
      rw [mulVec_mulVec, J.2, neg_mulVec, one_mulVec]
    have h1 : (fun x => P x (Sum.inr j)) = J.1.1 *ᵥ v j := rfl
    rw [h1, hJJ]
    simp [P, Matrix.one_apply]

theorem realify_mem_orthogonalGroup_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    A.realify ∈ orthogonalGroup (Fin n ⊕ Fin n) ℝ ↔ A ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_orthogonalGroup_iff', mem_unitaryGroup_iff', star_eq_conjTranspose,
    ← realify_conjTranspose, ← realify_mul, ← realify_one (𝕜 := ℂ), realify_inj]

/-- A matrix commutes with the standard complex structure if and only if it is complex linear. -/
theorem commute_standardComplexStructure_iff {B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    B * (standardComplexStructure n).1.1 = (standardComplexStructure n).1.1 * B ↔
      ∃ A : Matrix (Fin n) (Fin n) ℂ, A.realify = B := by
  change B * fromBlocks 0 (-1) 1 0 = fromBlocks 0 (-1) 1 0 * B ↔ _
  constructor
  · intro h
    rw [← fromBlocks_toBlocks B, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [mul_zero, mul_one, zero_mul, one_mul, zero_add, add_zero, Matrix.mul_neg,
      Matrix.neg_mul] at h
    refine ⟨.of fun i j => ⟨B.toBlocks₁₁ i j, B.toBlocks₂₁ i j⟩, ?_⟩
    conv_rhs => rw [← fromBlocks_toBlocks B, h.1, ← h.2.2.1]
    ext i j
    obtain i | i := i <;> obtain j | j := j <;> simp [h.2.2.1]
  · rintro ⟨A, rfl⟩
    ext i j
    obtain i | i := i <;> obtain j | j := j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- **Exercise I.(2.19).14** (p. 21). The action `(A, J) ↦ A J A⁻¹` of `O(2n)` on the space of the
orthogonal complex structures `J` on `ℝ²ⁿ` is continuous and transitive, and every isotropy group is
isomorphic to `U(n)` as a topological group. -/
theorem exercise_I_2_19_14 (n : ℕ) :
    letI := complexStructureMulAction n
    ContinuousSMul (orthogonalGroup (Fin n ⊕ Fin n) ℝ) (OrthogonalComplexStructure n) ∧
      IsPretransitive (orthogonalGroup (Fin n ⊕ Fin n) ℝ) (OrthogonalComplexStructure n) ∧
      Nonempty (OrthogonalComplexStructure n) ∧
      ∀ J : OrthogonalComplexStructure n,
        Nonempty (unitaryGroup (Fin n) ℂ ≃ₜ* stabilizer (orthogonalGroup (Fin n ⊕ Fin n) ℝ) J) := by
  let := complexStructureMulAction n
  have hpt : ∀ J, ∃ P : orthogonalGroup (Fin n ⊕ Fin n) ℝ, P • standardComplexStructure n = J :=
    fun J => (exists_mul_standardComplexStructure J).imp fun P h => Subtype.ext h
  refine ⟨⟨Continuous.subtype_mk (((continuous_fst.mul (continuous_subtype_val.comp
    continuous_snd))).mul continuous_fst.inv) _⟩, .of_orbit hpt, ⟨standardComplexStructure n⟩,
    fun J => ?_⟩
  obtain ⟨P, rfl⟩ := hpt J
  let φ₀ : unitaryGroup (Fin n) ℂ →* orthogonalGroup (Fin n ⊕ Fin n) ℝ :=
    { toFun := fun A => ⟨A.1.realify, realify_mem_orthogonalGroup_iff.2 A.2⟩
      map_one' := Subtype.ext realify_one
      map_mul' := fun A B => Subtype.ext (realify_mul _ _) }
  have hφ₀ : Continuous φ₀ := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun A : Matrix (Fin n) (Fin n) ℂ => A.realify :=
      (realifyLinearMap (Fin n) (Fin n) ℂ).continuous_of_finiteDimensional.congr
        realifyLinearMap_apply
    exact h.comp continuous_subtype_val
  have hmem : ∀ B : orthogonalGroup (Fin n ⊕ Fin n) ℝ,
      B ∈ stabilizer (orthogonalGroup (Fin n ⊕ Fin n) ℝ) (standardComplexStructure n) ↔
        B ∈ φ₀.range := by
    intro B
    have h1 : B • standardComplexStructure n = standardComplexStructure n ↔
        B * (standardComplexStructure n).1 = (standardComplexStructure n).1 * B :=
      Subtype.ext_iff.trans mul_inv_eq_iff_eq_mul
    rw [mem_stabilizer_iff, h1, Subtype.ext_iff]
    refine commute_standardComplexStructure_iff.trans ⟨?_, ?_⟩
    · rintro ⟨A, hA⟩
      exact ⟨⟨A, realify_mem_orthogonalGroup_iff.1 (hA ▸ B.2)⟩, Subtype.ext hA⟩
    · rintro ⟨A, rfl⟩
      exact ⟨A.1, rfl⟩
  let φ : unitaryGroup (Fin n) ℂ →* orthogonalGroup (Fin n ⊕ Fin n) ℝ :=
    (MulAut.conj P).toMonoidHom.comp φ₀
  have hφ : Continuous φ := (continuous_const.mul hφ₀).mul continuous_const
  have hrange : φ.range = stabilizer (orthogonalGroup (Fin n ⊕ Fin n) ℝ)
      (P • standardComplexStructure n) := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, MonoidHom.range_comp]
    exact congrArg _ (Subgroup.ext fun B => (hmem B).symm)
  have hinj : Function.Injective φ := (MulAut.conj P).injective.comp fun A B h =>
    Subtype.ext (realify_injective (congrArg Subtype.val h))
  let e : unitaryGroup (Fin n) ℂ ≃* stabilizer (orthogonalGroup (Fin n ⊕ Fin n) ℝ)
      (P • standardComplexStructure n) :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
  have he : Continuous e := hφ.subtype_mk _
  exact ⟨{ e with
    continuous_toFun := he
    continuous_invFun := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }⟩

end ComplexStructures

/-! ### Exercise 15: pairs of vectors -/

section Pairs

open TauCeti

variable {n : ℕ}

theorem orthogonalGroup_smul_inner (A : orthogonalGroup (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (A • x) (A • y) = inner ℝ x y :=
  mem_unitaryGroup_iff_inner_toEuclideanCLM.1 A.2 x y

/-- Let `(vᵢ)` be a family of vectors in `ℝᵏ⁺ᵐ` whose span has dimension `k`. The subgroup of the
elements of `O(k + m)` which fix all `vᵢ` is conjugate to the subgroup `O(m)` of the matrices
`1 ⊕ B`. -/
theorem exists_pointwiseStabilizer_eq_conj {k m : ℕ} {ι : Type*}
    (v : ι → EuclideanSpace ℝ (Fin (k + m)))
    (hk : Module.finrank ℝ (Submodule.span ℝ (range v)) = k) :
    ∃ P : orthogonalGroup (Fin (k + m)) ℝ, ∀ A : orthogonalGroup (Fin (k + m)) ℝ,
      (∀ i, A • v i = v i) ↔
        A ∈ (UnitaryGroup.fromBlocksOne ℝ k m).range.map (MulAut.conj P).toMonoidHom := by
  let _ := finiteOrthonormalFrame.unitaryMulAction ℝ k (k + m)
  let S := Submodule.span ℝ (range v)
  let b : OrthonormalBasis (Fin k) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hk)
  have hb : Orthonormal ℝ fun i => (b i : EuclideanSpace ℝ (Fin (k + m))) :=
    b.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  let f : finiteOrthonormalFrame ℝ k (k + m) :=
    ⟨fun i => (b i : EuclideanSpace ℝ (Fin (k + m))).ofLp, hb⟩
  obtain ⟨P, hP⟩ := finiteOrthonormalFrame.unitaryMap_standard_surjective (𝕜 := ℝ)
    (Nat.le_add_right k m) f
  have hP' : P • finiteOrthonormalFrame.standard ℝ (Nat.le_add_right k m) = f := hP
  refine ⟨P, fun A => ?_⟩
  rw [← TopComb.stabilizer_standardFrame, ← stabilizer_smul_eq_stabilizer_map_conj, hP',
    mem_stabilizer_iff]
  have hlin : ∀ (T : Set (EuclideanSpace ℝ (Fin (k + m)))), (∀ x ∈ T, A • x = x) →
      ∀ x ∈ Submodule.span ℝ T, A • x = x := fun T hT x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hT x hx
    | zero => exact smul_zero A
    | add x y _ _ hx hy => rw [smul_add, hx, hy]
    | smul c x _ hx => rw [smul_comm, hx]
  have hf : A • f = f ↔ ∀ i, A • (b i : EuclideanSpace ℝ (Fin (k + m))) = b i := by
    rw [Subtype.ext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    change (finiteOrthonormalFrame.unitaryMap A f).1 i = f.1 i ↔ _
    rw [finiteOrthonormalFrame.coe_unitaryMap]
    exact ⟨fun h => congrArg (WithLp.toLp 2) h, fun h => congrArg WithLp.ofLp h⟩
  rw [hf]
  constructor
  · intro h i
    exact hlin (range v) (by rintro _ ⟨i, rfl⟩; exact h i) _ (b i).2
  · intro h i
    have hv : v i ∈ Submodule.span ℝ (range fun i => (b i : EuclideanSpace ℝ (Fin (k + m)))) := by
      have h1 : (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : S) ∈ Submodule.span ℝ (range b) := by
        rw [← b.coe_toBasis, b.toBasis.span_eq]; trivial
      have h2 := Submodule.mem_map_of_mem (f := S.subtype) h1
      rw [Submodule.map_span, ← range_comp] at h2
      exact h2
    exact hlin _ (by rintro _ ⟨i, rfl⟩; exact h i) _ hv

theorem mem_stabilizer_pair_iff (A : orthogonalGroup (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    A ∈ stabilizer (orthogonalGroup (Fin n) ℝ) (x, y) ↔ ∀ i, A • ![x, y] i = ![x, y] i := by
  rw [mem_stabilizer_iff, Fin.forall_fin_two]
  exact Prod.ext_iff

/-- **Exercise I.(2.19).15** (p. 21), the isotropy groups. For the action `A (x, y) = (A x, A y)` of
`O(n)` on `ℝⁿ × ℝⁿ`, the isotropy group of `(x, y) ≠ (0, 0)` is conjugate to `O(n - 1)` if `x` and
`y` are linearly dependent, and to `O(n - 2)` if `x` and `y` are linearly independent; here `O(m)`
is the subgroup of the matrices `1 ⊕ B`. The isotropy group of `(0, 0)` is `O(n)`. -/
theorem exercise_I_2_19_15_isotropy (m : ℕ) :
    (∀ x y : EuclideanSpace ℝ (Fin (1 + m)), ¬ LinearIndependent ℝ ![x, y] → (x, y) ≠ (0, 0) →
        ∃ P : orthogonalGroup (Fin (1 + m)) ℝ,
          stabilizer (orthogonalGroup (Fin (1 + m)) ℝ) (x, y) =
            (UnitaryGroup.fromBlocksOne ℝ 1 m).range.map (MulAut.conj P).toMonoidHom) ∧
      (∀ x y : EuclideanSpace ℝ (Fin (2 + m)), LinearIndependent ℝ ![x, y] →
        ∃ P : orthogonalGroup (Fin (2 + m)) ℝ,
          stabilizer (orthogonalGroup (Fin (2 + m)) ℝ) (x, y) =
            (UnitaryGroup.fromBlocksOne ℝ 2 m).range.map (MulAut.conj P).toMonoidHom) ∧
      (∀ k, Nonempty (orthogonalGroup (Fin m) ℝ ≃ₜ* (UnitaryGroup.fromBlocksOne ℝ k m).range)) ∧
      stabilizer (orthogonalGroup (Fin m) ℝ)
        ((0, 0) : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) = ⊤ := by
  refine ⟨fun x y hxy h0 => ?_, fun x y hxy => ?_, fun k => ⟨TopComb.fromBlocksOneEquivRange ℝ k m⟩,
    eq_top_iff.2 fun A _ => Prod.ext (smul_zero A) (smul_zero A)⟩
  · have hle : Module.finrank ℝ (Submodule.span ℝ (range ![x, y])) ≤ 2 :=
      (finrank_range_le_card ![x, y]).trans (by simp)
    have h2 : Module.finrank ℝ (Submodule.span ℝ (range ![x, y])) ≠ 2 := fun h =>
      hxy (linearIndependent_iff_card_eq_finrank_span.2 ((Fintype.card_fin 2).trans h.symm))
    have h1 : Module.finrank ℝ (Submodule.span ℝ (range ![x, y])) ≠ 0 := fun h => by
      rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h
      exact h0 (Prod.ext (h _ ⟨0, rfl⟩) (h _ ⟨1, rfl⟩))
    obtain ⟨P, hP⟩ := exists_pointwiseStabilizer_eq_conj ![x, y] (by omega)
    exact ⟨P, Subgroup.ext fun A => (mem_stabilizer_pair_iff A x y).trans (hP A)⟩
  · obtain ⟨P, hP⟩ := exists_pointwiseStabilizer_eq_conj ![x, y]
      (by simpa using finrank_span_eq_card hxy)
    exact ⟨P, Subgroup.ext fun A => (mem_stabilizer_pair_iff A x y).trans (hP A)⟩

/-- **Exercise I.(2.19).15** (p. 21), the orbits. The pairs `(x, y)` and `(x', y')` belong to the
same orbit of `O(n)` if and only if `|x| = |x'|`, `|y| = |y'|` and `⟨x, y⟩ = ⟨x', y'⟩`. -/
theorem exercise_I_2_19_15_orbits (x y x' y' : EuclideanSpace ℝ (Fin n)) :
    (x, y) ∈ orbit (orthogonalGroup (Fin n) ℝ) (x', y') ↔
      ‖x‖ = ‖x'‖ ∧ ‖y‖ = ‖y'‖ ∧ inner ℝ x y = inner ℝ x' y' := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hA
    exact ⟨TopComb.norm_unitaryGroup_smul ℝ A x', TopComb.norm_unitaryGroup_smul ℝ A y',
      orthogonalGroup_smul_inner A x' y'⟩
  · rintro ⟨hx, hy, hxy⟩
    obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_inner_eq (𝕜 := ℝ) (v := ![x', y'])
      (w := ![x, y]) (by
        intro i j
        fin_cases i <;> fin_cases j
        · simp [hx]
        · simpa using hxy.symm
        · simpa [real_inner_comm] using hxy.symm
        · simp [hy])
    let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      e.toContinuousLinearEquiv.toContinuousLinearMap
    let B : Matrix (Fin n) (Fin n) ℝ := (toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm T
    have hB : toEuclideanCLM (𝕜 := ℝ) B = T := StarAlgEquiv.apply_symm_apply _ _
    have hBO : B ∈ orthogonalGroup (Fin n) ℝ :=
      mem_unitaryGroup_iff_inner_toEuclideanCLM.2 fun u w => by
        rw [hB]; exact e.inner_map_map u w
    refine ⟨⟨B, hBO⟩, Prod.ext ?_ ?_⟩
    · exact (congrArg (fun S : _ →L[ℝ] _ => S x') hB).trans (he 0)
    · exact (congrArg (fun S : _ →L[ℝ] _ => S y') hB).trans (he 1)

/-- **Exercise I.(2.19).15** (p. 21), the orbit space. For `n ≥ 2` the map
`(x, y) ↦ (|x|, |y|, ⟨x, y⟩)` induces a homeomorphism of the orbit space of the action of `O(n)` on
`ℝⁿ × ℝⁿ` with the subspace `{(r, s, t) | r ≥ 0, s ≥ 0, |t| ≤ r s}` of `ℝ³`. -/
theorem exercise_I_2_19_15_orbitSpace (hn : 2 ≤ n) :
    ∃ e : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ)
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
          {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ |p.2.2| ≤ p.1 * p.2.1},
      ∀ x y, (e (Quotient.mk _ (x, y))).1 = (‖x‖, ‖y‖, inner ℝ x y) := by
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ × ℝ × ℝ :=
    fun p => (‖p.1‖, ‖p.2‖, inner ℝ p.1 p.2)
  have hF : Continuous F := by fun_prop
  have hproper : IsProperMap F := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hF, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      R).of_isClosed_subset (hK.isClosed.preimage hF) fun p hp => ?_
    have h := hR _ hp
    rw [mem_closedBall_zero_iff]
    have h1 := (norm_fst_le (F p)).trans h
    have h2 := ((norm_fst_le (F p).2).trans (norm_snd_le (F p))).trans h
    exact max_le (by simpa [F] using h1) (by simpa [F] using h2)
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ |p.2.2| ≤ p.1 * p.2.1} := fun p =>
    ⟨F p, norm_nonneg _, norm_nonneg _, abs_real_inner_le_norm _ _⟩
  have hs : Function.Surjective f := by
    rintro ⟨⟨r, s, t⟩, hr, hs, ht⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨1, by omega⟩ 1
    have h00 : inner ℝ e₀ e₀ = (1 : ℝ) := by simp [e₀]
    have h11 : inner ℝ e₁ e₁ = (1 : ℝ) := by simp [e₁]
    have h01 : inner ℝ e₀ e₁ = (0 : ℝ) := by
      have h := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2
        (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp)
      simpa only [EuclideanSpace.basisFun_apply] using h
    have h10 : inner ℝ e₁ e₀ = (0 : ℝ) := by rw [real_inner_comm]; exact h01
    simp only at hr hs ht
    -- `y = a e₀ + b e₁` with `r a = t` and `a² + b² = s²`
    obtain ⟨a, b, hat, hab⟩ : ∃ a b : ℝ, r * a = t ∧ a ^ 2 + b ^ 2 = s ^ 2 := by
      obtain rfl | hr0 := hr.eq_or_lt
      · refine ⟨s, 0, ?_, by ring⟩
        rw [zero_mul] at ht ⊢
        exact (abs_eq_zero.1 (le_antisymm ht (abs_nonneg t))).symm
      · have h1 : (t / r) ^ 2 ≤ s ^ 2 := by
          rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow, mul_comm s, ← sq_abs t]
          exact pow_le_pow_left₀ (abs_nonneg t) ht 2
        exact ⟨t / r, √(s ^ 2 - (t / r) ^ 2), mul_div_cancel₀ t hr0.ne',
          by rw [Real.sq_sqrt (by linarith)]; ring⟩
    refine ⟨(r • e₀, a • e₀ + b • e₁), Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · change ‖r • e₀‖ = r
      rw [norm_smul, Real.norm_of_nonneg hr]; simp [e₀]
    · change ‖a • e₀ + b • e₁‖ = s
      rw [← sq_eq_sq₀ (norm_nonneg _) hs, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h00,
        h11, h01, h10]
      linarith
    · change inner ℝ (r • e₀) (a • e₀ + b • e₁) = t
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, h00, h01]
      linarith
  have hq : IsQuotientMap f :=
    (hproper.isClosedMap.codRestrict _).isQuotientMap (hF.subtype_mk _) hs
  exact ⟨TopComb.orbitSpaceHomeomorph f hq fun p q => by
    rw [Subtype.ext_iff, Prod.ext_iff, Prod.ext_iff]
    exact (exercise_I_2_19_15_orbits p.1 p.2 q.1 q.2).symm, fun _ _ => rfl⟩

end Pairs

end TomDieck
