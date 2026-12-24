module

public import TopComb.KTheory.IsolatedFixedPoints.DiskLines
public import TopComb.KTheory.IsolatedFixedPoints.CliffordMatrices

/-!
# The projection family of a tube

Let `C` and `Ω` be matrices with `C² = β`, `Ω² = 1` and `Ω C = - C Ω`, and let `P = (1 + Ω) / 2`.
For a real number `a` with `n = β + a² ≠ 0` we define an idempotent matrix
`TopComb.tubeIdem C Ω a n` on the double of the ambient space, the projection onto the vectors
`(t + C s, a s)` with `P t = t` and `P s = s`. For `a = 0` it is the projection onto the first
summand. With the Clifford matrices of the normal vectors of a submanifold and the gradings given by
its tangent spaces this is a family of projections on a tube which is constant near the boundary of
the tube.

Over the disk with centre `c` and radius `δ` in the plane, with the Clifford matrices
`1 ⊗ (0 z̄; z 0)` and the grading `ω ⊗ σ₃`, the class of the family is `[2 H] + ([H⁺] - [H⁻]) b`,
where `H⁺` and `H⁻` are the eigenspaces of `ω` and `b` is the Bott class
(`TopComb.exists_localTube`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Matrix Complex
open scoped ComplexConjugate Kronecker Classical

namespace TopComb

open BurnsideRing IdemRep Clifford
open KTheory (Sphere2)

universe u v

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix with the blocks `A, B; C, D`. -/
def tubeBlock (A B C D : Matrix ι ι ℂ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.of fun p q ↦ (!![A, B; C, D] p.2 q.2) p.1 q.1

omit [DecidableEq ι] in
theorem tubeBlock_mul (A B C D A' B' C' D' : Matrix ι ι ℂ) :
    tubeBlock A B C D * tubeBlock A' B' C' D' =
      tubeBlock (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, tubeBlock, Fintype.sum_prod_type_right, Fin.sum_univ_two,
    Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem kronecker_one_eq_tubeBlock (D : Matrix ι ι ℂ) :
    D ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = tubeBlock D 0 0 D := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [tubeBlock]

/-- The projection `(1 + Ω) / 2`. -/
def halfProj (Ω : Matrix ι ι ℂ) : Matrix ι ι ℂ := (2⁻¹ : ℂ) • (1 + Ω)

theorem halfProj_mul_self {Ω : Matrix ι ι ℂ} (h : Ω * Ω = 1) :
    halfProj Ω * halfProj Ω = halfProj Ω := by
  rw [halfProj, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  module

theorem halfProj_mul {C Ω : Matrix ι ι ℂ} (h : Ω * C = -(C * Ω)) :
    halfProj Ω * C = C - C * halfProj Ω := by
  rw [halfProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h, Matrix.one_mul,
    Matrix.mul_one]
  module

/-- **The projection of a tube.** -/
def tubeIdem (C Ω : Matrix ι ι ℂ) (a n : ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  tubeBlock (((1 - a ^ 2 / n : ℝ) : ℂ) • 1 + ((a ^ 2 / n : ℝ) : ℂ) • halfProj Ω)
    (((a / n : ℝ) : ℂ) • (C * halfProj Ω)) (((a / n : ℝ) : ℂ) • (halfProj Ω * C))
    (((a ^ 2 / n : ℝ) : ℂ) • halfProj Ω)

theorem tubeIdem_mul_self {C Ω : Matrix ι ι ℂ} {β a n : ℝ} (hC : C * C = (β : ℂ) • 1)
    (hΩ : Ω * Ω = 1) (h : Ω * C = -(C * Ω)) (hn : β + a ^ 2 = n) (hn0 : n ≠ 0) :
    tubeIdem C Ω a n * tubeIdem C Ω a n = tubeIdem C Ω a n := by
  have hP := halfProj_mul_self hΩ
  have hPC := halfProj_mul h
  set P := halfProj Ω with hP0
  have h1 : P * C * P = 0 := by rw [hPC, Matrix.sub_mul, Matrix.mul_assoc, hP, sub_self]
  have h2 : C * P * (P * C) = (β : ℂ) • (1 - P) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, hPC, Matrix.mul_sub, ← Matrix.mul_assoc, hC,
      Matrix.smul_mul, Matrix.one_mul, smul_sub]
  have h3 : P * C * (C * P) = (β : ℂ) • P := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hC, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hP]
  have h4 : P * (C * P) = 0 := by rw [← Matrix.mul_assoc, h1]
  have h5 : C * P * P = C * P := by rw [Matrix.mul_assoc, hP]
  have h6 : P * (P * C) = P * C := by rw [← Matrix.mul_assoc, hP]
  have hs1 : ((a / n : ℝ) : ℂ) * ((a / n : ℝ) : ℂ) * (β : ℂ) =
      ((a ^ 2 / n : ℝ) : ℂ) * ((1 - a ^ 2 / n : ℝ) : ℂ) := by
    norm_cast
    field_simp
    linear_combination a ^ 2 * hn
  have hs2 : ((1 - a ^ 2 / n : ℝ) : ℂ) = 1 - ((a ^ 2 / n : ℝ) : ℂ) := by push_cast; ring
  rw [hs2] at hs1
  rw [tubeIdem, tubeBlock_mul, ← hP0, hs2]
  generalize ((a / n : ℝ) : ℂ) = f at hs1 ⊢
  generalize ((a ^ 2 / n : ℝ) : ℂ) = e at hs1 ⊢
  have e1 : ((1 - e) • 1 + e • P) * ((1 - e) • 1 + e • P) + f • (C * P) * f • (P * C) =
      (1 - e) • 1 + e • P := by
    simp only [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      hP, h2, smul_smul, hs1]
    module
  have e2 : ((1 - e) • 1 + e • P) * f • (C * P) + f • (C * P) * e • P = f • (C * P) := by
    simp only [smul_mul_smul_comm, Matrix.add_mul, Matrix.one_mul, h4, h5, smul_zero]
    module
  have e3 : f • (P * C) * ((1 - e) • 1 + e • P) + e • P * f • (P * C) = f • (P * C) := by
    simp only [smul_mul_smul_comm, Matrix.mul_add, Matrix.mul_one, h1, h6, smul_zero]
    module
  have e4 : f • (P * C) * f • (C * P) + e • P * e • P = e • P := by
    simp only [smul_mul_smul_comm, h3, hP, smul_smul, hs1]
    module
  rw [e1, e2, e3, e4]

theorem tubeIdem_zero (C Ω : Matrix ι ι ℂ) (n : ℝ) :
    tubeIdem C Ω 0 n = (1 : Matrix ι ι ℂ) ⊗ₖ Matrix.single 0 0 1 := by
  rw [single_zero_eq]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [tubeIdem, tubeBlock]

/-- The projection of a tube of radius `δ` at a vector of length `r`. -/
def tubeAt (δ r : ℝ) (C Ω : Matrix ι ι ℂ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  tubeIdem C Ω (max 0 (δ - r)) (r ^ 2 + max 0 (δ - r) ^ 2)

theorem tubeAt_of_le {δ r : ℝ} (h : δ ≤ r) (C Ω : Matrix ι ι ℂ) :
    tubeAt δ r C Ω = 1 ⊗ₖ Matrix.single 0 0 1 := by
  rw [tubeAt, max_eq_left (sub_nonpos.2 h), tubeIdem_zero]

theorem tube_ne_zero {δ : ℝ} (hδ : 0 < δ) {r : ℝ} : r ^ 2 + max 0 (δ - r) ^ 2 ≠ 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [sub_zero, max_eq_right hδ.le]
    positivity
  · positivity

theorem tubeAt_mul_self {C Ω : Matrix ι ι ℂ} {δ r : ℝ} (hδ : 0 < δ)
    (hC : C * C = ((r ^ 2 : ℝ) : ℂ) • 1) (hΩ : Ω * Ω = 1) (h : Ω * C = -(C * Ω)) :
    tubeAt δ r C Ω * tubeAt δ r C Ω = tubeAt δ r C Ω :=
  tubeIdem_mul_self hC hΩ h rfl (tube_ne_zero hδ)

theorem conj_tubeIdem {D C C' Ω Ω' : Matrix ι ι ℂ} (hC : D * C = C' * D) (hΩ : D * Ω = Ω' * D)
    (a n : ℝ) : D ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) * tubeIdem C Ω a n =
      tubeIdem C' Ω' a n * D ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : D * halfProj Ω = halfProj Ω' * D := by
    rw [halfProj, halfProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hΩ,
      Matrix.one_mul, Matrix.mul_one]
  have h2 : D * (C * halfProj Ω) = C' * halfProj Ω' * D := by
    rw [← Matrix.mul_assoc, hC, Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have h3 : D * (halfProj Ω * C) = halfProj Ω' * C' * D := by
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, hC, Matrix.mul_assoc]
  rw [tubeIdem, tubeIdem, kronecker_one_eq_tubeBlock, tubeBlock_mul, tubeBlock_mul]
  congr 1 <;> simp [Matrix.mul_add, Matrix.add_mul, h1, h2, h3]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_tubeBlock {X : Type*} [TopologicalSpace X] {A B C D : X → Matrix ι ι ℂ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    Continuous fun x ↦ tubeBlock (A x) (B x) (C x) (D x) :=
  continuous_matrix fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
    fin_cases a <;> fin_cases b
    · exact hA.matrix_elem i j
    · exact hB.matrix_elem i j
    · exact hC.matrix_elem i j
    · exact hD.matrix_elem i j

/-- The projection of a tube depends continuously on the data. -/
theorem continuousOn_tubeIdem :
    ContinuousOn (fun p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ × ℝ ↦
      tubeIdem p.1.1 p.1.2 p.2.1 p.2.2) {p | p.2.2 ≠ 0} := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  let T := {p : (Matrix ι ι ℂ × Matrix ι ι ℂ) × ℝ × ℝ | p.2.2 ≠ 0}
  have h1 : Continuous fun p : T ↦ p.1.1.1 := continuous_subtype_val.fst.fst
  have h2 : Continuous fun p : T ↦ halfProj p.1.1.2 :=
    (continuous_const.add continuous_subtype_val.fst.snd).const_smul (2⁻¹ : ℂ)
  have h3 : Continuous fun p : T ↦ ((p.1.2.1 / p.1.2.2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ p.2)
  have h4 : Continuous fun p : T ↦ ((p.1.2.1 ^ 2 / p.1.2.2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ p.2)
  have h5 : Continuous fun p : T ↦ ((1 - p.1.2.1 ^ 2 / p.1.2.2 : ℝ) : ℂ) := by
    refine ((continuous_const (y := (1 : ℂ))).sub h4).congr fun p ↦ ?_
    rw [ofReal_sub, ofReal_one]
    rfl
  exact continuous_tubeBlock ((h5.smul continuous_const).add (h4.smul h2))
    (h3.smul (h1.matrix_mul h2)) (h3.smul (h2.matrix_mul h1)) (h4.smul h2)

theorem continuousOn_tubeAt {X : Type*} [TopologicalSpace X] {S : Set X} {δ : ℝ} (hδ : 0 < δ)
    {r : X → ℝ} {C Ω : X → Matrix ι ι ℂ} (hr : ContinuousOn r S) (hC : ContinuousOn C S)
    (hΩ : ContinuousOn Ω S) : ContinuousOn (fun x ↦ tubeAt δ (r x) (C x) (Ω x)) S := by
  have h1 : ContinuousOn (fun x ↦ max 0 (δ - r x)) S :=
    continuousOn_const.sup (continuousOn_const.sub hr)
  exact continuousOn_tubeIdem.comp (f := fun x ↦ ((C x, Ω x), max 0 (δ - r x),
    r x ^ 2 + max 0 (δ - r x) ^ 2)) ((hC.prodMk hΩ).prodMk (h1.prodMk ((hr.pow 2).add (h1.pow 2))))
      fun _ _ ↦ tube_ne_zero hδ

end Blocks

/-! ### The class over a disk -/

section Local

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The inclusion of `ℂ^ι ⊗ ℂ²` into `ℂ^ι ⊗ ℂ² ⊗ ℂ²` given by the vectors `e_{k + t} ⊗ e_k`. -/
def slot (t : Fin 2) : Matrix ((ι × Fin 2) × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1.1 = q.1 ∧ p.2 = q.2 ∧ p.1.2 = q.2 + t then 1 else 0

theorem slot_transpose_mul_slot (s t : Fin 2) :
    (slot s)ᵀ * slot t = if s = t then (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, slot, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp only [Fin.sum_univ_two]
  fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.one_apply]

theorem slot_mul_mul_transpose (t : Fin 2) (M : Matrix (ι × Fin 2) (ι × Fin 2) ℂ)
    (i j : ι) (a a' b b' : Fin 2) :
    (slot t * M * (slot t)ᵀ : Matrix ((ι × Fin 2) × Fin 2) ((ι × Fin 2) × Fin 2) ℂ)
      ((i, a), b) ((j, a'), b') =
      if a = b + t ∧ a' = b' + t then M (i, b) (j, b') else 0 := by
  simp only [Matrix.mul_apply, slot, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (j, b') (fun k _ hk ↦ ?_) (by simp),
    Finset.sum_eq_single (i, b) (fun k _ hk ↦ ?_) (by simp)]
  · by_cases h1 : a = b + t <;> by_cases h2 : a' = b' + t <;> simp [h1, h2]
  · rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2, -⟩
    exact hk (Prod.ext h1.symm h2.symm)
  · rw [ite_eq_right (fun h ↦ hk (Prod.ext h.1.symm h.2.1.symm)), mul_zero]

/-- **The projection of a tube over a disk in the plane**: for the Clifford matrix
`1 ⊗ (0 b̄; b 0)` and the grading `ω ⊗ σ₃` it is a direct sum of lines with
constant coefficients. -/
theorem tubeIdem_local (ω : Matrix ι ι ℂ) (b : ℂ) (a : ℝ) (h : ‖b‖ ^ 2 + a ^ 2 ≠ 0) :
    tubeIdem ((1 : Matrix ι ι ℂ) ⊗ₖ off b) (ω ⊗ₖ sigma) a (‖b‖ ^ 2 + a ^ 2) =
      slot 1 * (halfProj ω ⊗ₖ lineProj b a + halfProj (-ω) ⊗ₖ Matrix.single 0 0 1) * (slot 1)ᵀ +
      slot 0 * (halfProj ω ⊗ₖ Matrix.single 0 0 1 + halfProj (-ω) ⊗ₖ lineProj (conj b) a) *
        (slot 0)ᵀ := by
  have hn : ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  have h1 : ((1 - a ^ 2 / (‖b‖ ^ 2 + a ^ 2) : ℝ) : ℂ) =
      ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ * (b * conj b) := by
    rw [mul_conj_eq, ← ofReal_inv, ← ofReal_mul]
    congr 1
    field_simp
    ring
  have h2 : ((a ^ 2 / (‖b‖ ^ 2 + a ^ 2) : ℝ) : ℂ) =
      ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ * (a * a) := by
    push_cast
    ring
  have h3 : ((a / (‖b‖ ^ 2 + a ^ 2) : ℝ) : ℂ) = ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ * a := by
    push_cast
    ring
  have h4 : ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ * (b * conj b) + ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ * (a * a) =
      1 := by
    rw [← mul_add, mul_conj_eq]
    refine (congrArg _ ?_).trans (inv_mul_cancel₀ hn)
    push_cast
    ring
  have h5 : halfProj (ω ⊗ₖ sigma) =
      halfProj ω ⊗ₖ !![1, 0; 0, 0] + halfProj (-ω) ⊗ₖ !![0, 0; 0, 1] := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases a <;> fin_cases b <;> simp [halfProj, sigma, Matrix.one_apply, mul_add]
  have h6 (i j : ι) : (1 : Matrix ι ι ℂ) i j = halfProj ω i j + halfProj (-ω) i j := by
    simp only [halfProj, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [single_zero_eq]
  unfold tubeIdem lineProj
  rw [norm_conj, h1, h2, h3]
  generalize ((‖b‖ ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ = m at h4 ⊢
  have h7 : ((1 : Matrix ι ι ℂ) ⊗ₖ off b) * halfProj (ω ⊗ₖ sigma) =
      halfProj ω ⊗ₖ !![0, 0; b, 0] + halfProj (-ω) ⊗ₖ !![0, conj b; 0, 0] := by
    rw [h5, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]
    congr 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [off]
  have h8 : halfProj (ω ⊗ₖ sigma) * ((1 : Matrix ι ι ℂ) ⊗ₖ off b) =
      halfProj ω ⊗ₖ !![0, conj b; 0, 0] + halfProj (-ω) ⊗ₖ !![0, 0; b, 0] := by
    rw [h5, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_one]
    congr 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [off]
  rw [h7, h8, h5]
  ext ⟨⟨i, x⟩, y⟩ ⟨⟨j, x'⟩, y'⟩
  rw [Matrix.add_apply, slot_mul_mul_transpose, slot_mul_mul_transpose]
  have h9 (x : Fin 2) : (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) (i, x) (j, x) =
      halfProj ω i j + halfProj (-ω) i j := by
    rw [← h6, Matrix.one_apply, Matrix.one_apply]
    simp
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;> simp [tubeBlock, h9]
  · linear_combination halfProj ω i j * h4
  · ring
  · ring
  · ring
  · ring
  · linear_combination halfProj (-ω) i j * h4
  · ring
  · ring

theorem slot_mul_mul_transpose_mul (s t : Fin 2) (h : s ≠ t)
    (M N : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) :
    (slot s * M * (slot s)ᵀ : Matrix ((ι × Fin 2) × Fin 2) ((ι × Fin 2) × Fin 2) ℂ) *
      (slot t * N * (slot t)ᵀ) = 0 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (slot s)ᵀ, slot_transpose_mul_slot, ite_eq_right h, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_zero]

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {D : G →* Matrix ι ι ℂ}

theorem kronRep_mul_slot (t : Fin 2) (g : G) :
    kronRep (kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ))
      (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g * slot t =
        slot t * kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g := by
  change ((D g ⊗ₖ 1) ⊗ₖ 1) * _ = _ * (D g ⊗ₖ 1)
  ext ⟨⟨i, a⟩, b⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, slot, Matrix.of_apply,
    kronecker_apply]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp),
    Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
  fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Matrix.one_apply]

theorem kronRep_mul_slot_transpose (t : Fin 2) (g : G) :
    kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g * (slot t)ᵀ =
      (slot t)ᵀ * kronRep (kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ))
        (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g := by
  change (D g ⊗ₖ 1) * _ = _ * ((D g ⊗ₖ 1) ⊗ₖ 1)
  ext ⟨i, a⟩ ⟨⟨j, b⟩, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, slot, Matrix.of_apply,
    kronecker_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm]) (by simp),
    Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
  fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Matrix.one_apply]

omit [Fintype ι] in
theorem halfProj_add_neg (ω : Matrix ι ι ℂ) : halfProj ω + halfProj (-ω) = 1 := by
  rw [halfProj, halfProj]
  module

theorem halfProj_mul_neg {ω : Matrix ι ι ℂ} (h : ω * ω = 1) : halfProj ω * halfProj (-ω) = 0 := by
  rw [eq_sub_of_add_eq' (halfProj_add_neg ω), Matrix.mul_sub, halfProj_mul_self h, Matrix.mul_one,
    sub_self]

theorem halfProj_neg_mul {ω : Matrix ι ι ℂ} (h : ω * ω = 1) : halfProj (-ω) * halfProj ω = 0 := by
  rw [eq_sub_of_add_eq' (halfProj_add_neg ω), Matrix.sub_mul, halfProj_mul_self h, Matrix.one_mul,
    sub_self]

/-- **The class of the projections of a tube over a disk**, for the grading `ω ⊗ σ₃`: it differs
from the class of the constant family by the product of the Bott class with an element of the
representation ring with the character `g ↦ tr (D(g) ω)`. -/
theorem exists_localTube [CompactSpace X] {ω : Matrix ι ι ℂ} (hω : ω * ω = 1)
    (hD : ∀ g, D g * ω = ω * D g) (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (e : IdemRep (kronRep (kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ))
      (1 : G →* Matrix (Fin 2) (Fin 2) ℂ)) (SphereProd G X)) (r : repRing ℂ G),
      (∀ p, p.2 ≠ northPole → e p = tubeAt δ ‖planeOfSphere p.2 - c‖
        ((1 : Matrix ι ι ℂ) ⊗ₖ off (planeOfSphere p.2 - c)) (ω ⊗ₖ sigma)) ∧
      (∀ p, p.2 = northPole → e p = 1 ⊗ₖ Matrix.single 0 0 1) ∧
      (∀ g, repRingCharacter ℂ G r g = (D g * ω).trace) ∧
      e.toK = (one (kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ)) (SphereProd G X)).toK +
        productBundleK G (SphereProd G X) r * bottClass G X := by
  have hω' : -ω * -ω = 1 := by rw [neg_mul_neg, hω]
  have hD1 (g : G) : D g * halfProj ω = halfProj ω * D g := by
    rw [halfProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hD,
      Matrix.mul_one, Matrix.one_mul]
  have hD2 (g : G) : D g * halfProj (-ω) = halfProj (-ω) * D g := by
    rw [eq_sub_of_add_eq' (halfProj_add_neg ω), Matrix.mul_sub, Matrix.sub_mul, hD1,
      Matrix.mul_one, Matrix.one_mul]
  have hz (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      (halfProj ω ⊗ₖ A) * (halfProj (-ω) ⊗ₖ B) = 0 := by
    rw [← mul_kronecker_mul, halfProj_mul_neg hω, zero_kronecker]
  have hz' (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      (halfProj (-ω) ⊗ₖ A) * (halfProj ω ⊗ₖ B) = 0 := by
    rw [← mul_kronecker_mul, halfProj_neg_mul hω, zero_kronecker]
  obtain ⟨r₁, hr₁, hk₁⟩ := exists_toK_const (X := SphereProd G X) _ (halfProj_mul_self hω) hD1
  obtain ⟨r₂, hr₂, hk₂⟩ := exists_toK_const (X := SphereProd G X) _ (halfProj_mul_self hω') hD2
  let P := const (SphereProd G X) _ (halfProj_mul_self hω) hD1
  let N := const (SphereProd G X) _ (halfProj_mul_self hω') hD2
  let C : IdemRep (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) (SphereProd G X) := corner 0
  let L := diskLine G X c hδ 0
  let L' := diskConjLine G X c hδ
  let A := orthSum (P.kron L) (N.kron C) (fun _ ↦ hz _ _) fun _ ↦ hz' _ _
  let B := orthSum (P.kron C) (N.kron L') (fun _ ↦ hz _ _) fun _ ↦ hz' _ _
  have hs (t : Fin 2) := (slot_transpose_mul_slot (ι := ι) t t).trans (ite_eq_left rfl)
  let A' := A.incl (slot 1) (hs 1) (kronRep_mul_slot 1) (kronRep_mul_slot_transpose 1)
  let B' := B.incl (slot 0) (hs 0) (kronRep_mul_slot 0) (kronRep_mul_slot_transpose 0)
  let e := orthSum A' B' (fun p ↦ slot_mul_mul_transpose_mul 1 0 (by decide) _ _)
      fun p ↦ slot_mul_mul_transpose_mul 0 1 (by decide) _ _
  have he (p) : e p = slot 1 * (halfProj ω ⊗ₖ diskFun c δ 0 p.2 +
        halfProj (-ω) ⊗ₖ Matrix.single 0 0 1) * (slot 1)ᵀ +
      slot 0 * (halfProj ω ⊗ₖ Matrix.single 0 0 1 +
        halfProj (-ω) ⊗ₖ (turn * (1 - diskFun c δ 0 p.2) * turnᵀ)) * (slot 0)ᵀ := rfl
  have h2 : (one (kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ)) (SphereProd G X)).toK =
      (P.toK + N.toK) * (1 + 1) := by
    have h3 : (one D (SphereProd G X)).toK = P.toK + N.toK :=
      toK_eq_add (fun _ ↦ (halfProj_add_neg ω).symm) (fun _ ↦ halfProj_mul_neg hω)
        fun _ ↦ halfProj_neg_mul hω
    rw [← h3, ← toK_one_two (G := G), ← toK_kron]
    exact toK_congr (fun _ ↦ rfl) fun _ ↦ one_kronecker_one.symm
  refine ⟨e, r₁ - r₂, fun p hp ↦ ?_, fun p hp ↦ ?_, fun g ↦ ?_, ?_⟩
  · have h3 := disk_ne_zero hδ le_rfl zero_le_one (planeOfSphere p.2 - c)
    rw [sub_zero, one_mul, add_zero] at h3
    rw [he, tubeAt, tubeIdem_local _ _ _ h3, diskFun_of_ne c δ hp, turn_mul_lineProj h3]
  · rw [he, diskFun_of_eq c δ 0 hp, turn_mul_single, ← add_kronecker, halfProj_add_neg]
    ext ⟨⟨i, x⟩, y⟩ ⟨⟨j, x'⟩, y'⟩
    rw [Matrix.add_apply, slot_mul_mul_transpose, slot_mul_mul_transpose, single_zero_eq]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;> simp [Matrix.one_apply]
  · rw [map_sub, Pi.sub_apply, hr₁, hr₂, ← Matrix.trace_sub, ← Matrix.mul_sub]
    congr 2
    rw [halfProj, halfProj]
    module
  · have h3 : A'.toK = P.toK * L.toK + N.toK * C.toK :=
      ((toK_incl A _ _ _ _).trans (toK_orthSum _ _ _ _)).trans
        (congrArg₂ (· + ·) (toK_kron _ _) (toK_kron _ _))
    have h4 : B'.toK = P.toK * C.toK + N.toK * L'.toK :=
      ((toK_incl B _ _ _ _).trans (toK_orthSum _ _ _ _)).trans
        (congrArg₂ (· + ·) (toK_kron _ _) (toK_kron _ _))
    have h5 : e.toK = A'.toK + B'.toK := toK_orthSum _ _ _ _
    rw [h5, h3, h4, toK_corner, toK_diskLine, toK_diskConjLine, h2, map_sub, ← hk₁, ← hk₂]
    ring

end Local

end TopComb
