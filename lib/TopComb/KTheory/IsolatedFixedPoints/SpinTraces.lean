module

public import TopComb.KTheory.IsolatedFixedPoints.CliffordProducts
public import TopComb.KTheory.IsolatedFixedPoints.MatrixFamilies

/-!
# The representation on the Clifford module and the traces of gradings

Let a group `G` act on `ℂⁿ` by characters `w₁, …, wₙ` with values of absolute value 1. There is a
diagonal representation `D` on the Clifford module with `D(g) c(v) = c(g v) D(g)`
(`TopComb.Clifford.spinRep`, `TopComb.Clifford.spinRep_mul_cl`) and with the trace
`∏ᵢ (1 + wᵢ(g))` (`TopComb.Clifford.trace_spinRep`).

Let `T` be a complex subspace of `ℂⁿ` with an orthogonal complement of dimension `k`, let `Ω` be a
grading of the Clifford module for `T`, and suppose that `D(g) c(v) = c(ζ v) D(g)`. Then
`(1 + ζ)ᵏ tr (D(g) Ω) = ± (ζ - 1)ᵏ tr D(g)` (`TopComb.Clifford.IsGrading.exists_trace_eq`).
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped Kronecker ComplexConjugate InnerProductSpace

namespace TopComb.Clifford

universe u

variable {G : Type u} [Group G]

/-! ### The representation -/

/-- The matrix `diag(1, z)`. -/
def diagOne (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, z]

/-- The representation `1 ⊕ χ` on `ℂ²`. -/
def diagRep (χ : G →* ℂ) : G →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := diagOne (χ g)
  map_one' := by rw [map_one, diagOne, Matrix.one_fin_two]
  map_mul' g h := by
    rw [map_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagOne]

/-- **The representation on the Clifford module** given by characters of `G`. -/
def spinRep : ∀ n, (Fin n → G →* ℂ) → G →* Matrix (Index n) (Index n) ℂ
  | 0, _ => 1
  | n + 1, w => (kronRep (spinRep n (Fin.tail w)) (diagRep (w 0)) :
      G →* Matrix (Index n × Fin 2) (Index n × Fin 2) ℂ)

theorem diagOne_mul_sigma (z : ℂ) : diagOne z * sigma = sigma * diagOne z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagOne, sigma]

theorem diagOne_mul_off {z : ℂ} (hz : ‖z‖ = 1) (x : ℂ) :
    diagOne z * off x = off (z * x) * diagOne z := by
  have h : conj z * z = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hz]; simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagOne, off]
  linear_combination -(conj x) * h

theorem kronecker_mul_dbl {ι : Type*} [Fintype ι] [DecidableEq ι] {A C C' : Matrix ι ι ℂ}
    (h : A * C = C' * A) {z : ℂ} (hz : ‖z‖ = 1) (x : ℂ) :
    A ⊗ₖ diagOne z * dbl C x = dbl C' (z * x) * A ⊗ₖ diagOne z := by
  rw [dbl, dbl, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, h, diagOne_mul_sigma, diagOne_mul_off hz,
    Matrix.mul_one, Matrix.one_mul]

theorem spinRep_mul_pre : ∀ {n : ℕ} (w : Fin n → G →* ℂ) (g : G) (_ : ∀ i, ‖w i g‖ = 1)
    (v : Fin n → ℂ), spinRep n w g * pre n v = pre n (fun i ↦ w i g * v i) * spinRep n w g
  | 0, _, _, _, _ => by
    change _ * (0 : Matrix _ _ ℂ) = (0 : Matrix _ _ ℂ) * _
    rw [Matrix.mul_zero, Matrix.zero_mul]
  | _ + 1, w, g, hw, v =>
    kronecker_mul_dbl (spinRep_mul_pre (Fin.tail w) g (fun i ↦ hw i.succ) (Fin.tail v)) (hw 0) (v 0)

/-- **The representation intertwines the Clifford matrices.** -/
theorem spinRep_mul_cl {n : ℕ} (w : Fin n → G →* ℂ) (g : G) (hw : ∀ i, ‖w i g‖ = 1)
    {v v' : EuclideanSpace ℂ (Fin n)} (h : ∀ i, v' i = w i g * v i) :
    spinRep n w g * cl v = cl v' * spinRep n w g := by
  have h1 : (v' : Fin n → ℂ) = fun i ↦ w i g * v i := funext h
  change _ * pre n v = pre n v' * _
  rw [h1]
  exact spinRep_mul_pre w g hw v

theorem trace_spinRep : ∀ {n : ℕ} (w : Fin n → G →* ℂ) (g : G),
    (spinRep n w g).trace = ∏ i, (1 + w i g)
  | 0, _, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    change (1 : Matrix Unit Unit ℂ).trace = 1
    rw [Matrix.trace_one, Fintype.card_unit, Nat.cast_one]
  | n + 1, w, g => by
    rw [Fin.prod_univ_succ]
    refine (Matrix.trace_kronecker (spinRep n (Fin.tail w) g) (diagOne (w 0 g))).trans ?_
    rw [trace_spinRep, mul_comm]
    congr 1
    simp [diagOne, Matrix.trace_fin_two]

/-! ### Traces -/

variable {n : ℕ}

theorem cl_complex_smul (ζ : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    cl (ζ • v) = (ζ.re : ℂ) • cl v + (ζ.im : ℂ) • cl (I • v) := by
  rw [← cl_real_smul, ← cl_real_smul, ← cl_add]
  congr 1
  conv_lhs => rw [← re_add_im ζ, add_smul, mul_smul]
  rfl

theorem real_inner_eq_re (v w : EuclideanSpace ℂ (Fin n)) : ⟪v, w⟫_ℝ = (⟪v, w⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, re_sum]
  rfl

theorem real_inner_I_smul (v : EuclideanSpace ℂ (Fin n)) : ⟪v, I • v⟫_ℝ = 0 := by
  rw [real_inner_eq_re, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [← ofReal_pow]

/-- **The trace formula for a complex line.** -/
theorem trace_mul_line {D Y : Matrix (Index n) (Index n) ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ' : 1 + ζ ≠ 0) (hD : ∀ v : EuclideanSpace ℂ (Fin n), D * cl v = cl (ζ • v) * D)
    {v : EuclideanSpace ℂ (Fin n)} (hv : ‖v‖ = 1) (h : Y * cl v = cl v * Y)
    (h' : Y * cl (I • v) = cl (I • v) * Y) :
    (1 + ζ) * (D * (cl v * cl (I • v) * Y)).trace = -I * (ζ - 1) * (D * Y).trace := by
  have h1 : Y * cl (ζ • v) = cl (ζ • v) * Y := by
    rw [cl_complex_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, h, h',
      Matrix.smul_mul, Matrix.smul_mul]
  have h2 : cl (I • v) * cl (ζ • v) = (ζ.im : ℂ) • 1 - (ζ.re : ℂ) • (cl v * cl (I • v)) := by
    rw [cl_complex_smul ζ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, cl_mul_self, norm_smul,
      norm_I, hv, cl_mul_eq_neg ((real_inner_comm _ _).trans (real_inner_I_smul v))]
    simp only [one_mul, one_pow, ofReal_one, one_smul]
    module
  have h3 : (D * (cl v * cl (I • v) * Y)).trace =
      (ζ.im : ℂ) * (D * Y).trace - (ζ.re : ℂ) * (D * (cl v * cl (I • v) * Y)).trace := by
    conv_lhs => rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hD, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc (cl _), h2]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.one_mul,
      smul_eq_mul, smul_eq_mul]
  have h4 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hζ, one_pow]
  have h5 : (ζ.re : ℂ) * ζ.re + ζ.im * ζ.im = 1 := by exact_mod_cast h4
  have h6 : (1 + ζ.re : ℂ) ≠ 0 := by
    intro h6
    have h7 : 1 + ζ.re = 0 := by exact_mod_cast h6
    have h8 : ζ.im = 0 := by nlinarith
    exact hζ' (Complex.ext (by simpa using h7) (by simpa using h8))
  refine mul_left_cancel₀ h6 ?_
  generalize (D * (cl v * cl (I • v) * Y)).trace = t at h3 ⊢
  generalize (D * Y).trace = s at h3 ⊢
  conv_lhs => rw [← re_add_im ζ]
  conv_rhs => rw [← re_add_im ζ]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  linear_combination (1 + ζ.re + ζ.im * I : ℂ) * h3 + I * s * h5 +
    (ζ.im * s * (1 + ζ.re) : ℂ) * I_sq

/-- The list of the vectors `v, i v` for the vectors `v` of a list. -/
def planeList : List (EuclideanSpace ℂ (Fin n)) → List (EuclideanSpace ℂ (Fin n))
  | [] => []
  | v :: L => v :: (I • v) :: planeList L

theorem mem_planeList {w : EuclideanSpace ℂ (Fin n)} : ∀ {L : List (EuclideanSpace ℂ (Fin n))},
    w ∈ planeList L ↔ ∃ v ∈ L, w = v ∨ w = I • v
  | [] => by simp [planeList]
  | v :: L => by
    rw [planeList, List.mem_cons, List.mem_cons, mem_planeList, List.exists_mem_cons_iff, or_assoc]

theorem even_length_planeList : ∀ L : List (EuclideanSpace ℂ (Fin n)), Even (planeList L).length
  | [] => ⟨0, rfl⟩
  | v :: L => by
    rw [planeList, List.length_cons, List.length_cons, add_assoc]
    exact (even_length_planeList L).add even_two

theorem real_inner_eq_zero {v w : EuclideanSpace ℂ (Fin n)} (h : ⟪v, w⟫_ℂ = 0) (a b : ℂ) :
    ⟪a • v, b • w⟫_ℝ = 0 := by
  rw [real_inner_eq_re, inner_smul_left, inner_smul_right, h, mul_zero, mul_zero, zero_re]

theorem inner_planeList {v : EuclideanSpace ℂ (Fin n)} {L : List (EuclideanSpace ℂ (Fin n))}
    (h : ∀ w ∈ L, ⟪v, w⟫_ℂ = 0) (a : ℂ) : ∀ x ∈ planeList L, ⟪a • v, x⟫_ℝ = 0 := by
  intro x hx
  obtain ⟨w, hw, rfl | rfl⟩ := mem_planeList.1 hx
  · simpa using real_inner_eq_zero (h x hw) a 1
  · exact real_inner_eq_zero (h w hw) a I

theorem pairwise_planeList : ∀ {L : List (EuclideanSpace ℂ (Fin n))},
    L.Pairwise (fun v w ↦ ⟪v, w⟫_ℂ = 0) →
      (planeList L).Pairwise fun v w ↦ ⟪v, w⟫_ℝ = 0
  | [], _ => List.Pairwise.nil
  | v :: L, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    refine List.pairwise_cons.2 ⟨fun w hw ↦ ?_, List.pairwise_cons.2
      ⟨inner_planeList h1 I, pairwise_planeList h2⟩⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact real_inner_I_smul v
    · simpa using inner_planeList h1 1 w hw

theorem planeList_mul_cl {v : EuclideanSpace ℂ (Fin n)} {L : List (EuclideanSpace ℂ (Fin n))}
    (h : ∀ w ∈ L, ⟪v, w⟫_ℂ = 0) (a : ℂ) :
    cprod (planeList L) * cl (a • v) = cl (a • v) * cprod (planeList L) := by
  rw [cprod_mul_cl fun w hw ↦ (real_inner_comm _ _).trans (inner_planeList h a w hw),
    (even_length_planeList L).neg_one_pow, one_smul]

theorem cprod_planeList_mul_self : ∀ {L : List (EuclideanSpace ℂ (Fin n))},
    L.Pairwise (fun v w ↦ ⟪v, w⟫_ℂ = 0) → (∀ v ∈ L, ‖v‖ = 1) →
      cprod (planeList L) * cprod (planeList L) = (-1 : ℂ) ^ L.length • 1
  | [], _, _ => by rw [planeList, cprod_nil, Matrix.one_mul, List.length_nil, pow_zero, one_smul]
  | v :: L, h, hv => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have h3 := cprod_planeList_mul_self h2 fun x hx ↦ hv x (List.mem_cons_of_mem _ hx)
    have h4 := planeList_mul_cl h1 1
    have h5 := planeList_mul_cl h1 I
    have hv1 := hv v List.mem_cons_self
    rw [one_smul] at h4
    have h6 : cl v * cl v = 1 := by rw [cl_mul_self, hv1, one_pow, ofReal_one, one_smul]
    have h7 : cl (I • v) * cl (I • v) = 1 := by
      rw [cl_mul_self, norm_smul, norm_I, hv1, one_mul, one_pow, ofReal_one, one_smul]
    have h8 := cl_mul_eq_neg ((real_inner_comm _ _).trans (real_inner_I_smul v))
    rw [planeList, cprod_cons, cprod_cons]
    calc _ = cl v * (cl (I • v) * (cprod (planeList L) * cl v) * cl (I • v)) *
          cprod (planeList L) := by simp only [Matrix.mul_assoc]
      _ = cl v * (cl (I • v) * cl v * (cprod (planeList L) * cl (I • v))) *
          cprod (planeList L) := by rw [h4]; simp only [Matrix.mul_assoc]
      _ = -(cl v * cl v * (cl (I • v) * cl (I • v)) *
          (cprod (planeList L) * cprod (planeList L))) := by
        rw [h8, h5]
        simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
      _ = _ := by
        rw [h6, h7, h3, Matrix.one_mul, Matrix.one_mul, List.length_cons, pow_succ]
        module

theorem trace_mul_cprod_planeList {D : Matrix (Index n) (Index n) ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ' : 1 + ζ ≠ 0) (hD : ∀ v : EuclideanSpace ℂ (Fin n), D * cl v = cl (ζ • v) * D) :
    ∀ {L : List (EuclideanSpace ℂ (Fin n))}, L.Pairwise (fun v w ↦ ⟪v, w⟫_ℂ = 0) →
      (∀ v ∈ L, ‖v‖ = 1) → (1 + ζ) ^ L.length * (D * cprod (planeList L)).trace =
        (-I * (ζ - 1)) ^ L.length * D.trace
  | [], _, _ => by rw [planeList, cprod_nil, Matrix.mul_one, List.length_nil, pow_zero, pow_zero]
  | v :: L, h, hv => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have h3 := trace_mul_cprod_planeList hζ hζ' hD h2 fun x hx ↦ hv x (List.mem_cons_of_mem _ hx)
    have h4 := planeList_mul_cl h1 1
    rw [one_smul] at h4
    have h5 := trace_mul_line hζ hζ' hD (hv v List.mem_cons_self) h4 (planeList_mul_cl h1 I)
    rw [planeList, cprod_cons, cprod_cons, ← Matrix.mul_assoc (cl v), List.length_cons, pow_succ,
      pow_succ, mul_assoc, h5]
    linear_combination (-I * (ζ - 1)) * h3

/-- **The trace of a grading for a complex subspace** `T` whose orthogonal complement has dimension
`k`: if `D c(v) = c(ζ v) D` for all `v`, then `(1 + ζ)ᵏ tr (D Ω) = ± (ζ - 1)ᵏ tr D`. -/
theorem IsGrading.exists_trace_eq {T : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    {Ω : Matrix (Index n) (Index n) ℂ} (h : IsGrading (T.restrictScalars ℝ) Ω)
    {D : Matrix (Index n) (Index n) ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ' : 1 + ζ ≠ 0)
    (hD : ∀ v : EuclideanSpace ℂ (Fin n), D * cl v = cl (ζ • v) * D) {k : ℕ}
    (hk : Module.finrank ℂ Tᗮ = k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (1 + ζ) ^ k * (D * Ω).trace = ε * ((ζ - 1) ^ k * D.trace) := by
  let b : OrthonormalBasis (Fin k) ℂ Tᗮ := (stdOrthonormalBasis ℂ Tᗮ).reindex (finCongr hk)
  let L : List (EuclideanSpace ℂ (Fin n)) := List.ofFn fun i ↦ (b i : EuclideanSpace ℂ (Fin n))
  have hL : L.length = k := List.length_ofFn
  have h1 : L.Pairwise fun v w ↦ ⟪v, w⟫_ℂ = 0 := by
    refine List.pairwise_ofFn.2 fun i j hij ↦ ?_
    rw [← Submodule.coe_inner]
    exact b.orthonormal.2 hij.ne
  have h2 : ∀ v ∈ L, ‖v‖ = 1 := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact b.orthonormal.1 i
  have hsq := cprod_planeList_mul_self h1 h2
  have htr := trace_mul_cprod_planeList hζ hζ' hD h1 h2
  rw [hL] at hsq htr
  set R := cprod (planeList L)
  have h3 : ∀ v ∈ T, R * cl v = cl v * R := by
    intro v hv
    simpa using planeList_mul_cl (v := v) (L := L) (fun w hw ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
      exact (b i).2 v hv) 1
  have h4 : ∀ v ∈ (T.restrictScalars ℝ)ᗮ, R * cl v = -(cl v * R) := by
    intro v hv
    have h5 : v ∈ Tᗮ := by
      intro t ht
      refine Complex.ext ((real_inner_eq_re _ _).symm.trans (hv t ht)) ?_
      have h6 : ⟪I • t, v⟫_ℝ = 0 := hv (I • t) (T.smul_mem I ht)
      rw [real_inner_eq_re, inner_smul_left] at h6
      simpa using h6
    refine cprod_mul_cl_of_mem_span (pairwise_planeList h1) (even_length_planeList L) ?_
    have h6 : v = ∑ i, b.repr ⟨v, h5⟩ i • (b i : EuclideanSpace ℂ (Fin n)) := by
      have h7 := congrArg (Submodule.subtype Tᗮ) (b.sum_repr ⟨v, h5⟩)
      rw [map_sum] at h7
      exact h7.symm
    rw [h6]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have h8 : (b i : EuclideanSpace ℂ (Fin n)) ∈ L := List.mem_ofFn.2 ⟨i, rfl⟩
    have h9 (z : ℂ) (x : EuclideanSpace ℂ (Fin n)) : z • x = z.re • x + z.im • I • x := by
      conv_lhs => rw [← re_add_im z, add_smul, mul_smul]
      rfl
    rw [h9]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_planeList.2 ⟨_, h8, Or.inl rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_planeList.2 ⟨_, h8, Or.inr rfl⟩)))
  have h5 : IsGrading (T.restrictScalars ℝ) (I ^ k • R) := by
    refine ⟨?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [smul_mul_smul_comm, hsq, smul_smul, ← mul_pow, ← mul_pow, I_mul_I]
      simp
    · rw [Matrix.smul_mul, h3 v hv, Matrix.mul_smul]
    · rw [Matrix.smul_mul, h4 v hv, Matrix.mul_smul, smul_neg]
  have h6 : (1 + ζ) ^ k * (D * (I ^ k • R)).trace = (ζ - 1) ^ k * D.trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_left_comm, htr, ← mul_assoc, ← mul_pow]
    congr 2
    linear_combination -(ζ - 1) * I_sq
  rcases h.eq_or_eq_neg h5 with h7 | h7
  · exact ⟨1, Or.inl rfl, by rw [h7, h6, Int.cast_one, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by
      rw [h7, Matrix.mul_neg, Matrix.trace_neg, mul_neg, h6, Int.cast_neg, Int.cast_one,
        neg_one_mul]⟩

end TopComb.Clifford
