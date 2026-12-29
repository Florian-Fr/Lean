module

public import SymRestr.SignChanges
public import SymRestr.TheoremAPlanes
public import TopComb.PhaseRetrieval.Numbers
public import Mathlib.Analysis.Matrix.Order

/-!
# Common inscribed squares and phase retrieval

Let `u, v` be an orthonormal pair and `Q` a positive definite matrix. The ellipse
`{y ∈ span(u, v) : yᵀQy ≤ 1}` has the vertices `±au ± a'v` of a rectangle with a prescribed ratio
`a/a'` on its boundary if and only if `uᵀQv = 0`. So common inscribed squares of several ellipses in
one plane, with common center `0` and common directions of the sides, are the same as common
symmetric restrictions for the group `{±1}²` of sign changes, and so are common inscribed
rectangles with a prescribed ratio of the side lengths.

* `SymRestr.exists_rectangle_iff`: the statement for one ellipse;
* `SymRestr.common_rectangles_iff`, `SymRestr.common_squares_iff`: the statement for several
  ellipses;
* `SymRestr.rho_isGreatest`: `ρ(p) = max {n : p₊(n) ≤ p}`, where `p₊(n)` is the least number of
  positive definite matrices which do phase retrieval on `ℝⁿ`;
* `SymRestr.alwaysRestricts_sign_quadratic_iff`: any `m` quadratic forms on `ℝⁿ` have a common
  `{±1}²`-symmetric restriction if and only if `p₊(n) > m + 1`;
* `SymRestr.proposition_4_3`: `n_{±1}²(2, …, 2) = ρ(m + 1) + 1`;
* `SymRestr.proposition_4_3_rectangles`: any `m` ellipsoids in `ℝⁿ` with center `0` have common
  inscribed rectangles of a given ratio if and only if `n ≥ ρ(m + 1) + 1`.
-/

@[expose] public section

noncomputable section

open Set Module Matrix
open TopComb.PhaseRetrieval

namespace SymRestr

variable {n m : ℕ}

local notation "ℝ^[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### Quadratic forms on a plane -/

/-- The quadratic form of a symmetric matrix on the plane of two vectors. -/
theorem matrixForm_smul_add_smul {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (u v : ℝ^[n])
    (s t : ℝ) : matrixForm A (s • u + t • v) =
      s ^ 2 * matrixForm A u + 2 * s * t * (u.ofLp ⬝ᵥ A *ᵥ v.ofLp) + t ^ 2 * matrixForm A v := by
  have h := dotProduct_mulVec_comm hA u.ofLp v.ofLp
  simp only [matrixForm_apply, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← h]
  ring

theorem matrixForm_pos {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {y : ℝ^[n]} (hy : y ≠ 0) :
    0 < matrixForm Q y := by
  rw [matrixForm_apply]
  simpa using hQ.dotProduct_mulVec_pos (x := y.ofLp) (by simpa using hy)

theorem isSymm_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) : Q.IsSymm :=
  isHermitian_iff_isSymm.1 hQ.isHermitian

theorem dotProduct_ofLp (u v : ℝ^[n]) : u.ofLp ⬝ᵥ v.ofLp = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

theorem matrixForm_add_smul_one (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (y : ℝ^[n]) :
    matrixForm (A + c • 1) y = matrixForm A y + c * ‖y‖ ^ 2 := by
  rw [matrixForm_apply, matrixForm_apply, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_ofLp y y, real_inner_self_eq_norm_sq, smul_eq_mul]

/-- After adding a large multiple of the identity a symmetric matrix is positive definite. -/
theorem exists_posDef_add_smul_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∃ c : ℝ, (A + c • 1).PosDef := by
  refine ⟨∑ i, ∑ j, |A i j| + 1, .of_dotProduct_mulVec_pos ?_ fun y hy => ?_⟩
  · refine isHermitian_iff_isSymm.2 (hA.add ?_)
    rw [IsSymm, transpose_smul, transpose_one]
  · have hy' : 0 < y ⬝ᵥ y := by simpa using dotProduct_star_self_pos_iff.2 hy
    have hj (j : Fin n) : y j ^ 2 ≤ y ⬝ᵥ y := by
      rw [dotProduct, sq]
      exact Finset.single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ j)
    have h1 : -((∑ i, ∑ j, |A i j|) * (y ⬝ᵥ y)) ≤ y ⬝ᵥ A *ᵥ y := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, dotProduct]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 : |y i * y j| ≤ y ⬝ᵥ y := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|y i| - |y j|), sq_abs (y i), sq_abs (y j), hj i, hj j]
      have h3 : |y i * (A i j * y j)| ≤ |A i j| * (y ⬝ᵥ y) := by
        rw [show y i * (A i j * y j) = A i j * (y i * y j) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      exact (abs_le.1 h3).1
    rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    linarith

/-! ### Inscribed rectangles -/

/-- The points `±au ± a'v` are the vertices of a rectangle which is inscribed in the ellipse
`{q ≤ 1}` in the plane of `u` and `v`: they lie on the boundary `{q = 1}`. The rectangle has the
center `0` and the directions `u` and `v` of the sides. -/
def IsInscribedRectangle {E : Type*} [AddCommGroup E] [Module ℝ E] (q : E → ℝ) (u v : E)
    (a a' : ℝ) : Prop :=
  0 < a ∧ 0 < a' ∧ ∀ s ∈ ({1, -1} : Set ℝ), ∀ t ∈ ({1, -1} : Set ℝ),
    q ((s * a) • u + (t * a') • v) = 1

/-- The boundary of the set `{q ≤ 1}` in a subspace is `{q = 1}`, for every quadratic form `q`. -/
theorem frontier_sublevel_eq (Q : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ ℝ^[n]) :
    frontier {y : V | matrixForm Q y ≤ 1} = {y : V | matrixForm Q y = 1} := by
  have hc : Continuous fun y : V => matrixForm Q y :=
    (matrixForm Q).continuous_coe.comp continuous_subtype_val
  refine (frontier_le_subset_eq hc continuous_const).antisymm fun y hy => ?_
  rw [(isClosed_le hc continuous_const).frontier_eq]
  refine ⟨le_of_eq hy, fun hi => ?_⟩
  have h1 : Filter.Tendsto (fun s : ℝ => s • y) (nhds 1) (nhds y) := by
    simpa using (continuous_id.smul continuous_const).tendsto (1 : ℝ) (f := fun s : ℝ => s • y)
  have h2 := h1.eventually (mem_interior_iff_mem_nhds.1 hi)
  obtain ⟨s, hs, hs1⟩ := (h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ))) |>.exists
  have h3 : matrixForm Q (s • (y : ℝ^[n])) ≤ 1 := hs
  rw [Form.apply_smul, show matrixForm Q y = 1 from hy] at h3
  have h4 : 1 < s := hs1
  nlinarith

/-- **One ellipse.** Let `u, v` be an orthonormal pair and `Q` a positive definite matrix. The
ellipse `{y ∈ span(u, v) : yᵀQy ≤ 1}` has the vertices `±au ± a'v` of a rectangle on its boundary
for some `a, a' > 0` with the prescribed ratio `a/a' = c` if and only if `uᵀQv = 0`. -/
theorem exists_rectangle_iff {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {u v : ℝ^[n]}
    (huv : Orthonormal ℝ ![u, v]) {c : ℝ} (hc : 0 < c) :
    (∃ a a' : ℝ, a = c * a' ∧ IsInscribedRectangle (matrixForm Q) u v a a') ↔
      u.ofLp ⬝ᵥ Q *ᵥ v.ofLp = 0 := by
  have hs := isSymm_of_posDef hQ
  constructor
  · rintro ⟨a, a', -, ha, ha', h⟩
    have h1 := h 1 (by simp) 1 (by simp)
    have h2 := h 1 (by simp) (-1) (by simp)
    rw [matrixForm_smul_add_smul hs] at h1 h2
    have h3 : a * a' * (u.ofLp ⬝ᵥ Q *ᵥ v.ofLp) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)
  · intro h
    have hu : u ≠ 0 := huv.ne_zero 0
    have h1 := matrixForm_pos hQ hu
    have hv : v ≠ 0 := huv.ne_zero 1
    have h2 := matrixForm_pos hQ hv
    set p := c ^ 2 * matrixForm Q u + matrixForm Q v with hp
    have h3 : 0 < p := by positivity
    refine ⟨c * (√p)⁻¹, (√p)⁻¹, rfl, by positivity, by positivity, fun s hs' t ht => ?_⟩
    have hs2 : s ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
    have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    rw [matrixForm_smul_add_smul hs, h]
    have h4 : ((√p)⁻¹) ^ 2 = p⁻¹ := by rw [inv_pow, Real.sq_sqrt h3.le]
    calc _ = ((√p)⁻¹) ^ 2 * (s ^ 2 * (c ^ 2 * matrixForm Q u) + t ^ 2 * matrixForm Q v) := by ring
      _ = 1 := by rw [h4, hs2, ht2, one_mul, one_mul, ← hp, inv_mul_cancel₀ h3.ne']

/-! ### Symmetric restrictions for the group `{±1}²` -/

/-- An orthonormal pair as an isometry `ℝ² → ℝⁿ`. -/
def pairIsometry {u v : ℝ^[n]} (huv : Orthonormal ℝ ![u, v]) : ℝ^[2] →ₗᵢ[ℝ] ℝ^[n] :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ ![u, v]).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    (by simp) (by
      convert huv using 1
      funext i
      exact Basis.constr_basis _ _ _ _)

theorem pairIsometry_apply {u v : ℝ^[n]} (huv : Orthonormal ℝ ![u, v]) (y : ℝ^[2]) :
    pairIsometry huv y = y 0 • u + y 1 • v := by
  have h : pairIsometry huv y =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ ![u, v] y := rfl
  rw [h, Basis.constr_apply_fintype, Fin.sum_univ_two]
  simp

/-- Quadratic forms have a common `{±1}²`-symmetric restriction if and only if there is an
orthonormal pair `u, v` with `uᵀAᵢv = 0` for all `i`. -/
theorem hasCommonRestriction_sign_iff {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) :
    HasCommonRestriction (signGroup 2) (fun i => matrixForm (A i)) ↔
      ∃ u v : ℝ^[n], Orthonormal ℝ ![u, v] ∧ ∀ i, u.ofLp ⬝ᵥ A i *ᵥ v.ofLp = 0 := by
  constructor
  · rintro ⟨X, hX⟩
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    refine ⟨X (b 0), X (b 1), ?_, fun i => ?_⟩
    · convert b.orthonormal.comp_linearIsometry X using 1
      funext i
      fin_cases i <;> rfl
    · have h1 : matrixForm (A i) (X (signIsometry 2 ![1, -1] (b 0 + b 1))) =
          matrixForm (A i) (X (b 0 + b 1)) := hX i _ ⟨![1, -1], rfl⟩ (b 0 + b 1)
      have h2 : signIsometry 2 ![1, -1] (b 0 + b 1) = (1 : ℝ) • b 0 + (-1 : ℝ) • b 1 := by
        ext j
        fin_cases j <;> simp [signIsometry_apply, b]
      have h3 : b 0 + b 1 = (1 : ℝ) • b 0 + (1 : ℝ) • b 1 := by simp
      rw [h2, h3, X.map_add, X.map_add, X.map_smul, X.map_smul, X.map_smul,
        matrixForm_smul_add_smul (hA i), matrixForm_smul_add_smul (hA i)] at h1
      linarith
  · rintro ⟨u, v, huv, h⟩
    refine ⟨pairIsometry huv, fun i => ?_⟩
    rintro _ ⟨ε, rfl⟩ y
    have hε (j : Fin 2) : ((ε j : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
    change matrixForm (A i) (pairIsometry huv (signIsometry 2 ε y)) =
      matrixForm (A i) (pairIsometry huv y)
    rw [pairIsometry_apply, pairIsometry_apply, matrixForm_smul_add_smul (hA i),
      matrixForm_smul_add_smul (hA i), h i, signIsometry_apply, signIsometry_apply, mul_pow,
      mul_pow, hε, hε]
    ring

/-- **Common inscribed rectangles.** Ellipsoids `{yᵀQᵢy ≤ 1}` have, in a common plane, inscribed
rectangles with center `0`, with common directions of the sides and a prescribed ratio `c` of the
side lengths, if and only if the quadratic forms have a common `{±1}²`-symmetric restriction. -/
theorem common_rectangles_iff {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).PosDef)
    {c : ℝ} (hc : 0 < c) :
    (∃ u v : ℝ^[n], Orthonormal ℝ ![u, v] ∧ ∀ i, ∃ a a' : ℝ, a = c * a' ∧
      IsInscribedRectangle (matrixForm (Q i)) u v a a') ↔
        HasCommonRestriction (signGroup 2) (fun i => matrixForm (Q i)) := by
  rw [hasCommonRestriction_sign_iff fun i => isSymm_of_posDef (hQ i)]
  refine exists_congr fun u => exists_congr fun v => and_congr_right fun huv => ?_
  exact forall_congr' fun i => exists_rectangle_iff (hQ i) huv hc

/-- **Common inscribed squares.** Ellipsoids `{yᵀQᵢy ≤ 1}` have, in a common plane, inscribed
squares with center `0`, common directions of the sides and individual sizes, if and only if the
quadratic forms have a common `{±1}²`-symmetric restriction. -/
theorem common_squares_iff {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).PosDef) :
    (∃ u v : ℝ^[n], Orthonormal ℝ ![u, v] ∧ ∀ i, ∃ a : ℝ,
      IsInscribedRectangle (matrixForm (Q i)) u v a a) ↔
        HasCommonRestriction (signGroup 2) (fun i => matrixForm (Q i)) := by
  rw [← common_rectangles_iff hQ one_pos]
  refine exists_congr fun u => exists_congr fun v => and_congr_right fun _ =>
    forall_congr' fun i => ⟨fun ⟨a, h⟩ => ⟨a, a, by simp, h⟩, ?_⟩
  rintro ⟨a, a', h, h'⟩
  rw [one_mul] at h
  exact ⟨a', h ▸ h'⟩

/-! ### Phase retrieval -/

/-- **The number `ρ(p)`.** The set of all `n` with `p₊(n) ≤ p` has the maximum `ρ(p)`. Here `p₊(n)`
is the least number of positive definite matrices which do phase retrieval on `ℝⁿ`
(`TopComb.PhaseRetrieval.pPlus_posDef_isLeast`). -/
theorem rho_isGreatest (p : ℕ) : IsGreatest {n | pPlus n ≤ p} (rho p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨by simp, fun n hn => ?_⟩
    rw [rho_zero]
    exact (dimension_le_pPlus n).trans hn
  · exact ⟨pPlus_le (prpsd_rho hp), fun n hn => (prpsd_iff_le_rho hp).1 (pPlus_le_iff.1 hn)⟩

/-- `p₊` is nondecreasing. -/
theorem pPlus_mono : Monotone pPlus := fun _ n h =>
  pPlus_le ((prpsd_pPlus n).mono_dimension h)

/-- If quadratic forms with symmetric matrices `A₁, …, Aₘ` have no common `{±1}²`-symmetric
restriction, then `I, A₁, …, Aₘ` have no common bilinear zero. -/
theorem nonsingular_cons_one {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm)
    (h : ¬HasCommonRestriction (signGroup 2) fun i => matrixForm (A i)) :
    Nonsingular (Fin.cons 1 A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) := by
  intro x y hxy
  by_contra! hne
  refine h ((hasCommonRestriction_sign_iff hA).2 ?_)
  have h0 := hxy 0
  rw [Fin.cons_zero, one_mulVec] at h0
  let u : ℝ^[n] := WithLp.toLp 2 x
  let v : ℝ^[n] := WithLp.toLp 2 y
  have hu : ‖u‖ ≠ 0 := by simpa [u] using hne.1
  have hv : ‖v‖ ≠ 0 := by simpa [v] using hne.2
  have huv : inner ℝ u v = 0 := by rw [← dotProduct_ofLp]; exact h0
  refine ⟨‖u‖⁻¹ • u, ‖v‖⁻¹ • v, ?_, fun i => ?_⟩
  · rw [orthonormal_vecCons_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu]
    · intro j
      rw [Subsingleton.elim j 0]
      simp [inner_smul_left, inner_smul_right, huv]
    · rw [orthonormal_vecCons_iff]
      refine ⟨?_, fun j => j.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]
  · have h1 := hxy i.succ
    rw [Fin.cons_succ] at h1
    rw [WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    change _ • _ • (x ⬝ᵥ A i *ᵥ y) = 0
    rw [h1, smul_zero, smul_zero]

/-- A positive definite matrix is `MᵀM` for an invertible matrix `M`. -/
theorem exists_isUnit_transpose_mul_self {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, IsUnit M ∧ S = Mᵀ * M := by
  open scoped MatrixOrder in
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.posSemidef.nonneg
  have hM' : S = Mᵀ * M := by rw [hM, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨M, ?_, hM'⟩
  have h := (isUnit_iff_isUnit_det _).1 hS.isUnit
  rw [hM', det_mul] at h
  exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right h)

/-- **Squares and phase retrieval.** Any `m` quadratic forms on `ℝⁿ` have a common
`{±1}²`-symmetric restriction if and only if `p₊(n) > m + 1`. -/
theorem alwaysRestricts_sign_quadratic_iff :
    AlwaysRestricts (signGroup 2) (fun _ : Fin m => 2) n ↔ m + 1 < pPlus n := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨B, hB, hns⟩ := (pPlus_le_iff.1 hn).exists_posDef_nonsingular
    have hS : (∑ j, B j).PosDef := (hns.doesPR fun i => isSymm_of_posDef (hB i)).sum_posDef
      fun i => (hB i).posSemidef
    obtain ⟨M, hM, hSM⟩ := exists_isUnit_transpose_mul_self hS
    have hdet := (isUnit_iff_isUnit_det _).1 hM
    let C (j : Fin (m + 1)) : Matrix (Fin n) (Fin n) ℝ := (M⁻¹)ᵀ * B j * M⁻¹
    have hC : ∑ j, C j = 1 := by
      simp only [C]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hSM, ← Matrix.mul_assoc, ← transpose_mul,
        Matrix.mul_assoc, mul_nonsing_inv _ hdet, transpose_one, Matrix.one_mul]
    have hCs (j : Fin (m + 1)) : (C j).IsSymm := by
      change ((M⁻¹)ᵀ * B j * M⁻¹)ᵀ = (M⁻¹)ᵀ * B j * M⁻¹
      rw [ transpose_mul, transpose_mul, transpose_transpose,
        (isSymm_of_posDef (hB j)).eq, Matrix.mul_assoc]
    have hCns : Nonsingular C := hns.compress M⁻¹ (mulVec_injective_of_isUnit
      ((isUnit_nonsing_inv_iff).2 hM))
    obtain ⟨u, v, huv, h0⟩ := (hasCommonRestriction_sign_iff fun i : Fin m => hCs i.succ).1 (h _)
    have h1 : u.ofLp ⬝ᵥ (∑ j, C j) *ᵥ v.ofLp = 0 := by
      rw [hC, one_mulVec, dotProduct_ofLp]
      simpa using huv.inner_eq_zero (i := 0) (j := 1) (by decide)
    rw [Fin.sum_univ_succ, add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum,
      Finset.sum_eq_zero fun i _ => h0 i, add_zero] at h1
    rcases hCns u.ofLp v.ofLp (Fin.cases h1 h0) with h2 | h2
    · exact huv.ne_zero 0 (by simpa using h2)
    · exact huv.ne_zero 1 (by simpa using h2)
  · intro h P
    by_contra hP
    choose A hA hAP using fun i => exists_matrixForm (P i)
    rw [show P = fun i => matrixForm (A i) from funext fun i => (hAP i).symm] at hP
    have h1 := nonsingular_cons_one hA hP
    choose c hc using fun i => exists_posDef_add_smul_one (hA i)
    refine h.not_ge (pPlus_le (prpsd_of_posDef_nonsingular
      (A := (Fin.cons 1 fun i => A i + c i • 1 : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ))
      (Fin.cases PosDef.one hc) fun u v huv => h1 u v ?_))
    have h0 := huv 0
    rw [Fin.cons_zero, one_mulVec] at h0
    refine Fin.cases (by rwa [Fin.cons_zero, one_mulVec]) fun i => ?_
    have h2 := huv i.succ
    rw [Fin.cons_succ, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, h0,
      smul_zero, add_zero] at h2
    rwa [Fin.cons_succ]

/-- Any `m` quadratic forms on `ℝⁿ` have a common `{±1}²`-symmetric restriction if and only if
`n ≥ ρ(m + 1) + 1`. -/
theorem alwaysRestricts_sign_iff_rho_lt :
    AlwaysRestricts (signGroup 2) (fun _ : Fin m => 2) n ↔ rho (m + 1) + 1 ≤ n := by
  rw [alwaysRestricts_sign_quadratic_iff, ← not_le, pPlus_le_iff, prpsd_iff_le_rho (by omega),
    not_le, Nat.succ_le_iff]

/-- **Proposition 4.3.** For `m` quadratic forms, `n_{±1}²(2, …, 2) = ρ(m + 1) + 1`, where
`ρ(p) = max {n : p₊(n) ≤ p}` (`rho_isGreatest`). -/
theorem proposition_4_3 (m : ℕ) :
    threshold (signGroup 2) (fun _ : Fin m => 2) = rho (m + 1) + 1 := by
  have h := (alwaysRestricts_sign_iff_rho_lt (m := m)).2 le_rfl
  exact le_antisymm (threshold_le h)
    (alwaysRestricts_sign_iff_rho_lt.1 ((alwaysRestricts_iff h).2 le_rfl))

/-- Positive definite forms suffice in the definition of the threshold for quadratic forms. -/
theorem alwaysRestricts_sign_iff_posDef :
    AlwaysRestricts (signGroup 2) (fun _ : Fin m => 2) n ↔
      ∀ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) →
        HasCommonRestriction (signGroup 2) (fun i => matrixForm (Q i)) := by
  refine ⟨fun h Q _ => h _, fun h P => ?_⟩
  choose A hA hAP using fun i => exists_matrixForm (P i)
  choose c hc using fun i => exists_posDef_add_smul_one (hA i)
  obtain ⟨X, hX⟩ := h _ hc
  refine ⟨X, fun i g hg y => ?_⟩
  have h1 (y : ℝ^[n]) : matrixForm (A i + c i • 1) y = P i y + c i * ‖y‖ ^ 2 := by
    rw [matrixForm_add_smul_one, hAP i]
  have h2 : matrixForm (A i + c i • 1) (X (g y)) = matrixForm (A i + c i • 1) (X y) :=
    hX i g hg y
  rw [h1, h1, X.norm_map, X.norm_map, g.norm_map] at h2
  exact add_right_cancel h2

/-- **Proposition 4.3 for inscribed rectangles.** Let `c > 0`. Any `m` ellipsoids `{yᵀQᵢy ≤ 1}` in
`ℝⁿ` have, in a common plane, inscribed rectangles with center `0`, common directions of the sides
and the ratio `c` of the side lengths if and only if `n ≥ ρ(m + 1) + 1`. For `c = 1` these are
common inscribed squares. -/
theorem proposition_4_3_rectangles {c : ℝ} (hc : 0 < c) :
    (∀ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) →
      ∃ u v : ℝ^[n], Orthonormal ℝ ![u, v] ∧ ∀ i, ∃ a a' : ℝ, a = c * a' ∧
        IsInscribedRectangle (matrixForm (Q i)) u v a a') ↔ rho (m + 1) + 1 ≤ n := by
  rw [← alwaysRestricts_sign_iff_rho_lt, alwaysRestricts_sign_iff_posDef]
  exact forall_congr' fun Q => forall_congr' fun hQ => common_rectangles_iff hQ hc

/-- **Proposition 4.3 for inscribed squares.** -/
theorem proposition_4_3_squares :
    (∀ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) →
      ∃ u v : ℝ^[n], Orthonormal ℝ ![u, v] ∧ ∀ i, ∃ a : ℝ,
        IsInscribedRectangle (matrixForm (Q i)) u v a a) ↔ rho (m + 1) + 1 ≤ n := by
  rw [← alwaysRestricts_sign_iff_rho_lt, alwaysRestricts_sign_iff_posDef]
  exact forall_congr' fun Q => forall_congr' fun hQ => common_squares_iff hQ

end SymRestr
