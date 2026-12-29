module

public import SymRestr.OneCircle
public import SymRestr.TheoremAUpper
public import SymRestr.TorusLower
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Theorem A for planes

For `s = 1` the torus `T¹` consists of the rotations of the plane, and the two bounds of Theorem A
agree.

* `SymRestr.weightDegree_one`: `D_d(1) = ⌈d/2⌉`;
* `SymRestr.theorem_A_one`: `n_{T¹}(d₁, …, dₘ) = 2 + ∑ᵢ ⌈dᵢ/2⌉`;
* `SymRestr.exists_common_plane`: for `n ≥ 2 + ∑ᵢ ⌈dᵢ/2⌉`, any continuous fields of forms over the
  oriented planes in `ℝⁿ` have a common plane on which the forms of even degree `d` are multiples of
  `|y|ᵈ` and the forms of odd degree vanish;
* `SymRestr.compression_iff`: any `m` real symmetric `n × n` matrices have a common compression to a
  plane that is a multiple of the identity if and only if `n ≥ m + 2`.
-/

@[expose] public section

noncomputable section

open Set Topology Module Matrix

namespace SymRestr

/-! ### The value for `s = 1` -/

theorem torusRank_one (d : ℕ) : torusRank d 1 = 2 * ((d + 1) / 2) := by
  have h1 : (2 * 1 + d - 1).choose d = d + 1 := by
    rw [show 2 * 1 + d - 1 = d + 1 by omega]
    exact Nat.choose_succ_self_right d
  have h2 : (1 + d / 2 - 1).choose (d / 2) = 1 := by
    rw [Nat.add_sub_cancel_left]
    exact Nat.choose_self _
  rw [torusRank, h1, h2]
  split_ifs with h
  · have := Nat.even_iff.1 h
    omega
  · have := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 h)
    omega

theorem ceil_half (d : ℕ) : ⌈(d : ℝ) / 2⌉₊ = (d + 1) / 2 := by
  refine le_antisymm (Nat.ceil_le.2 ?_) (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul ?_))
  · rw [div_le_iff₀ two_pos]
    norm_cast
    omega
  · have h := Nat.le_ceil ((d : ℝ) / 2)
    rw [div_le_iff₀ two_pos] at h
    have h : d ≤ ⌈(d : ℝ) / 2⌉₊ * 2 := by exact_mod_cast h
    rw [Nat.succ_eq_add_one]
    omega

theorem weightDegree_one' (d : ℕ) : weightDegree d 1 = (d + 1) / 2 := by
  have h1 := ncard_weight_ne_zero (s := 1) d 0
  have h2 : {l : WeightIndex 1 d | weight l.1 0 ≠ 0} = univ := by
    refine eq_univ_of_forall fun l h => l.2.2.ne_zero (funext fun j => ?_)
    rw [Subsingleton.elim j 0]
    exact h
  have h3 := two_mul_card_weightIndex 1 d
  rw [h2, ncard_univ, Nat.card_eq_fintype_card] at h1
  rw [torusRank_one, h1] at h3
  omega

/-- `D_d(1) = ⌈d/2⌉`. -/
theorem weightDegree_one (d : ℕ) : weightDegree d 1 = ⌈(d : ℝ) / 2⌉₊ := by
  rw [weightDegree_one', ceil_half]

theorem alwaysRestricts_torus_one_iff {n m : ℕ} (d : Fin m → ℕ) :
    AlwaysRestricts (torusGroup 1) d n ↔ 2 + ∑ i, (d i + 1) / 2 ≤ n := by
  constructor
  · intro h
    by_contra hn
    refine not_alwaysRestricts_torus (s := 1) (n := n) (d := d) ?_ h
    simp only [torusRank_one, ← Finset.mul_sum]
    omega
  · intro hn
    refine theorem_A_upper (s := 1) ?_
    simpa only [weightDegree_one'] using hn

/-- **Theorem A for `s = 1`.** `n_{T¹}(d₁, …, dₘ) = 2 + ∑ᵢ ⌈dᵢ/2⌉`. -/
theorem theorem_A_one {m : ℕ} (d : Fin m → ℕ) :
    threshold (torusGroup 1) d = 2 + ∑ i, ⌈(d i : ℝ) / 2⌉₊ := by
  simp only [ceil_half]
  have h := (alwaysRestricts_torus_one_iff d).2 le_rfl
  exact le_antisymm (threshold_le h)
    ((alwaysRestricts_torus_one_iff d).1 ((alwaysRestricts_iff h).2 le_rfl))

/-! ### Common planes -/

/-- An invariant form on the plane `ℂ` is a multiple of `|z|ᵈ`. -/
theorem IsInvariant.eq_mul_norm_pow {d : ℕ} {Q : Form (CSpace 1) d}
    (hQ : IsInvariant (torusGroup 1) Q) (z : CSpace 1) : Q z = Q (coordVec 0 1) * ‖z‖ ^ d := by
  have h1 : z = ‖z‖ • torusRotation 1 (fun _ => Circle.exp (Complex.arg (z 0))) (coordVec 0 1) := by
    have hz : z = coordVec 0 (z 0) := by
      ext j
      rw [Subsingleton.elim j 0]
      simp
    have hn : ‖z‖ = ‖z 0‖ := by
      conv_lhs => rw [hz]
      exact norm_coordVec _ _
    ext j
    rw [Subsingleton.elim j 0, hn, PiLp.smul_apply, torusRotation_apply, Circle.coe_exp]
    simp
  conv_lhs => rw [h1]
  rw [Q.apply_smul, hQ _ ⟨_, rfl⟩, mul_comm]

/-- An invariant form of odd degree vanishes. -/
theorem IsInvariant.plane_eq_zero_of_odd {d : ℕ} (hd : Odd d) {Q : Form (CSpace 1) d}
    (hQ : IsInvariant (torusGroup 1) Q) (z : CSpace 1) : Q z = 0 := by
  have h1 := hQ.eq_mul_norm_pow (-z)
  rw [norm_neg, ← hQ.eq_mul_norm_pow, ← neg_one_smul ℝ z, Q.apply_smul, hd.neg_one_pow] at h1
  linarith

/-- **Common planes.** Let `n ≥ 2 + ∑ᵢ ⌈dᵢ/2⌉`. Any continuous fields of forms of degrees
`d₁, …, dₘ` over the oriented planes in `ℝⁿ` have a common plane on which the `i`th form is a
multiple of `|y|^{dᵢ}` if `dᵢ` is even, and zero if `dᵢ` is odd. -/
theorem exists_common_plane {n m : ℕ} {d : Fin m → ℕ} (hn : 2 + ∑ i, ⌈(d i : ℝ) / 2⌉₊ ≤ n)
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) 2 (d i)) :
    ∃ V : OrientedSubspace (EuclideanSpace ℝ (Fin n)) 2, ∀ i,
      (∃ c : ℝ, ∀ y, (P i).form V y = c * ‖y‖ ^ d i) ∧ (Odd (d i) → ∀ y, (P i).form V y = 0) := by
  have hn' : 2 * 1 + ∑ i, weightDegree (d i) 1 ≤ n := by simpa only [weightDegree_one] using hn
  let o : Orientation ℝ (CSpace 1) (Fin (2 * 1)) :=
    (finBasisOfFinrankEq ℝ (CSpace 1) (finrank_cspace 1)).orientation
  obtain ⟨X, hX⟩ := theorem_A_fields hn' o P
  refine ⟨.image (finrank_cspace 1) o X, fun i =>
    ⟨⟨(P i).restrict (finrank_cspace 1) o X (coordVec 0 1), fun y => ?_⟩, fun hd y => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := X.equivRange.surjective y
    refine ((hX i).eq_mul_norm_pow z).trans ?_
    exact congrArg (fun t : ℝ => _ * t ^ d i) (X.equivRange.norm_map z).symm
  · obtain ⟨z, rfl⟩ := X.equivRange.surjective y
    exact (hX i).plane_eq_zero_of_odd hd z

/-- **Common planes, even degrees.** Any continuous fields of forms of even degrees `2r₁, …, 2rₘ`
over the oriented planes in `ℝⁿ`, `n ≥ 2 + r₁ + … + rₘ`, have a common plane on which the `i`th form
is a multiple of `|y|^{2rᵢ}` for every `i`. -/
theorem exists_common_plane_even {n m : ℕ} {r : Fin m → ℕ} (hn : 2 + ∑ i, r i ≤ n)
    (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) 2 (2 * r i)) :
    ∃ V : OrientedSubspace (EuclideanSpace ℝ (Fin n)) 2, ∀ i, ∃ c : ℝ, ∀ y,
      (P i).form V y = c * ‖y‖ ^ (2 * r i) := by
  obtain ⟨V, hV⟩ := exists_common_plane (d := fun i => 2 * r i) (n := n) (by
    refine le_trans (le_of_eq ?_) hn
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ceil_half]
    omega) P
  exact ⟨V, fun i => (hV i).1⟩

/-- **Common planes, odd degrees.** Any continuous fields of forms of odd degrees `d₁, …, dₘ` over
the oriented planes in `ℝⁿ`, `n ≥ 2 + ∑ᵢ (dᵢ + 1)/2`, have a common plane on which all forms
vanish. -/
theorem exists_common_plane_odd {n m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, Odd (d i))
    (hn : 2 + ∑ i, (d i + 1) / 2 ≤ n) (P : ∀ i, FormField (EuclideanSpace ℝ (Fin n)) 2 (d i)) :
    ∃ V : OrientedSubspace (EuclideanSpace ℝ (Fin n)) 2, ∀ i y, (P i).form V y = 0 := by
  obtain ⟨V, hV⟩ := exists_common_plane (n := n) (by simpa only [ceil_half] using hn) P
  exact ⟨V, fun i => (hV i).2 (hd i)⟩

/-! ### Compressions of symmetric matrices -/

/-- The quadratic form `y ↦ yᵀ A y`. -/
def matrixForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Form (EuclideanSpace ℝ (Fin n)) 2 :=
  let x (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  ∑ i, ∑ j, A i j • ⟨(x i : C(_, ℝ)) * (x j : C(_, ℝ)),
    mul_mem_formSpace (functional_mem_formSpace _) (functional_mem_formSpace _)⟩

theorem matrixForm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    matrixForm A y = y.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  let ev : Form (EuclideanSpace ℝ (Fin n)) 2 →ₗ[ℝ] ℝ :=
    { toFun := fun Q => Q y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev (matrixForm A) = _
  rw [matrixForm, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change A i j * (y i * y j) = y i * (A i j * y j)
  ring

/-- Every quadratic form on `ℝⁿ` is `y ↦ yᵀ A y` for a symmetric matrix `A`. -/
theorem exists_matrixForm {n : ℕ} (Q : Form (EuclideanSpace ℝ (Fin n)) 2) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧ matrixForm A = Q := by
  obtain ⟨B, hB, hQ⟩ := exists_bilin Q
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ⟨.of fun i j => B (b i) (b j), Matrix.IsSymm.ext fun i j => hB _ _, Form.ext fun y => ?_⟩
  rw [matrixForm_apply, hQ]
  conv_rhs => rw [← b.sum_repr y]
  rw [LinearMap.map_sum₂, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, mulVec, dotProduct, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- A symmetric `2 × 2` matrix whose quadratic form is `c(a² + b²)` is `c` times the identity. -/
theorem eq_smul_one_of_quadratic {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsSymm) {c : ℝ}
    (h : ∀ a b : ℝ, ![a, b] ⬝ᵥ B *ᵥ ![a, b] = c * (a ^ 2 + b ^ 2)) : B = c • 1 := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  have h4 := hB.apply 0 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one] at h1 h2 h3
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The matrix with the columns `X(1)` and `X(i)` of an isometry `X : ℂ → ℝⁿ`. -/
def planeMatrix {n : ℕ} (X : CSpace 1 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin 2) ℝ :=
  .of fun k => ![X (coordVec 0 1) k, X (coordVec 0 Complex.I) k]

theorem planeMatrix_mulVec {n : ℕ} (X : CSpace 1 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    planeMatrix X *ᵥ ![a, b] = (X (coordVec 0 ⟨a, b⟩)).ofLp := by
  rw [isometry_coordVec]
  ext k
  simp [planeMatrix, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem quadratic_compression {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    w ⬝ᵥ (Xᵀ * A * X) *ᵥ w = (X *ᵥ w) ⬝ᵥ A *ᵥ (X *ᵥ w) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **Common compressions.** Any `m` real symmetric `n × n` matrices `A₁, …, Aₘ` have a common
compression to a plane that is a multiple of the identity if and only if `n ≥ m + 2`. The planes are
given by the `n × 2` matrices `X` with orthonormal columns, and the compression of `A` is
`Xᵀ A X`. -/
theorem compression_iff {n m : ℕ} :
    (∀ A : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (A i).IsSymm) →
      ∃ X : Matrix (Fin n) (Fin 2) ℝ, Xᵀ * X = 1 ∧ ∀ i, ∃ c : ℝ, Xᵀ * A i * X = c • 1) ↔
      m + 2 ≤ n := by
  have hr : AlwaysRestricts (torusGroup 1) (fun _ : Fin m => 2) n ↔ m + 2 ≤ n := by
    rw [alwaysRestricts_torus_one_iff]
    simp [add_comm]
  rw [← hr]
  constructor
  · intro h Q
    choose A hA hQ using fun i => exists_matrixForm (Q i)
    obtain ⟨M, hM, hMA⟩ := h A hA
    let φ : CSpace 1 →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun z => WithLp.toLp 2 (M *ᵥ ![(z 0).re, (z 0).im])
        map_add' := fun z w => by
          ext k
          simp [mulVec, dotProduct, Fin.sum_univ_two]
          ring
        map_smul' := fun c z => by
          ext k
          simp [mulVec, dotProduct, Fin.sum_univ_two]
          ring }
    have hnorm (z : CSpace 1) : ‖z‖ ^ 2 = (z 0).re ^ 2 + (z 0).im ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hφ (z : CSpace 1) (c : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (hB : Mᵀ * B * M = c • 1) :
        (φ z).ofLp ⬝ᵥ B *ᵥ (φ z).ofLp = c * ‖z‖ ^ 2 := by
      refine (quadratic_compression B M _).symm.trans ?_
      rw [hB, hnorm, smul_mulVec, one_mulVec]
      simp [dotProduct, Fin.sum_univ_two]
      ring
    let X : CSpace 1 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toLinearMap := φ
        norm_map' := fun z => by
          have h1 := hφ z 1 1 (by rw [Matrix.mul_one, hM, one_smul])
          rw [one_mulVec, one_mul] at h1
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Eq.trans ?_ h1)
          rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
          exact Finset.sum_congr rfl fun k _ => sq _ }
    refine ⟨X, fun i g _ z => ?_⟩
    obtain ⟨c, hc⟩ := hMA i
    have h1 (z : CSpace 1) : (Q i).comp X.toContinuousLinearMap z = c * ‖z‖ ^ 2 := by
      rw [← hQ i]
      exact (matrixForm_apply _ _).trans (hφ z c (A i) hc)
    rw [h1, h1, g.norm_map]
  · intro h A hA
    obtain ⟨X, hX⟩ := h fun i => matrixForm (A i)
    have hnorm (a b : ℝ) : ‖(coordVec 0 ⟨a, b⟩ : CSpace 1)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [norm_coordVec, Complex.sq_norm, Complex.normSq_apply]
      ring
    have key (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsSymm) (c : ℝ)
        (h : ∀ z, matrixForm B (X z) = c * ‖z‖ ^ 2) :
        (planeMatrix X)ᵀ * B * planeMatrix X = c • 1 := by
      refine eq_smul_one_of_quadratic ?_ fun a b => ?_
      · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
      · rw [quadratic_compression, planeMatrix_mulVec, ← matrixForm_apply, h, hnorm]
    refine ⟨planeMatrix X, ?_, fun i => ⟨matrixForm (A i) (X (coordVec 0 1)), ?_⟩⟩
    · have h1 := key 1 isSymm_one 1 fun z => by
        rw [matrixForm_apply, one_mulVec, one_mul, ← X.norm_map, EuclideanSpace.real_norm_sq_eq,
          dotProduct]
        exact Finset.sum_congr rfl fun k _ => (sq _).symm
      rwa [Matrix.mul_one, one_smul] at h1
    · exact key (A i) (hA i) _ fun z => (hX i).eq_mul_norm_pow z

end SymRestr
