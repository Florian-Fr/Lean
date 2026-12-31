module

public import TopComb.Hedetniemi.KU.NullFamily
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-!
# Clifford operators and trivial multiples of the tautological line bundle

The exterior algebra of `ℝⁿ` has the orthonormal basis `e_S = e_{s₁} ∧ ⋯ ∧ e_{sₘ}`, indexed by the
subsets `S = {s₁ < ⋯ < sₘ}` of `Fin n`. In this basis the difference
`c_i = e_i ∧ · - ι_{e_i}` of the exterior multiplication by the `i`-th basis vector and the
contraction with it is a signed permutation: `c_i e_S` is `± e_{S ∆ {i}}`, where the sign is the
parity of the number of elements of `S` that are at most `i`. The matrices `cliffordMatrix i` of
these operators are skew-symmetric (`cliffordMatrix_transpose`) and satisfy
`c_i c_j + c_j c_i = -2 δ_ij` (`cliffordMatrix_anticomm`). Hence `x₀ + ∑ x_i c_i` is orthogonal for
unit vectors `x`.

* `trivialSignBundle_two_pow`: the `2^(b-1)`-fold sum of the tautological line bundle over
  `ℝP^{b-1}` is trivial;
* `trivialSignBundle_four_four`: the fourfold sum over `ℝP³` is trivial, by left multiplication
  with unit quaternions;
* `trivialSignBundle_iff`: the bundle is trivial if and only if the free involution
  `(z, v) ↦ (-z, -v)` of `S^{b-1} × ℝᵏ` is conjugate to `(z, v) ↦ (-z, v)` by a homeomorphism that
  is a linear isometry on each fibre.

The first two are Lemma 9 of *Counterexamples to the topological Hedetniemi conjecture*.
-/

@[expose] public section

noncomputable section
open Matrix Finset
open TopComb.Hedetniemi.Height

namespace TopComb.Hedetniemi

section Clifford
variable {n : ℕ}

/-- The sign of `c_i e_S`, the parity of the number of elements of `S` that are at most `i`: an
element below `i` changes the sign of both the exterior multiplication and the contraction, and the
contraction occurs with a minus sign if `i ∈ S`. -/
def cliffordSign (i : Fin n) (S : Finset (Fin n)) : ℝ := (-1) ^ #{j ∈ S | j ≤ i}

theorem cliffordSign_mul_self (i : Fin n) (S : Finset (Fin n)) :
    cliffordSign i S * cliffordSign i S = 1 := by
  rw [cliffordSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Adding or removing the element `j` changes the sign of `c_i` if and only if `j ≤ i`. -/
theorem cliffordSign_symmDiff (i j : Fin n) (S : Finset (Fin n)) :
    cliffordSign i (symmDiff S {j}) = (if j ≤ i then -1 else 1) * cliffordSign i S := by
  by_cases hj : j ∈ S
  · have hS : symmDiff S {j} = S.erase j := by
      ext a
      by_cases ha : a = j <;> simp [Finset.mem_symmDiff, ha, hj]
    rw [hS, cliffordSign, cliffordSign, Finset.filter_erase]
    split_ifs with h
    · have hm : j ∈ S.filter (· ≤ i) := Finset.mem_filter.mpr ⟨hj, h⟩
      rw [← Finset.card_erase_add_one hm, pow_succ]
      ring
    · rw [Finset.erase_eq_of_notMem (s := S.filter (· ≤ i)) (a := j)
        (fun hm => h (Finset.mem_filter.mp hm).2), one_mul]
  · have hS : symmDiff S {j} = insert j S := by
      ext a
      by_cases ha : a = j <;> simp [Finset.mem_symmDiff, ha, hj]
    rw [hS, cliffordSign, cliffordSign, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hj (Finset.mem_filter.mp hm).1), pow_succ]
      ring
    · rw [one_mul]

/-- The matrix of the operator `c_i = e_i ∧ · - ι_{e_i}` on the exterior algebra of `ℝⁿ` in the
basis indexed by the subsets of `Fin n`. -/
def cliffordMatrix (i : Fin n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  Matrix.of fun T S => if T = symmDiff S {i} then cliffordSign i S else 0

theorem cliffordMatrix_apply (i : Fin n) (T S : Finset (Fin n)) :
    cliffordMatrix i T S = if T = symmDiff S {i} then cliffordSign i S else 0 := rfl

/-- The operators `c_i` are skew-symmetric. -/
theorem cliffordMatrix_transpose (i : Fin n) : (cliffordMatrix i)ᵀ = -cliffordMatrix i := by
  ext T S
  rw [Matrix.transpose_apply, Matrix.neg_apply, cliffordMatrix_apply, cliffordMatrix_apply]
  by_cases h : T = symmDiff S {i}
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (symmDiff_symmDiff_cancel_right _ _).symm,
      cliffordSign_symmDiff, ite_eq_left le_rfl, neg_one_mul]
  · have h' : ¬S = symmDiff T {i} := fun hS => h (by rw [hS, symmDiff_symmDiff_cancel_right])
    rw [ite_eq_right h, ite_eq_right h', neg_zero]

theorem cliffordMatrix_mul_apply (i j : Fin n) (T S : Finset (Fin n)) :
    (cliffordMatrix i * cliffordMatrix j) T S =
      if T = symmDiff (symmDiff S {j}) {i} then
        (if j ≤ i then -1 else 1) * (cliffordSign i S * cliffordSign j S) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (symmDiff S {j})]
  · rw [cliffordMatrix_apply, cliffordMatrix_apply, ite_eq_left rfl, cliffordSign_symmDiff]
    split_ifs <;> ring
  · intro U _ hU
    rw [cliffordMatrix_apply j, ite_eq_right hU, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The relations `c_i c_j + c_j c_i = -2 δ_ij`. -/
theorem cliffordMatrix_anticomm (i j : Fin n) :
    cliffordMatrix i * cliffordMatrix j + cliffordMatrix j * cliffordMatrix i =
      (if i = j then -2 else 0 : ℝ) • 1 := by
  ext T S
  rw [Matrix.add_apply, cliffordMatrix_mul_apply, cliffordMatrix_mul_apply,
    symmDiff_right_comm S {i} {j}]
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [symmDiff_symmDiff_cancel_right, ite_eq_left rfl, cliffordSign_mul_self,
      ite_eq_left le_rfl]
    split_ifs <;> norm_num
  · rw [ite_eq_right hij, zero_mul]
    split_ifs with h h1 h2 h2
    · exact absurd (le_antisymm h2 h1) hij
    · ring
    · ring
    · exact absurd (le_total i j) (by tauto)
    · norm_num

/-- The operator `x₀ + ∑ x_i c_i` on the exterior algebra of `ℝⁿ` for `x ∈ ℝⁿ⁺¹`. -/
def cliffordCombination (x : Height.W (n + 1)) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  x 0 • 1 + ∑ i : Fin n, x i.succ • cliffordMatrix i

theorem cliffordCombination_neg (x : Height.W (n + 1)) :
    cliffordCombination (-x) = -cliffordCombination x := by
  simp only [cliffordCombination, PiLp.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_add]

theorem continuous_cliffordCombination : Continuous (cliffordCombination (n := n)) :=
  ((PiLp.continuous_apply 2 _ _).smul continuous_const).add
    (continuous_finsetSum _ fun _ _ => (PiLp.continuous_apply 2 _ _).smul continuous_const)

theorem sum_cliffordMatrix_mul_self (y : Fin n → ℝ) :
    (∑ i, y i • cliffordMatrix i) * (∑ i, y i • cliffordMatrix i) = -(∑ i, y i ^ 2) • 1 := by
  have h : (2 : ℝ) • ((∑ i, y i • cliffordMatrix i) * (∑ i, y i • cliffordMatrix i)) =
      (2 : ℝ) • (-(∑ i, y i ^ 2) • (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)) := by
    have h1 : (∑ i, y i • cliffordMatrix i) * (∑ i, y i • cliffordMatrix i) =
        ∑ i, ∑ j, (y i * y j) • (cliffordMatrix i * cliffordMatrix j) := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
      exact Finset.sum_comm
    have h2 : (∑ i, y i • cliffordMatrix i) * (∑ i, y i • cliffordMatrix i) =
        ∑ i, ∑ j, (y i * y j) • (cliffordMatrix j * cliffordMatrix i) := by
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm (y j) (y i)]
    have h3 : ∀ i j, (y i * y j) • (cliffordMatrix i * cliffordMatrix j) +
        (y i * y j) • (cliffordMatrix j * cliffordMatrix i) =
        if i = j then (-(2 * y i ^ 2)) • (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
          else 0 := by
      intro i j
      rw [← smul_add, cliffordMatrix_anticomm, smul_smul]
      split_ifs with hij
      · subst j
        congr 1
        ring
      · rw [mul_zero, zero_smul]
    rw [two_smul]
    nth_rewrite 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, h3, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_smul, smul_smul, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg]
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h

/-- The operator `x₀ + ∑ x_i c_i` is orthogonal for unit vectors `x`. -/
theorem cliffordCombination_mem_orthogonalGroup {x : Height.W (n + 1)} (hx : ‖x‖ = 1) :
    cliffordCombination x ∈ orthogonalGroup (Finset (Fin n)) ℝ := by
  rw [mem_orthogonalGroup_iff]
  have hT : star (cliffordCombination x) =
      x 0 • 1 - ∑ i : Fin n, x i.succ • cliffordMatrix i := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, cliffordCombination,
      transpose_add, transpose_smul, transpose_one, transpose_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    simp only [transpose_smul, cliffordMatrix_transpose, smul_neg]
  have hn : x 0 ^ 2 + ∑ i : Fin n, x i.succ ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_succ] at h
    exact h.symm
  change cliffordCombination x * star (cliffordCombination x) = 1
  have hm : ∀ M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ,
      (x 0 • 1 + M) * (x 0 • 1 - M) = x 0 ^ 2 • 1 - M * M := by
    intro M
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [smul_add, smul_smul, ← pow_two (x 0)]
    abel
  rw [hT, cliffordCombination, hm, sum_cliffordMatrix_mul_self, ← sub_smul, sub_neg_eq_add, hn,
    one_smul]

/-- The `2^(b-1)`-fold sum of the tautological line bundle over `ℝP^{b-1}` is trivial. This is
Lemma 9 of *Counterexamples to the topological Hedetniemi conjecture* for `k = 2^(b-1)`; there
`b ≥ 3` is assumed. -/
theorem trivialSignBundle_two_pow {b : ℕ} (hb : 1 ≤ b) : TrivialSignBundle (2 ^ (b - 1)) b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [Nat.add_sub_cancel]
  let e : Finset (Fin n) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨⟨fun z => reindexAlgEquiv ℝ ℝ e (cliffordCombination z.val), ?_⟩, fun z => ?_,
    fun z => ?_⟩
  · exact (continuous_cliffordCombination.comp continuous_subtype_val).matrix_submatrix _ _
  · have h := cliffordCombination_mem_orthogonalGroup (mem_sphere_zero_iff_norm.mp z.2)
    rw [mem_orthogonalGroup_iff] at h ⊢
    have h' := congrArg (reindexAlgEquiv ℝ ℝ e) h
    rw [map_mul, map_one] at h'
    exact h'
  · change reindexAlgEquiv ℝ ℝ e (cliffordCombination (-z.val)) = _
    rw [cliffordCombination_neg, map_neg]
    rfl

end Clifford

section Quaternion

/-- The matrix of the left multiplication by the quaternion `z₀ + z₁ i + z₂ j + z₃ k`. -/
def quaternionMatrix (z : Height.W 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![z 0, -z 1, -z 2, -z 3;
    z 1, z 0, -z 3, z 2;
    z 2, z 3, z 0, -z 1;
    z 3, -z 2, z 1, z 0]

/-- The fourfold sum of the tautological line bundle over `ℝP³` is trivial, by left multiplication
with unit quaternions. This is Lemma 9 of *Counterexamples to the topological Hedetniemi
conjecture* for `k = b = 4`. -/
theorem trivialSignBundle_four_four : TrivialSignBundle 4 4 := by
  refine ⟨⟨fun z => quaternionMatrix z.val, ?_⟩, fun z => ?_, fun z => ?_⟩
  · refine continuous_matrix fun i j => ?_
    have h : ∀ i : Fin 4, Continuous fun z : Metric.sphere (0 : Height.W 4) 1 => z.val i :=
      fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    fin_cases i <;> fin_cases j <;> first | exact h _ | exact (h _).neg
  · have h := EuclideanSpace.real_norm_sq_eq z.val
    rw [mem_sphere_zero_iff_norm.mp z.2, one_pow, Fin.sum_univ_four] at h
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionMatrix]

end Quaternion

section Isometry
variable {k b : ℕ}

/-- The linear isometry of `ℝᵏ` given by an orthogonal matrix. -/
def orthogonalIsometry (M : Matrix (Fin k) (Fin k) ℝ) (hM : M ∈ orthogonalGroup (Fin k) ℝ) :
    Height.W k ≃ₗᵢ[ℝ] Height.W k where
  toFun v := WithLp.toLp 2 (M *ᵥ v.ofLp)
  invFun v := WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp)
  map_add' v w := by simp [mulVec_add]
  map_smul' c v := by simp [mulVec_smul]
  left_inv v := by simp [mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hM]
  right_inv v := by simp [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hM]
  norm_map' v := by
    have h : ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      have hd : ∀ w : Fin k → ℝ, ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
        intro w
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => pow_two _
      rw [hd, dotProduct_mulVec, vecMul_mulVec, (mem_orthogonalGroup_iff' _ _).mp hM, vecMul_one,
        ← hd]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem orthogonalIsometry_apply (M : Matrix (Fin k) (Fin k) ℝ)
    (hM : M ∈ orthogonalGroup (Fin k) ℝ) (v : Height.W k) :
    orthogonalIsometry M hM v = WithLp.toLp 2 (M *ᵥ v.ofLp) := rfl

/-- The `k`-fold sum of the tautological line bundle over `ℝP^{b-1}` is the quotient of
`S^{b-1} × ℝᵏ` by the free involution `(z, v) ↦ (-z, -v)`, and the trivial bundle is the quotient by
`(z, v) ↦ (-z, v)`. The bundle is trivial in the sense of `TrivialSignBundle` if and only if there
is a homeomorphism over the sphere that is a linear isometry on each fibre and conjugates the two
involutions. -/
theorem trivialSignBundle_iff (k b : ℕ) : TrivialSignBundle k b ↔
    ∃ (Φ : (Metric.sphere (0 : Height.W b) 1 × Height.W k) ≃ₜ
        (Metric.sphere (0 : Height.W b) 1 × Height.W k))
      (A : Metric.sphere (0 : Height.W b) 1 → (Height.W k ≃ₗᵢ[ℝ] Height.W k)),
      (∀ z v, Φ (z, v) = (z, A z v)) ∧ ∀ z v, Φ (-z, -v) = (-z, (Φ (z, v)).2) := by
  constructor
  · rintro ⟨F, hF, hodd⟩
    let A := fun z => orthogonalIsometry (F z) (hF z)
    refine ⟨{ toFun := fun q => (q.1, A q.1 q.2)
              invFun := fun q => (q.1, (A q.1).symm q.2)
              left_inv := fun q => Prod.ext rfl ((A q.1).symm_apply_apply _)
              right_inv := fun q => Prod.ext rfl ((A q.1).apply_symm_apply _)
              continuous_toFun := ?_
              continuous_invFun := ?_ }, A, fun _ _ => rfl, fun z v => ?_⟩
    · exact continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp
        ((F.continuous.comp continuous_fst).matrix_mulVec
          ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
    · exact continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp
        ((F.continuous.comp continuous_fst).matrix_transpose.matrix_mulVec
          ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
    · refine Prod.ext rfl ?_
      change WithLp.toLp 2 (F (-z) *ᵥ (-v).ofLp) = WithLp.toLp 2 (F z *ᵥ v.ofLp)
      rw [hodd, WithLp.ofLp_neg, neg_mulVec, mulVec_neg, neg_neg]
  · rintro ⟨Φ, A, hA, hΦ⟩
    have hv : ∀ z v, A z v = (Φ (z, v)).2 := fun z v => by rw [hA]
    refine ⟨⟨fun z => Matrix.of fun i j => A z (EuclideanSpace.single j 1) i, ?_⟩, fun z => ?_,
      fun z => ?_⟩
    · refine continuous_matrix fun i j => ?_
      simp only [Matrix.of_apply, hv]
      exact (PiLp.continuous_apply 2 _ i).comp
        (Φ.continuous.comp (continuous_id.prodMk continuous_const)).snd
    · convert (A z).toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin k) ℝ)
        (EuclideanSpace.basisFun (Fin k) ℝ) using 1
      ext i j
      simp [LinearMap.toMatrix_apply]
    · ext i j
      have h : A (-z) (EuclideanSpace.single j 1) = -A z (EuclideanSpace.single j 1) := by
        have h1 := congrArg Prod.snd (hΦ z (-EuclideanSpace.single j 1))
        rw [neg_neg] at h1
        rw [hv, h1, ← hv, map_neg]
      change A (-z) (EuclideanSpace.single j 1) i = -(A z (EuclideanSpace.single j 1) i)
      rw [h]
      rfl

/-- A trivialization over a real projective space restricts to every projective subspace. -/
theorem TrivialSignBundle.of_le {b' : ℕ} (h : TrivialSignBundle k b) (hb : b' ≤ b) :
    TrivialSignBundle k b' := by
  obtain ⟨F, hF, hodd⟩ := h
  obtain ⟨g, hg⟩ := NullFamily.exists_odd_sphereInclusion hb
  exact ⟨F.comp g, fun z => hF _, fun z => by
    rw [ContinuousMap.comp_apply, hg, hodd, ContinuousMap.comp_apply]⟩

end Isometry

end TopComb.Hedetniemi
