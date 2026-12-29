module

public import SymRestr.Cylinders
public import SymRestr.TheoremAPlanes
public import Mathlib.Algebra.Order.Star.Real

/-!
# Ellipsoids without invariant norms at finite distance

Let `k ≥ 1` and `n < m + k`. The ellipsoid norms `Nᵢ(y) = (|y|² + κ ⟨e_i, y⟩²)^{1/2}` on `ℝⁿ` for
`i ≤ min {m, n}`, repeated if `m > n`, show that the linear dependence on `m` in Theorem F(i) is
necessary: for every constant `C` and large `κ` there are no `k`-dimensional subspace `V`,
orthogonal complex structure `J` on `V` and `J`-invariant norms `νᵢ` on `V` with `νᵢ ≤ Nᵢ ≤ C νᵢ`
for all `i`. The torus of a decomposition of `V` into orthogonal planes contains such a `J`.

* `SymRestr.rankOneNorm κ e`: the norm `y ↦ (|y|² + κ⟨e, y⟩²)^{1/2}`;
* `SymRestr.remark_6_4_rank_one`: the statement for the norms `Nᵢ` with an explicit `κ`;
* `SymRestr.remark_6_4`, `SymRestr.remark_6_4_torus`: if any `m` ellipsoid norms on `ℝⁿ` are within
  a factor `C` of norms on a common `k`-dimensional subspace which are invariant under an orthogonal
  complex structure, or under the torus of a decomposition into planes, then `n ≥ m + k`.
-/

@[expose] public section

noncomputable section

open Set Module Matrix

namespace SymRestr

variable {n m k : ℕ}

local notation "ℝ^[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The norm `y ↦ (|y|² + κ⟨e, y⟩²)^{1/2}`. -/
def rankOneNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (κ : ℝ) (e y : E) : ℝ :=
  √(‖y‖ ^ 2 + κ * inner ℝ e y ^ 2)

/-- For `κ ≥ 0` the norm `y ↦ (|y|² + κ⟨e, y⟩²)^{1/2}` is an ellipsoid norm: it is `(yᵀQy)^{1/2}`
for the positive definite matrix `Q = 1 + κ e eᵀ`. -/
theorem exists_posDef_rankOneNorm {κ : ℝ} (hκ : 0 ≤ κ) (e : ℝ^[n]) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef ∧ ∀ y, rankOneNorm κ e y = √(matrixForm Q y) := by
  refine ⟨1 + κ • vecMulVec e.ofLp e.ofLp, PosDef.one.add_posSemidef (.smul ?_ hκ), fun y => ?_⟩
  · simpa using posSemidef_vecMulVec_self_star e.ofLp
  · rw [rankOneNorm, matrixForm_apply, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      smul_eq_mul, smul_eq_mul, dotProduct_comm e.ofLp, ← sq]
    simp only [dotProduct, sq]

/-- Let `n < m + k` and let `V ⊆ ℝⁿ` have dimension `k ≥ 1`. One of the vectors `e_i` with
`i ≤ min {m, n}` has a projection `v` to `V` with `|v|² ≥ 1/n`. -/
theorem exists_large_projection [NeZero n] (hk : 1 ≤ k) (hn : n < m + k) {V : Submodule ℝ ℝ^[n]}
    (hV : finrank ℝ V = k) : ∃ i : Fin m, (1 : ℝ) ≤ n *
      ‖V.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin n) ℝ (Fin.ofNat n i))‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  by_contra! h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hs := sum_norm_sq_projection b V
  rw [hV] at hs
  have hlt (l : Fin n) (hl : l.val < m) :
      ‖V.orthogonalProjectionOnto (b l)‖ ^ 2 < 1 / n := by
    have h1 := h ⟨l, hl⟩
    rw [show Fin.ofNat n (⟨l, hl⟩ : Fin m).val = l from Fin.ext (Nat.mod_eq_of_lt l.2)] at h1
    rwa [lt_div_iff₀ hn0, mul_comm]
  have hle (l : Fin n) : ‖V.orthogonalProjectionOnto (b l)‖ ^ 2 ≤ 1 := by
    refine pow_le_one₀ (norm_nonneg _) ((V.norm_orthogonalProjectionOnto_apply_le _).trans ?_)
    exact (b.orthonormal.1 l).le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hmn : n ≤ m
  · have h1 : ∑ l, ‖V.orthogonalProjectionOnto (b l)‖ ^ 2 < ∑ _l : Fin n, (1 / n : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun l _ => hlt l (l.2.trans_le hmn)
    rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hn0.ne'] at h1
    linarith
  · push Not at hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
    rw [Fin.sum_univ_add] at hs
    have h1 : ∑ l : Fin m, ‖V.orthogonalProjectionOnto (b (Fin.castAdd d l))‖ ^ 2 ≤
        ∑ _l : Fin m, (1 / (m + d : ℕ) : ℝ) :=
      Finset.sum_le_sum fun l _ => (hlt _ l.2).le
    have h2 : ∑ l : Fin d, ‖V.orthogonalProjectionOnto (b (Fin.natAdd m l))‖ ^ 2 ≤
        ∑ _l : Fin d, (1 : ℝ) := Finset.sum_le_sum fun l _ => hle _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    have h3 : (m : ℝ) / (m + d : ℕ) < 1 := by
      rw [div_lt_one hn0]
      exact_mod_cast hmn
    have h4 : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    linarith

/-- **Remark 6.4 for the norms `Nᵢ`.** Let `k ≥ 1`, `n < m + k` and `κ = nC²`. For the norms
`Nᵢ(y) = (|y|² + κ⟨e_i, y⟩²)^{1/2}` on `ℝⁿ`, where the index `i` of the basis vector is taken
modulo `n`, there are no `k`-dimensional subspace `V`, orthogonal complex structure `J` on `V` and
`J`-invariant norms `νᵢ` on `V` with `νᵢ ≤ Nᵢ ≤ C νᵢ` on `V` for all `i`. -/
theorem remark_6_4_rank_one [NeZero n] (hk : 1 ≤ k) (hn : n < m + k) (C : ℝ) :
    ¬∃ (V : Submodule ℝ ℝ^[n]) (J : V →L[ℝ] V) (ν : Fin m → Seminorm ℝ V),
      finrank ℝ V = k ∧ IsOrthogonalComplexStructure J ∧ (∀ i y, ν i (J y) = ν i y) ∧
        ∀ i (y : V),
          ν i y ≤ rankOneNorm (n * C ^ 2) (EuclideanSpace.basisFun (Fin n) ℝ (Fin.ofNat n i))
            (y : ℝ^[n]) ∧
          rankOneNorm (n * C ^ 2) (EuclideanSpace.basisFun (Fin n) ℝ (Fin.ofNat n i)) (y : ℝ^[n]) ≤
            C * ν i y := by
  rintro ⟨V, J, ν, hV, hJ, hνJ, hν⟩
  obtain ⟨i, hi⟩ := exists_large_projection hk hn hV
  set e := EuclideanSpace.basisFun (Fin n) ℝ (Fin.ofNat n i)
  set v := V.orthogonalProjectionOnto e
  have hv0 : 0 < ‖v‖ := (norm_nonneg _).lt_of_ne' fun h => by
    rw [h] at hi
    norm_num at hi
  have hin (y : V) : inner ℝ e (y : ℝ^[n]) = inner ℝ v y :=
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _).symm
  have h1 : rankOneNorm (n * C ^ 2) e (v : ℝ^[n]) = √(‖v‖ ^ 2 + n * C ^ 2 * (‖v‖ ^ 2) ^ 2) := by
    rw [rankOneNorm, hin, real_inner_self_eq_norm_sq]
    rfl
  have h2 : rankOneNorm (n * C ^ 2) e (J v : ℝ^[n]) = ‖v‖ := by
    rw [rankOneNorm, hin, real_inner_comm, hJ.inner_map_self]
    change √(‖J v‖ ^ 2 + _) = _
    rw [hJ.norm_map, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq hv0.le]
  have h3 : √(‖v‖ ^ 2 + n * C ^ 2 * (‖v‖ ^ 2) ^ 2) ≤ |C| * ‖v‖ := by
    rw [← h1]
    refine ((hν i v).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _))).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
    rw [← hνJ]
    exact (hν i (J v)).1.trans h2.le
  have h4 := (Real.sqrt_le_left (by positivity)).1 h3
  rw [mul_pow, sq_abs] at h4
  have h5 : C ^ 2 * ‖v‖ ^ 2 * 1 ≤ C ^ 2 * ‖v‖ ^ 2 * (n * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hi (by positivity)
  have h6 : 0 < ‖v‖ ^ 2 := by positivity
  linarith

/-- **Remark 6.4.** Let `k ≥ 1` and let `C` be a constant. Suppose that for any `m` ellipsoid norms
`Nᵢ(y) = (yᵀQᵢy)^{1/2}` on `ℝⁿ` there are a `k`-dimensional subspace `V`, an orthogonal complex
structure `J` on `V` and `J`-invariant norms `νᵢ` on `V` with `νᵢ ≤ Nᵢ ≤ C νᵢ` on `V` for all `i`.
Then `n ≥ m + k`. -/
theorem remark_6_4 (hk : 1 ≤ k) (C : ℝ)
    (h : ∀ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) →
      ∃ (V : Submodule ℝ ℝ^[n]) (J : V →L[ℝ] V) (ν : Fin m → Seminorm ℝ V),
        finrank ℝ V = k ∧ IsOrthogonalComplexStructure J ∧ (∀ i y, ν i (J y) = ν i y) ∧
          ∀ i (y : V), ν i y ≤ √(matrixForm (Q i) y) ∧ √(matrixForm (Q i) y) ≤ C * ν i y) :
    m + k ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · obtain ⟨V, -, -, hV, -⟩ := h (fun _ => 1) fun _ => PosDef.one
    have h1 := V.finrank_le
    rw [hV, finrank_euclideanSpace_fin] at h1
    omega
  · have : NeZero n := ⟨hn0.ne'⟩
    by_contra! hn
    choose Q hQ hQN using fun i : Fin m => exists_posDef_rankOneNorm
      (κ := n * C ^ 2) (by positivity) (EuclideanSpace.basisFun (Fin n) ℝ (Fin.ofNat n i))
    obtain ⟨V, J, ν, hV, hJ, hνJ, hν⟩ := h Q hQ
    refine remark_6_4_rank_one hk hn C ⟨V, J, ν, hV, hJ, hνJ, fun i y => ?_⟩
    rw [hQN]
    exact hν i y

/-- **Remark 6.4 for the torus.** Let `s ≥ 1` and let `C` be a constant. Suppose that for any `m`
ellipsoid norms `Nᵢ(y) = (yᵀQᵢy)^{1/2}` on `ℝⁿ` there are a linear isometry `X : ℂˢ → ℝⁿ`, that is,
a `2s`-dimensional subspace `V` with a decomposition into `s` orthogonal oriented planes, and norms
`νᵢ` on `V` invariant under the rotations of the `s` planes with `νᵢ ≤ Nᵢ ≤ C νᵢ` on `V` for all
`i`. Then `n ≥ m + 2s`. -/
theorem remark_6_4_torus {s : ℕ} (hs : 1 ≤ s) (C : ℝ)
    (h : ∀ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) →
      ∃ (X : CSpace s →ₗᵢ[ℝ] ℝ^[n]) (ν : Fin m → Seminorm ℝ (CSpace s)),
        (∀ i, ∀ g ∈ torusGroup s, ∀ z, ν i (g z) = ν i z) ∧
          ∀ i z, ν i z ≤ √(matrixForm (Q i) (X z)) ∧ √(matrixForm (Q i) (X z)) ≤ C * ν i z) :
    m + 2 * s ≤ n := by
  refine remark_6_4 (k := 2 * s) (by omega) C fun Q hQ => ?_
  obtain ⟨X, ν, hν, hνQ⟩ := h Q hQ
  let g := X.equivRange
  obtain ⟨J, hJ, hg⟩ := exists_complexStructure g
  refine ⟨_, J, fun i => (ν i).comp g.symm.toLinearEquiv.toLinearMap,
    (LinearMap.finrank_range_of_inj X.injective).trans (finrank_cspace s), hJ, fun i y => ?_,
    fun i y => ?_⟩
  · obtain ⟨z, rfl⟩ := g.surjective y
    rw [← hg]
    change ν i (g.symm (g (stdComplexStructure s z))) = ν i (g.symm (g z))
    rw [g.symm_apply_apply, g.symm_apply_apply,
      ← (isOrthogonalComplexStructure_std s).expCircle_pi_div_two, expCircle_stdComplexStructure]
    exact hν i _ (circleGroup_le s ⟨_, rfl⟩) z
  · obtain ⟨z, rfl⟩ := g.surjective y
    change ν i (g.symm (g z)) ≤ √(matrixForm (Q i) (X z)) ∧
      √(matrixForm (Q i) (X z)) ≤ C * ν i (g.symm (g z))
    rw [g.symm_apply_apply]
    exact hνQ i z

end SymRestr
