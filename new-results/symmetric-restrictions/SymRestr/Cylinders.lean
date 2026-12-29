module

public import SymRestr.Lib.CapMeasure
public import SymRestr.OneCircle
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Products of cubes without almost round common sections

Let `k ≥ 2`, `0 < ε ≤ 1`, `θ = arccos (1/(1 + ε))` and `t = ⌈(sin θ)^{-(k-1)}⌉ - 1`. Split the
coordinates of `ℝ^{mt}` into `m` blocks of size `t`. The bodies `K₁, …, Kₘ` are given by the
conditions `|yⱼ| ≤ 1` for the coordinates of one block, inside a large ball.

* `SymRestr.HasCommonRoundSection k ε K`: there are a `k`-dimensional subspace `V` and radii
  `aᵢ > 0` with `aᵢ B_V ⊆ Kᵢ ∩ V ⊆ (1 + ε) aᵢ B_V` for all `i`;
* `SymRestr.proposition_6_3`: the bodies `K₁, …, Kₘ ⊆ ℝ^{mt}` have no common `k`-dimensional section
  of this kind; for `m = 1` the body is the cube;
* `SymRestr.rpow_le_inv_sin_pow`: `(sin θ)^{-(k-1)} ≥ (3ε)^{-(k-1)/2}`;
* `SymRestr.le_dimension`: `mt ≥ c_k m ε^{-(k-1)/2}`;
* `SymRestr.theorem_F_order_sharp`, `SymRestr.theorem_F_order_sharp_norms`: for `k = 2` the order
  `m ε^{-1/2}` in Theorem F cannot be improved.
-/

@[expose] public section

noncomputable section

open Set Module Metric

namespace SymRestr

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An origin-symmetric convex body: a compact convex set `K` with `0` in its interior and
`-K = K`. -/
structure IsSymmetricConvexBody (K : Set E) : Prop where
  convex : Convex ℝ K
  isCompact : IsCompact K
  zero_mem_interior : (0 : E) ∈ interior K
  neg_mem : ∀ y ∈ K, -y ∈ K

/-- The bodies `K₁, …, Kₘ` have a common almost round `k`-dimensional section: there are a
`k`-dimensional subspace `V` and radii `aᵢ > 0` with `aᵢ B_V ⊆ Kᵢ ∩ V ⊆ (1 + ε) aᵢ B_V` for all `i`,
where `B_V` is the unit ball of `V`. -/
def HasCommonRoundSection {m : ℕ} (k : ℕ) (ε : ℝ) (K : Fin m → Set E) : Prop :=
  ∃ V : Submodule ℝ E, finrank ℝ V = k ∧ ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧
    ∀ i, closedBall 0 (a i) ∩ V ⊆ K i ∩ V ∧ K i ∩ V ⊆ closedBall 0 ((1 + ε) * a i) ∩ V

/-- The squared lengths of the projections of an orthonormal basis to a subspace `V` have the sum
`dim V`. -/
theorem sum_norm_sq_projection {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) :
    ∑ j, ‖V.orthogonalProjectionOnto (b j)‖ ^ 2 = finrank ℝ V := by
  let c := stdOrthonormalBasis ℝ V
  have h1 (j : ι) : ‖V.orthogonalProjectionOnto (b j)‖ ^ 2 =
      ∑ l, inner ℝ (b j) (c l : E) ^ 2 := by
    rw [← c.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm,
      Real.norm_eq_abs, sq_abs]
  have h2 (l) : ∑ j, inner ℝ (b j) (c l : E) ^ 2 = 1 := by
    have h := b.sum_sq_norm_inner_right (c l : E)
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [h, show ‖(c l : E)‖ = 1 from c.orthonormal.1 l, one_pow]
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l]
  simp

end General

/-! ### The angle and the block size -/

/-- The angle `θ = arccos (1/(1 + ε))`. -/
def capAngle (ε : ℝ) : ℝ := Real.arccos (1 / (1 + ε))

/-- The number `t = ⌈(sin θ)^{-(k-1)}⌉ - 1` with `θ = arccos (1/(1 + ε))`. -/
def blockSize (k : ℕ) (ε : ℝ) : ℕ := ⌈(Real.sin (capAngle ε) ^ (k - 1))⁻¹⌉₊ - 1

variable {k : ℕ} {ε : ℝ}

theorem cos_capAngle (h0 : 0 < ε) : Real.cos (capAngle ε) = 1 / (1 + ε) := by
  refine Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity)) ?_
  rw [div_le_one (by positivity)]
  linarith

/-- `sin² θ = ε(2 + ε)/(1 + ε)²`. -/
theorem sin_sq_capAngle (h0 : 0 < ε) :
    Real.sin (capAngle ε) ^ 2 = ε * (2 + ε) / (1 + ε) ^ 2 := by
  rw [Real.sin_sq, cos_capAngle h0]
  field_simp
  ring

theorem sin_capAngle_pos (h0 : 0 < ε) : 0 < Real.sin (capAngle ε) := by
  have h1 : 0 ≤ Real.sin (capAngle ε) := Real.sin_arccos _ ▸ Real.sqrt_nonneg _
  have h2 : 0 < Real.sin (capAngle ε) ^ 2 := by
    rw [sin_sq_capAngle h0]
    positivity
  exact h1.lt_of_ne' fun h => by simp [h] at h2

theorem sin_capAngle_lt_one (h0 : 0 < ε) : Real.sin (capAngle ε) < 1 := by
  have h1 := Real.sin_sq_add_cos_sq (capAngle ε)
  have h2 : 0 < Real.cos (capAngle ε) := by rw [cos_capAngle h0]; positivity
  nlinarith

/-- The block size satisfies `t < (sin θ)^{-(k-1)}`. -/
theorem blockSize_lt (h0 : 0 < ε) : (blockSize k ε : ℝ) < (Real.sin (capAngle ε) ^ (k - 1))⁻¹ := by
  have h1 : 0 < (Real.sin (capAngle ε) ^ (k - 1))⁻¹ :=
    inv_pos.2 (pow_pos (sin_capAngle_pos h0) _)
  have h2 := Nat.ceil_pos.2 h1
  exact Nat.lt_ceil.1 (by rw [blockSize]; omega)

theorem inv_sin_pow_le (k : ℕ) (ε : ℝ) :
    (Real.sin (capAngle ε) ^ (k - 1))⁻¹ ≤ blockSize k ε + 1 := by
  refine (Nat.le_ceil _).trans ?_
  rw [blockSize]
  norm_cast
  omega

/-- For `k ≥ 2` the block size is positive. -/
theorem blockSize_pos (hk : 2 ≤ k) (h0 : 0 < ε) : 1 ≤ blockSize k ε := by
  have h1 : 1 < (Real.sin (capAngle ε) ^ (k - 1))⁻¹ :=
    (one_lt_inv₀ (pow_pos (sin_capAngle_pos h0) _)).2
      (pow_lt_one₀ (sin_capAngle_pos h0).le (sin_capAngle_lt_one h0) (by omega))
  have h2 := h1.trans_le (inv_sin_pow_le k ε)
  have h3 : (0 : ℝ) < blockSize k ε := by linarith
  exact_mod_cast h3

/-! ### The bodies -/

variable {m t : ℕ}

/-- The body `Kᵢ ⊆ ℝ^{mt}`: the points with `|yⱼ| ≤ 1` for all `j` in the `i`th block of
coordinates, in the ball of radius `2√(mt)`. -/
def blockBody (m t : ℕ) (i : Fin m) : Set (EuclideanSpace ℝ (Fin (m * t))) :=
  {y | (∀ j : Fin t, |y (finProdFinEquiv (i, j))| ≤ 1) ∧ ‖y‖ ≤ 2 * √((m * t : ℕ) : ℝ)}

theorem isSymmetricConvexBody_blockBody (ht : 1 ≤ t) (i : Fin m) :
    IsSymmetricConvexBody (blockBody m t i) := by
  have hc (j : Fin t) : Continuous fun y : EuclideanSpace ℝ (Fin (m * t)) =>
      |y (finProdFinEquiv (i, j))| := by fun_prop
  have hn : 0 < 2 * √((m * t : ℕ) : ℝ) := by
    have : 0 < m * t := Nat.mul_pos (Fin.pos i) ht
    positivity
  have heq : blockBody m t i = (⋂ j : Fin t, {y | |y (finProdFinEquiv (i, j))| ≤ 1}) ∩
      closedBall 0 (2 * √((m * t : ℕ) : ℝ)) := by
    ext y
    simp [blockBody]
  refine ⟨?_, ?_, ?_, fun y hy => ⟨fun j => ?_, ?_⟩⟩
  · rw [heq]
    refine (convex_iInter fun j => ?_).inter (convex_closedBall _ _)
    have h := (convex_closedBall (0 : ℝ) 1).linear_preimage
      ((EuclideanSpace.proj (finProdFinEquiv (i, j)) :
        EuclideanSpace ℝ (Fin (m * t)) →L[ℝ] ℝ)).toLinearMap
    convert h using 1
    ext y
    simp
  · rw [heq]
    exact (isCompact_closedBall _ _).inter_left
      (isClosed_iInter fun j => isClosed_le (hc j) continuous_const)
  · refine mem_interior.2 ⟨(⋂ j : Fin t, {y | |y (finProdFinEquiv (i, j))| < 1}) ∩
      ball 0 (2 * √((m * t : ℕ) : ℝ)), fun y hy => ?_, ?_, ?_⟩
    · rw [heq]
      refine ⟨mem_iInter.2 fun j => ?_, ball_subset_closedBall hy.2⟩
      have h : |y (finProdFinEquiv (i, j))| < 1 := mem_iInter.1 hy.1 j
      exact h.le
    · exact (isOpen_iInter_of_finite fun j => isOpen_lt (hc j) continuous_const).inter isOpen_ball
    · exact ⟨mem_iInter.2 fun j => by simp, mem_ball_self hn⟩
  · simpa using hy.1 j
  · simpa using hy.2

/-- For `m = 1` the body is the cube `[-1, 1]ⁿ`. -/
theorem blockBody_one (t : ℕ) (i : Fin 1) : blockBody 1 t i = {y | ∀ j, |y j| ≤ 1} := by
  ext y
  constructor
  · intro hy j
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [Subsingleton.elim i' i]
    exact hy.1 j'
  · intro hy
    refine ⟨fun j => hy _, ?_⟩
    have h1 : ‖y‖ ^ 2 ≤ ((1 * t : ℕ) : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j, y j ^ 2 ≤ ∑ _j : Fin (1 * t), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => (sq_le_one_iff_abs_le_one _).2 (hy j)
        _ = _ := by simp
    have h2 : ‖y‖ ≤ √((1 * t : ℕ) : ℝ) := Real.le_sqrt_of_sq_le h1
    have h3 := Real.sqrt_nonneg ((1 * t : ℕ) : ℝ)
    linarith

/-! ### The covering argument -/

/-- The bodies `Kᵢ` have no common almost round section of dimension `k` if `t sin^{k-1} θ < 1`. -/
theorem not_hasCommonRoundSection (hk : 2 ≤ k) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (ht : t * Real.sin (capAngle ε) ^ (k - 1) < 1) :
    ¬HasCommonRoundSection k ε (blockBody m t) := by
  rintro ⟨V, hV, a, ha, hK⟩
  let b := EuclideanSpace.basisFun (Fin (m * t)) ℝ
  let p (j : Fin (m * t)) : V := V.orthogonalProjectionOnto (b j)
  have hp (j) (y : V) : inner ℝ (p j) y = (y : EuclideanSpace ℝ (Fin (m * t))) j := by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    simp [b]
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- a coordinate with `|P_V e_j|² ≥ k/n`
  obtain ⟨j₀, hj₀⟩ : ∃ j, (k : ℝ) ≤ (m * t : ℕ) * ‖p j‖ ^ 2 := by
    by_contra! h
    have hs := sum_norm_sq_projection b V
    rw [hV] at hs
    have hn : 0 < m * t := by
      rcases Nat.eq_zero_or_pos (m * t) with h' | h'
      · have h2 := V.finrank_le
        rw [finrank_euclideanSpace_fin, hV, h'] at h2
        omega
      · exact h'
    have : Nonempty (Fin (m * t)) := ⟨⟨0, hn⟩⟩
    have h3 : ∑ j, ((m * t : ℕ) : ℝ) * ‖p j‖ ^ 2 < ∑ _j : Fin (m * t), (k : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
    rw [← Finset.mul_sum, hs] at h3
    simp at h3
  obtain ⟨⟨i, j₁⟩, rfl⟩ := finProdFinEquiv.surjective j₀
  -- the longest projection of a coordinate vector of the `i`th block
  let q (j : Fin t) : V := p (finProdFinEquiv (i, j))
  have : Nonempty (Fin t) := ⟨j₁⟩
  obtain ⟨j₂, hj₂⟩ := Finite.exists_max fun j => ‖q j‖
  set β := ‖q j₂‖ with hβ
  have hkβ : (k : ℝ) ≤ (m * t : ℕ) * β ^ 2 := hj₀.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hj₂ j₁) 2) (Nat.cast_nonneg _))
  have hβ0 : 0 < β := (norm_nonneg _).lt_of_ne' fun h => by
    rw [← hβ] at h
    rw [h] at hkβ
    norm_num at hkβ
    linarith
  -- the radius of a ball in `Kᵢ ∩ V` is at most `1/β`
  have haβ : a i * β ≤ 1 := by
    let y : V := (a i * β⁻¹) • q j₂
    have hy : ‖(y : EuclideanSpace ℝ (Fin (m * t)))‖ = a i := by
      change ‖y‖ = _
      rw [norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg (ha i).le,
        Real.norm_of_nonneg hβ0.le, ← hβ, mul_assoc, inv_mul_cancel₀ hβ0.ne', mul_one]
    have h2 := ((hK i).1 ⟨by rw [mem_closedBall_zero_iff, hy], y.2⟩).1.1 j₂
    rw [← hp, inner_smul_right, real_inner_self_eq_norm_sq] at h2
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h2)
    change a i * β = a i * β⁻¹ * β ^ 2
    field_simp
  -- every unit vector of `V` has angle at most `θ` with some `±P_V e_j`
  have hc0 : 0 < 1 / (1 + ε) := by positivity
  have key (u : V) (hu : ‖u‖ = 1) : ∃ j, β * (1 / (1 + ε)) ≤ |inner ℝ (q j) u| := by
    by_contra! h
    set r₀ := (1 + ε) / β with hr₀
    have hr0 : 0 < r₀ := by positivity
    have h2 : ∀ᶠ r in nhds r₀, (∀ j, r * |inner ℝ (q j) u| < 1) ∧ r < 2 * √((m * t : ℕ) : ℝ) := by
      refine .and (Filter.eventually_all.2 fun j => ?_) (eventually_lt_nhds ?_)
      · refine ((continuous_id.mul continuous_const).tendsto r₀).eventually_lt_const ?_
        have h3 : r₀ * |inner ℝ (q j) u| < r₀ * (β * (1 / (1 + ε))) :=
          mul_lt_mul_of_pos_left (h j) hr0
        refine h3.trans_eq ?_
        rw [hr₀]
        field_simp
      · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hr₀, div_pow, div_lt_iff₀ (by positivity)]
        have h4 : (1 + ε) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith
    obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := (h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi r₀)) |>.exists
    have hr : r₀ < r := hr
    have hr' : 0 < r := hr0.trans hr
    have hn : ‖((r • u : V) : EuclideanSpace ℝ (Fin (m * t)))‖ = r := by
      change ‖r • u‖ = r
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr'.le]
    have h5 := ((hK i).2 ⟨⟨fun j => ?_, hn.trans_le hr2.le⟩, (r • u).2⟩).1
    · rw [mem_closedBall_zero_iff, hn] at h5
      have h6 : (1 + ε) * a i ≤ r₀ := by
        rw [hr₀, le_div_iff₀ hβ0, mul_assoc]
        exact mul_le_of_le_one_right (by positivity) haβ
      linarith
    · rw [← hp, inner_smul_right, abs_mul, abs_of_pos hr']
      exact (hr1 j).le
  -- so the `2t` caps of angular radius `θ` around these directions cover the unit sphere
  let e (j : Fin t) : V := if q j = 0 then β⁻¹ • q j₂ else ‖q j‖⁻¹ • q j
  have he (j) : ‖e j‖ = 1 := by
    by_cases h : q j = 0
    · simp only [e, h, ite_true]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hβ0.le, inv_mul_cancel₀ hβ0.ne']
    · simp only [e, h, ite_false]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have hcover := two_le_mul_of_caps_cover (V := V) (ι := Fin t × Bool)
    (w := fun l => if l.2 then e l.1 else -e l.1) (c := Real.cos (capAngle ε))
    (s := Real.sin (capAngle ε)) (fun l => by split_ifs <;> simp [he])
    (by rw [cos_capAngle h0]; exact hc0.le) (sin_capAngle_pos h0) (Real.cos_sq_add_sin_sq _)
    fun u hu => by
      obtain ⟨j, hj⟩ := key u hu
      have hq : q j ≠ 0 := fun h => by
        rw [h, inner_zero_left, abs_zero] at hj
        exact absurd hj (not_le.2 (by positivity))
      have hq' : 0 < ‖q j‖ := norm_pos_iff.2 hq
      have h2 : Real.cos (capAngle ε) ≤ |inner ℝ (e j) u| := by
        simp only [e, hq, ite_false]
        rw [cos_capAngle h0, inner_smul_left, abs_mul, conj_trivial, abs_inv, abs_norm,
          inv_mul_eq_div, le_div_iff₀ hq', mul_comm]
        exact (mul_le_mul_of_nonneg_right (hj₂ j) hc0.le).trans hj
      rcases le_abs.1 h2 with h3 | h3
      · exact ⟨(j, true), by simpa using h3⟩
      · exact ⟨(j, false), by simpa using h3⟩
  rw [hV, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcover
  push_cast at hcover
  linarith

/-- **Proposition 6.3.** Let `k ≥ 2`, `0 < ε ≤ 1`, `θ = arccos (1/(1 + ε))`,
`t = ⌈(sin θ)^{-(k-1)}⌉ - 1` and `n = mt`. There are origin-symmetric convex bodies
`K₁, …, Kₘ ⊆ ℝⁿ` such that for every `k`-dimensional subspace `V` there are no radii `aᵢ > 0` with
`aᵢ B_V ⊆ Kᵢ ∩ V ⊆ (1 + ε) aᵢ B_V` for all `i`. For `m = 1` the body `K₁` is the cube `[-1, 1]ⁿ`. -/
theorem proposition_6_3 (hk : 2 ≤ k) (h0 : 0 < ε) (h1 : ε ≤ 1) (m : ℕ) :
    ∃ K : Fin m → Set (EuclideanSpace ℝ (Fin (m * blockSize k ε))),
      (∀ i, IsSymmetricConvexBody (K i)) ∧ (m = 1 → ∀ i, K i = {y | ∀ j, |y j| ≤ 1}) ∧
        ¬∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin (m * blockSize k ε))), finrank ℝ V = k ∧
          ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧ ∀ i, closedBall 0 (a i) ∩ V ⊆ K i ∩ V ∧
            K i ∩ V ⊆ closedBall 0 ((1 + ε) * a i) ∩ V := by
  refine ⟨blockBody m _, isSymmetricConvexBody_blockBody (blockSize_pos hk h0), ?_,
    not_hasCommonRoundSection hk h0 h1 ?_⟩
  · rintro rfl i
    exact blockBody_one _ i
  · have h2 := blockSize_lt (k := k) h0
    rwa [← one_div, lt_div_iff₀ (pow_pos (sin_capAngle_pos h0) _)] at h2

/-! ### The dimension -/

/-- `(sin θ)^{-(k-1)} = ((1 + ε)²/(ε(2 + ε)))^{(k-1)/2}`. -/
theorem inv_sin_pow_eq (hk : 1 ≤ k) (h0 : 0 < ε) : (Real.sin (capAngle ε) ^ (k - 1))⁻¹ =
    ((1 + ε) ^ 2 / (ε * (2 + ε))) ^ (((k : ℝ) - 1) / 2) := by
  have hs := (sin_capAngle_pos h0).le
  rw [← inv_div, ← sin_sq_capAngle h0, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hs, ← Real.rpow_natCast, Nat.cast_sub hk]
  congr 2
  push_cast
  ring

/-- `(sin θ)^{-(k-1)} ≥ (3ε)^{-(k-1)/2}`. -/
theorem rpow_le_inv_sin_pow (hk : 1 ≤ k) (h0 : 0 < ε) :
    (3 * ε) ^ (-(((k : ℝ) - 1) / 2)) ≤ (Real.sin (capAngle ε) ^ (k - 1))⁻¹ := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [inv_sin_pow_eq hk h0, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 2 + ε ≤ 3 * (1 + ε) ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h1 h0.le]

/-- The constant `c_k = ½ 3^{-(k-1)/2}`. -/
def dimensionConstant (k : ℕ) : ℝ := 3 ^ (-(((k : ℝ) - 1) / 2)) / 2

theorem dimensionConstant_pos (k : ℕ) : 0 < dimensionConstant k := by
  rw [dimensionConstant]
  positivity

/-- **The dimension in Proposition 6.3.** With `c_k = ½ 3^{-(k-1)/2} > 0` the dimension `n = mt`
satisfies `n ≥ c_k m ε^{-(k-1)/2}`, for all `ε > 0`. -/
theorem le_dimension (hk : 2 ≤ k) (h0 : 0 < ε) (m : ℕ) :
    dimensionConstant k * m * ε ^ (-(((k : ℝ) - 1) / 2)) ≤ (m * blockSize k ε : ℕ) := by
  have h2 := (rpow_le_inv_sin_pow (by omega) h0).trans (inv_sin_pow_le k ε)
  rw [Real.mul_rpow (by norm_num) h0.le] at h2
  have h3 : (1 : ℝ) ≤ blockSize k ε := by exact_mod_cast blockSize_pos hk h0
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [dimensionConstant]
  push_cast
  nlinarith

/-! ### Sharpness of Theorem F for `k = 2` -/

/-- **The order in Theorem F for `k = 2`, round sections.** There is a constant `c > 0` such that
the following holds for all `m` and `0 < ε ≤ 1`: if in all dimensions `n ≥ N` any `m`
origin-symmetric convex bodies in `ℝⁿ` have a common plane section within the factor `1 + ε` of
discs with center `0`, then `N ≥ c m ε^{-1/2}`. So the order `m ε^{-1/2}` cannot be improved. -/
theorem theorem_F_order_sharp : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ N : ℕ,
    (∀ n ≥ N, ∀ K : Fin m → Set (EuclideanSpace ℝ (Fin n)), (∀ i, IsSymmetricConvexBody (K i)) →
      HasCommonRoundSection 2 ε K) → c * m * ε ^ (-(1 / 2) : ℝ) ≤ N := by
  refine ⟨dimensionConstant 2, dimensionConstant_pos 2, fun m ε h0 h1 N h => ?_⟩
  obtain ⟨K, hK, -, hKV⟩ := proposition_6_3 (k := 2) le_rfl h0 h1 m
  have h2 : m * blockSize 2 ε < N := by
    by_contra! hN
    exact hKV (h _ hN K hK)
  have h3 := le_dimension (k := 2) le_rfl h0 m
  rw [show -(((2 : ℕ) - 1 : ℝ) / 2) = (-(1 / 2) : ℝ) by norm_num] at h3
  exact h3.trans (by exact_mod_cast h2.le)

section Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a plane every norm which is invariant under the rotations `e^{tJ}` is a multiple of the
Euclidean norm. -/
theorem eq_mul_norm_of_rotation_invariant {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hV : finrank ℝ V = 2) {J : V →L[ℝ] V}
    (hJ : IsOrthogonalComplexStructure J) (ν : Seminorm ℝ V)
    (hν : ∀ (t : ℝ) (y : V), ν (expCircle J t y) = ν y) {u : V} (hu : ‖u‖ = 1) (y : V) :
    ν y = ν u * ‖y‖ := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  have hJu : inner ℝ u (J u) = 0 := by rw [real_inner_comm]; exact hJ.inner_map_self u
  have hon : Orthonormal ℝ ![u, J u] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hu, hJ.norm_map, hJu, hJ.inner_map_self]
  let b := (basisOfOrthonormalOfCardEqFinrank hon (by simp [hV])).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hb : y = inner ℝ u y • u + inner ℝ (J u) y • J u := by
    have h := b.sum_repr y
    rw [Fin.sum_univ_two, b.repr_apply_apply, b.repr_apply_apply] at h
    simpa [b] using h.symm
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  let z : ℂ := ⟨inner ℝ u y, inner ℝ (J u) y⟩
  have hz : ‖z‖ = ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    conv_rhs => rw [hb]
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hJu, hu,
      hJ.norm_map, hu, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp [z]
    ring
  have hz0 : z ≠ 0 := fun h => hy (norm_eq_zero.1 (by rw [← hz, h, norm_zero]))
  have h1 : y = ‖y‖ • expCircle J (Complex.arg z) u := by
    rw [hJ.expCircle_apply, smul_add, smul_smul, smul_smul, ← hz, Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg]
    exact hb
  conv_lhs => rw [h1]
  rw [map_smul_eq_mul, hν, norm_norm, mul_comm]

/-- Let `V` be a plane with rotations `e^{tJ}`, and let the gauge of a symmetric convex body `K` be
within the factor `1 + ε` of a rotation invariant norm on `V`. Then `K ∩ V` is within the factor
`1 + ε` of a disc with center `0`. -/
theorem exists_radius_of_norm {K : Set E} (hK : IsSymmetricConvexBody K) (h0 : 0 < ε)
    {V : Submodule ℝ E} (hV : finrank ℝ V = 2) {J : V →L[ℝ] V}
    (hJ : IsOrthogonalComplexStructure J) (ν : Seminorm ℝ V)
    (hν : ∀ (t : ℝ) (y : V), ν (expCircle J t y) = ν y)
    (h1 : ∀ y : V, ν y ≤ gauge K y) (h2 : ∀ y : V, gauge K y ≤ (1 + ε) * ν y) :
    ∃ a : ℝ, 0 < a ∧ closedBall 0 a ∩ V ⊆ K ∩ V ∧ K ∩ V ⊆ closedBall 0 ((1 + ε) * a) ∩ V := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
  have hνu := eq_mul_norm_of_rotation_invariant hV hJ ν hν hu
  have hK0 : K ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.1 hK.zero_mem_interior
  have hu0 : (u : E) ≠ 0 := fun h => by
    have h3 : ‖(u : E)‖ = 1 := hu
    simp [h] at h3
  have h3 : 0 < gauge K (u : E) := (gauge_pos (absorbent_nhds_zero hK0)
    (NormedSpace.isVonNBounded_of_isBounded ℝ hK.isCompact.isBounded)).2 hu0
  have hb : 0 < ν u := pos_of_mul_pos_right (h3.trans_le (h2 u)) (by positivity)
  refine ⟨((1 + ε) * ν u)⁻¹, by positivity, ?_, ?_⟩
  · rintro y ⟨hy, hyV⟩
    refine ⟨?_, hyV⟩
    rw [mem_closedBall_zero_iff] at hy
    rw [← hK.isCompact.isClosed.closure_eq, ← gauge_le_one_iff_mem_closure hK.convex hK0]
    refine (h2 ⟨y, hyV⟩).trans ?_
    rw [hνu, ← mul_assoc]
    change (1 + ε) * ν u * ‖y‖ ≤ 1
    calc (1 + ε) * ν u * ‖y‖ ≤ (1 + ε) * ν u * ((1 + ε) * ν u)⁻¹ :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · rintro y ⟨hy, hyV⟩
    refine ⟨?_, hyV⟩
    have h4 := (h1 ⟨y, hyV⟩).trans (gauge_le_one_of_mem hy)
    rw [hνu] at h4
    have h4 : ν u * ‖y‖ ≤ 1 := h4
    rw [mem_closedBall_zero_iff, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
      ← one_div, le_div_iff₀ hb, mul_comm]
    exact h4

end Norms

/-- **The order in Theorem F for `k = 2`, invariant norms.** There is a constant `c > 0` such that
the following holds for all `m` and `0 < ε ≤ 1`: suppose that in all dimensions `n ≥ N`, for any `m`
origin-symmetric convex bodies `K₁, …, Kₘ ⊆ ℝⁿ`, there are a plane `V`, the rotations `e^{tJ}` of
`V` and rotation invariant norms `νᵢ` on `V` with `νᵢ(y) ≤ ‖y‖_{Kᵢ} ≤ (1 + ε) νᵢ(y)` for `y ∈ V`.
Then `N ≥ c m ε^{-1/2}`. -/
theorem theorem_F_order_sharp_norms : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ N : ℕ, (∀ n ≥ N, ∀ K : Fin m → Set (EuclideanSpace ℝ (Fin n)),
      (∀ i, IsSymmetricConvexBody (K i)) →
        ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : V →L[ℝ] V) (ν : Fin m → Seminorm ℝ V),
          finrank ℝ V = 2 ∧ IsOrthogonalComplexStructure J ∧
            (∀ i (t : ℝ) (y : V), ν i (expCircle J t y) = ν i y) ∧
              ∀ i (y : V), ν i y ≤ gauge (K i) y ∧ gauge (K i) y ≤ (1 + ε) * ν i y) →
      c * m * ε ^ (-(1 / 2) : ℝ) ≤ N := by
  obtain ⟨c, hc, h⟩ := theorem_F_order_sharp
  refine ⟨c, hc, fun m ε h0 h1 N hN => h m ε h0 h1 N fun n hn K hK => ?_⟩
  obtain ⟨V, J, ν, hV, hJ, hν, hνK⟩ := hN n hn K hK
  choose a ha h2 using fun i => exists_radius_of_norm (hK i) h0 hV hJ (ν i) (hν i)
    (fun y => (hνK i y).1) fun y => (hνK i y).2
  exact ⟨V, hV, a, ha, h2⟩

end SymRestr
