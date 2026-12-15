module

public import TopComb.MetricThickening.Circle.Defs
public import TopComb.MetricThickening.Circle.SignPattern
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

/-!
# Cones over points of the symmetric moment curve (Lemmas 24, 25, Theorem 26, Remark 27,
Corollary 29)

Section 5 of arXiv:1907.06276 studies how the cones spanned by points of the symmetric moment
curve `sm_{2k}` intersect.

* `TopComb.CircleThickening.farkas_alternative`: Farkas' lemma, for a real `m × n` matrix `A` with
  columns `a_i` and `v ∈ ℝ^m`: exactly one of `Ax = v` for some `x ≥ 0`, and `a_iᵀ y ≥ 0` for all
  `i` with `vᵀ y < 0` for some `y`.
* `TopComb.CircleThickening.cone_inter_eq_zero_of_separator`: a vector `y` with `u_iᵀ y ≥ 0` and
  `v_iᵀ y < 0` separates the cones over the `u_i` and over the `v_i`: they meet only in `0`.
* `TopComb.CircleThickening.exists_rakedPoly_alternating_signs`: for `v_1, …, v_{2k−1}` with no two
  equal or antipodal and the points `u_1, …, u_{4k−2}` of `{v_l} ∪ {v_l + π}` in counterclockwise
  order, a raked homogeneous trigonometric polynomial of degree `2k − 1` vanishes at the `u_i` and
  has the sign `(−1)^i` on `(u_i, u_{i+1})_{S¹}`.
* `TopComb.CircleThickening.exists_momentSeparator_alternating_signs`: the same in coordinates, with
  a vector `y ∈ ℝ^{2k}`.
* `TopComb.CircleThickening.weights_eq_zero_of_moment_sum_eq_zero`: a nonnegative combination of
  points `sm_4(t_i)` with the `t_i` in an arc of length at most `2π/3` vanishes only if all
  coefficients vanish.

Lemma 24 is proved by induction on the number of columns (a projection argument), not cited.
Theorem 26 uses the polynomial `∏_l sin(v_l − t)` of the paper, but shows that it is a raked
polynomial of degree exactly `2k − 1` by multiplying out the factors (product-to-sum formulas)
instead of the determinant of Lemma 16; its signs come from the factorization
`sin(v − t) = 2 sin((v − t)/2) sin((v + π − t)/2)`. Corollary 29 is derived from Theorem 5
(`TopComb.Circle.zero_notMem_convexHull_symTrigMoment`), since an arc of length `2π/3` has
diameter less than `4π/5`, instead of from case (i) of Proposition 28.
-/

noncomputable section

namespace TopComb.CircleThickening

open Real Finset Matrix

/-! ### Farkas' lemma -/

/-- Farkas' lemma for the columns `a_i`, `i ∈ s`: if `v` is not a nonnegative combination of them,
some `y` has `a_i ⬝ y ≥ 0` for `i ∈ s` and `v ⬝ y < 0`. -/
theorem farkas_finset {ι : Type*} [DecidableEq ι] {m : ℕ} (s : Finset ι) :
    ∀ (a : ι → Fin m → ℝ) (v : Fin m → ℝ),
      (¬ ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i ∈ s, x i • a i = v) →
      ∃ y : Fin m → ℝ, (∀ i ∈ s, 0 ≤ a i ⬝ᵥ y) ∧ v ⬝ᵥ y < 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro a v h
    have hv : v ≠ 0 := fun hv => h ⟨0, fun _ => le_rfl, by simp [hv]⟩
    refine ⟨-v, by simp, ?_⟩
    have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have h1 : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
    rw [dotProduct_neg]
    exact neg_neg_of_pos (lt_of_le_of_ne h0 (Ne.symm h1))
  | insert j s hj ih =>
    intro a v h
    obtain ⟨y, hy, hvy⟩ := ih a v fun ⟨x, hx0, hx⟩ => h ⟨Function.update x j 0, fun i => by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · rw [Function.update_of_ne hij]; exact hx0 i, by
      rw [sum_insert hj, Function.update_self, zero_smul, zero_add, ← hx]
      refine sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]⟩
    by_cases hjy : 0 ≤ a j ⬝ᵥ y
    · refine ⟨y, fun i hi => ?_, hvy⟩
      rcases mem_insert.mp hi with rfl | hi
      · exact hjy
      · exact hy i hi
    push Not at hjy
    -- project the problem along `y`
    set d := a j ⬝ᵥ y with hd
    set a' : ι → Fin m → ℝ := fun i => (a i ⬝ᵥ y) • a j - d • a i with ha'
    set v' : Fin m → ℝ := (v ⬝ᵥ y) • a j - d • v with hv'
    obtain ⟨y', hy', hvy'⟩ := ih a' v' (by
      rintro ⟨x, hx0, hx⟩
      apply h
      set S := ∑ i ∈ s, x i * (a i ⬝ᵥ y) with hS
      refine ⟨Function.update x j ((S - v ⬝ᵥ y) / (-d)), fun i => ?_, ?_⟩
      · rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]
          refine div_nonneg ?_ (by linarith)
          have : 0 ≤ S := sum_nonneg fun i hi => mul_nonneg (hx0 i) (hy i hi)
          linarith
        · rw [Function.update_of_ne hij]; exact hx0 i
      · rw [sum_insert hj, Function.update_self]
        rw [sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]]
        funext k
        have hk := congrFun hx k
        simp only [ha', hv', Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Pi.add_apply] at hk ⊢
        have e : ∑ i ∈ s, x i * ((a i ⬝ᵥ y) * a j k - d * a i k) =
            S * a j k - d * ∑ i ∈ s, x i * a i k := by
          rw [hS, sum_mul, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        rw [e] at hk
        have hd0 : -d ≠ 0 := by linarith
        rw [div_mul_eq_mul_div, div_add' _ _ _ hd0, div_eq_iff hd0]
        linear_combination hk)
    refine ⟨(a j ⬝ᵥ y') • y - d • y', fun i hi => ?_, ?_⟩
    · rcases mem_insert.mp hi with rfl | hi
      · simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hd]
        ring_nf
        exact le_rfl
      · have := hy' i hi
        simp only [ha', sub_dotProduct, smul_dotProduct, smul_eq_mul] at this
        simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        linarith
    · simp only [hv', sub_dotProduct, smul_dotProduct, smul_eq_mul] at hvy'
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linarith

/-- **Lemma 24** of arXiv:1907.06276 (Farkas' lemma). Let `A ∈ ℝ^{m×n}` with columns
`a_i = Aᵀ i` and `v ∈ ℝ^m`. Then exactly one of the following holds: there is `x ∈ (ℝ⁺)^n` with
`Ax = v`; there is `y ∈ ℝ^m` with `a_iᵀ y ≥ 0` for all `i` and `vᵀ y < 0`. -/
theorem farkas_alternative {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) :
    Xor (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ A *ᵥ x = v)
      (∃ y : Fin m → ℝ, (∀ i, 0 ≤ Aᵀ i ⬝ᵥ y) ∧ v ⬝ᵥ y < 0) := by
  have hmul : ∀ x : Fin n → ℝ, A *ᵥ x = ∑ i, x i • Aᵀ i := fun x => by
    rw [mulVec_eq_sum]
    simp
  rw [xor_iff_iff_not]
  constructor
  · rintro ⟨x, hx0, hx⟩ ⟨y, hy, hvy⟩
    have : v ⬝ᵥ y = ∑ i, x i * (Aᵀ i ⬝ᵥ y) := by
      rw [← hx, hmul, sum_dotProduct]
      simp [smul_dotProduct]
    rw [this] at hvy
    exact absurd hvy (not_lt.mpr (sum_nonneg fun i _ => mul_nonneg (hx0 i) (hy i)))
  · intro h
    by_contra hnx
    obtain ⟨y, hy, hvy⟩ := farkas_finset univ (fun i => Aᵀ i) v (by
      rintro ⟨x, hx0, hx⟩
      exact hnx ⟨x, hx0, by rw [hmul, hx]⟩)
    exact h ⟨y, fun i => hy i (mem_univ i), hvy⟩

/-! ### Lemma 25 -/

/-- **Lemma 25** of arXiv:1907.06276. Let `u_0, …, u_n, v_0, …, v_k ∈ ℝ^m`. If some `y ∈ ℝ^m` has
`u_iᵀ y ≥ 0` for all `i` and `v_iᵀ y < 0` for all `i`, then
`cone({u_0, …, u_n}) ∩ cone({v_0, …, v_k}) = {0}`. -/
theorem cone_inter_eq_zero_of_separator {m n k : ℕ} (u : Fin (n + 1) → EuclideanSpace ℝ (Fin m))
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin m))
    (h : ∃ y : EuclideanSpace ℝ (Fin m), (∀ i, 0 ≤ inner ℝ (u i) y) ∧ ∀ i, inner ℝ (v i) y < 0) :
    (PointedCone.hull ℝ (Set.range u) : Set (EuclideanSpace ℝ (Fin m))) ∩
      PointedCone.hull ℝ (Set.range v) = {0} := by
  obtain ⟨y, hu, hv⟩ := h
  ext w
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hwu, hwv⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hwu
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hwv
    have h1 : 0 ≤ inner ℝ (∑ i, c i • u i) y := by
      simp only [← Nonneg.coe_smul, sum_inner, real_inner_smul_left]
      exact sum_nonneg fun i _ => mul_nonneg (c i).2 (hu i)
    rw [← he] at h1 ⊢
    simp only [← Nonneg.coe_smul, sum_inner, real_inner_smul_left] at h1
    have hterm : ∀ i, (e i : ℝ) * inner ℝ (v i) y ≤ 0 := fun i =>
      mul_nonpos_of_nonneg_of_nonpos (e i).2 (hv i).le
    have hzero : ∀ i ∈ univ, (e i : ℝ) * inner ℝ (v i) y = 0 :=
      (sum_eq_zero_iff_of_nonpos fun i _ => hterm i).mp
        (le_antisymm (sum_nonpos fun i _ => hterm i) h1)
    have he0 : ∀ i, e i = 0 := fun i => by
      have := hzero i (mem_univ i)
      rcases mul_eq_zero.mp this with h | h
      · exact Subtype.ext h
      · exact absurd h (hv i).ne
    simp [he0]
  · rintro rfl
    exact ⟨zero_mem _, zero_mem _⟩

/-! ### Corollary 29 -/

/-- **Corollary 29** of arXiv:1907.06276. Let distinct `t_1, …, t_n ∈ S¹` be in counterclockwise
order and contained in an arc `[t_1, t_n]_{S¹}` of length at most `2π/3`. If
`Σ_i λ_i sm_4(t_i) = 0` with `λ_i ≥ 0`, then `λ_i = 0` for all `i`. The points are real
representatives with `t_j − t_i ≤ 2π/3` for all `i`, `j`; they need not be distinct or
ordered. -/
theorem weights_eq_zero_of_moment_sum_eq_zero {n : ℕ} (t : Fin n → ℝ)
    (harc : ∀ i j, t j - t i ≤ 2 * π / 3) (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i, lam i • TopComb.Circle.symTrigMoment 2 (t i) = 0) : ∀ i, lam i = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  set L := ∑ i, lam i with hL
  have hLpos : 0 < L := lt_of_lt_of_le (lt_of_le_of_ne (hlam i₀) (Ne.symm hi₀))
    (single_le_sum (fun i _ => hlam i) (mem_univ i₀))
  have hmem : (0 : EuclideanSpace ℝ (Fin (2 * 2))) ∈
      convexHull ℝ (TopComb.Circle.symTrigMoment 2 '' Set.range t) := by
    have : (0 : EuclideanSpace ℝ (Fin (2 * 2))) =
        ∑ i, (lam i / L) • TopComb.Circle.symTrigMoment 2 (t i) := by
      simp only [div_eq_inv_mul, mul_smul, ← smul_sum, hsum, smul_zero]
    rw [this]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => div_nonneg (hlam i) hLpos.le)
      (by rw [← sum_div, div_self hLpos.ne']) fun i _ =>
        subset_convexHull ℝ _ ⟨t i, ⟨i, rfl⟩, rfl⟩
  refine TopComb.Circle.zero_notMem_convexHull_symTrigMoment ?_ hmem
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [TopComb.Rips.angle_circlePoint_eq_arccos, ← cos_abs, arccos_cos (abs_nonneg _)
    (by rw [abs_le]; constructor <;> linarith [harc i j, harc j i, pi_pos])]
  have : |t i - t j| ≤ 2 * π / 3 := by
    rw [abs_le]; constructor <;> linarith [harc i j, harc j i]
  push_cast
  linarith [pi_pos]

/-! ### Theorem 26 and Remark 27 -/

section Theorem26

open TopComb.Circle Submodule

/-- A product of `j + 2` factors `sin(w_l − t)` is `a cos((j+2)t) + b sin((j+2)t)` with
`(a, b) ≠ 0`, plus a trigonometric polynomial with frequencies at most `j` of the parity of `j`
(product-to-sum formulas). -/
theorem prod_sin_sub_top (j : ℕ) (w : Fin (j + 2) → ℝ) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ((fun t => ∏ l, sin (w l - t)) -
        fun t => a * cos (((j : ℝ) + 2) * t) + b * sin (((j : ℝ) + 2) * t)) ∈
        span ℝ (trigGen j) := by
  induction j with
  | zero =>
    refine ⟨-cos (w 0 + w 1) / 2, -sin (w 0 + w 1) / 2, ?_, ?_⟩
    · by_contra h
      push Not at h
      have h1 : cos (w 0 + w 1) = 0 := by linarith [h.1]
      have h2 : sin (w 0 + w 1) = 0 := by linarith [h.2]
      have := sin_sq_add_cos_sq (w 0 + w 1)
      rw [h1, h2] at this
      norm_num at this
    · have e : ((fun t => ∏ l, sin (w l - t)) - fun t =>
          -cos (w 0 + w 1) / 2 * cos ((((0 : ℕ) : ℝ) + 2) * t) +
            -sin (w 0 + w 1) / 2 * sin ((((0 : ℕ) : ℝ) + 2) * t)) =
          (cos (w 0 - w 1) / 2) • fun t : ℝ => cos (((0 : ℤ) : ℝ) * t) := by
        funext t
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_zero, zero_add,
          Int.cast_zero, zero_mul, cos_zero, mul_one]
        rw [show (∏ l, sin (w l - t)) = sin (w 0 - t) * sin (w 1 - t) from Fin.prod_univ_two _,
          sin_sub, sin_sub, cos_add, sin_add, cos_sub, cos_two_mul, sin_two_mul]
        linear_combination cos (w 0) * cos (w 1) * sin_sq_add_cos_sq t
      rw [e]
      exact smul_mem _ _ (cos_mem_span_trigGen (by simp) (by simp))
  | succ j ih =>
    obtain ⟨a, b, hab, hmem⟩ := ih (fun l => w (Fin.castSucc l))
    set v := w (Fin.last _) with hv
    refine ⟨(a * sin v + b * cos v) / 2, (b * sin v - a * cos v) / 2, ?_, ?_⟩
    · by_contra h
      push Not at h
      have h1 : a * sin v + b * cos v = 0 := by linarith [h.1]
      have h2 : b * sin v - a * cos v = 0 := by linarith [h.2]
      rcases hab with ha | hb
      · exact ha (by linear_combination sin v * h1 - cos v * h2 - a * sin_sq_add_cos_sq v)
      · exact hb (by linear_combination cos v * h1 + sin v * h2 - b * sin_sq_add_cos_sq v)
    · set G := ((fun t => ∏ l : Fin (j + 2), sin (w (Fin.castSucc l) - t)) -
        fun t => a * cos (((j : ℝ) + 2) * t) + b * sin (((j : ℝ) + 2) * t)) with hG
      have e : ((fun t => ∏ l, sin (w l - t)) - fun t =>
          (a * sin v + b * cos v) / 2 * cos ((((j + 1 : ℕ) : ℝ) + 2) * t) +
            (b * sin v - a * cos v) / 2 * sin ((((j + 1 : ℕ) : ℝ) + 2) * t)) =
          sin v • (G * cos) - cos v • (G * sin) +
            ((a * sin v - b * cos v) / 2) • (fun t : ℝ => cos ((((j + 1 : ℕ) : ℤ) : ℝ) * t)) +
            ((a * cos v + b * sin v) / 2) • (fun t : ℝ => sin ((((j + 1 : ℕ) : ℤ) : ℝ) * t)) := by
        funext t
        rw [Pi.sub_apply, Fin.prod_univ_castSucc]
        simp only [hG, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        have h1 : (((j + 1 : ℕ) : ℝ) + 2) * t = ((j : ℝ) + 2) * t + t := by push_cast; ring
        have h2 : ((((j + 1 : ℕ) : ℤ) : ℝ)) * t = ((j : ℝ) + 2) * t - t := by push_cast; ring
        rw [h1, h2, ← hv]
        simp only [cos_add, sin_add, cos_sub, sin_sub]
        ring
      rw [e]
      refine add_mem (add_mem (sub_mem (smul_mem _ _ (mul_cos_mem_span_trigGen hmem))
        (smul_mem _ _ (mul_sin_mem_span_trigGen hmem))) (smul_mem _ _
          (cos_mem_span_trigGen (abs_of_nonneg (by positivity)).le ?_))) (smul_mem _ _
          (sin_mem_span_trigGen (abs_of_nonneg (by positivity)).le ?_))
      all_goals exact ⟨((j + 1 : ℕ) : ℤ), by push_cast; ring⟩

/-- The symmetric moment curve of `ℝ^{2k}` restricted to the first `2(k − 1)` coordinates is the
symmetric moment curve of `ℝ^{2(k−1)}`. -/
theorem symTrigMoment_castLE {m : ℕ} (t : ℝ) (i : Fin (2 * m)) (h : 2 * m ≤ 2 * (m + 1)) :
    symTrigMoment (m + 1) t (Fin.castLE h i) = symTrigMoment m t i := by
  simp [symTrigMoment]

/-- The product `∏_l sin(v_l − t)` of `2k − 1` factors is a raked homogeneous trigonometric
polynomial of degree exactly `2k − 1`. -/
theorem exists_rakedPoly_eq_prod_sin (m : ℕ) (v : Fin (2 * m + 1) → ℝ) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * (m + 1))), RakedDegreeEq (m + 1) z ∧
      ∀ t, rakedPoly (m + 1) z t = ∏ l, sin (v l - t) := by
  rcases m with _ | m
  · refine ⟨EuclideanSpace.single 0 (sin (v 0)) + EuclideanSpace.single 1 (-cos (v 0)), ?_, ?_⟩
    · rcases eq_or_ne (sin (v 0)) 0 with hs | hs
      · refine ⟨1, by simp, ?_⟩
        have hc : cos (v 0) ≠ 0 := by
          intro hc
          have := sin_sq_add_cos_sq (v 0)
          rw [hs, hc] at this
          norm_num at this
        simpa using hc
      · exact ⟨0, by simp, by simpa using hs⟩
    · intro t
      simp only [rakedPoly, inner_add_left, EuclideanSpace.inner_single_left]
      simp [symTrigMoment, sin_sub]
      ring
  · obtain ⟨a, b, hab, hmem⟩ := prod_sin_sub_top (2 * m + 1) v
    have hle := span_trigGen_le_symTrigMoment (k := m + 1) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hle
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp (hle hmem)
    have hcast : 2 * (m + 1) ≤ 2 * (m + 1 + 1) := by omega
    let i₀ : Fin (2 * (m + 1 + 1)) := ⟨2 * (m + 1), by omega⟩
    let i₁ : Fin (2 * (m + 1 + 1)) := ⟨2 * (m + 1) + 1, by omega⟩
    refine ⟨∑ i, c i • EuclideanSpace.single (Fin.castLE hcast i) 1 +
      a • EuclideanSpace.single i₀ 1 + b • EuclideanSpace.single i₁ 1, ?_, ?_⟩
    · have hne : ∀ (x : Fin (2 * (m + 1))) (y : Fin (2 * (m + 1 + 1))), 2 * (m + 1) ≤ y.val →
          Fin.castLE hcast x ≠ y := fun x y hy h => by
        have := congrArg Fin.val h
        simp only [Fin.val_castLE] at this
        omega
      rcases eq_or_ne a 0 with ha | ha
      · refine ⟨i₁, by simp only [i₁]; omega, ?_⟩
        have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
        simp [i₀, i₁, hne _ i₁ (by simp [i₁]), hb]
      · refine ⟨i₀, by simp only [i₀]; omega, ?_⟩
        simp [i₀, i₁, hne _ i₀ (by simp [i₀]), ha]
    · intro t
      have hct := congrFun hc t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hct
      simp only [rakedPoly, inner_add_left, sum_inner, inner_smul_left,
        EuclideanSpace.inner_single_left, symTrigMoment_castLE]
      simp only [map_one, one_mul, RCLike.conj_to_real]
      have h0 : symTrigMoment (m + 1 + 1) t i₀ = cos ((((2 * m + 1 : ℕ) : ℝ) + 2) * t) := by
        simp only [symTrigMoment, i₀, PiLp.toLp_apply, show 2 * (m + 1) % 2 = 0 by omega,
          show 2 * (m + 1) / 2 = m + 1 by omega, ↓reduceIte]
        congr 1
        push_cast
        ring
      have h1 : symTrigMoment (m + 1 + 1) t i₁ = sin ((((2 * m + 1 : ℕ) : ℝ) + 2) * t) := by
        simp only [symTrigMoment, i₁, PiLp.toLp_apply, show (2 * (m + 1) + 1) % 2 = 1 by omega,
          show (2 * (m + 1) + 1) / 2 = m + 1 by omega, one_ne_zero, ↓reduceIte]
        congr 1
        push_cast
        ring
      have hfin : (∏ l : Fin (2 * m + 1 + 2), sin (v l - t)) =
          ∏ l : Fin (2 * (m + 1) + 1), sin (v l - t) := rfl
      rw [h0, h1, hct, hfin]
      ring

theorem rakedPoly_smul (k : ℕ) (c : ℝ) (z : EuclideanSpace ℝ (Fin (2 * k))) (t : ℝ) :
    rakedPoly k (c • z) t = c * rakedPoly k z t := by
  simp [rakedPoly, real_inner_smul_left]

/-- `sin(v − t) = 2 sin((v − t)/2) sin((v + π − t)/2)`. -/
theorem sin_sub_eq_mul_half (v t : ℝ) :
    sin (v - t) = 2 * sin ((v - t) / 2) * sin ((v + π - t) / 2) := by
  rw [show (v + π - t) / 2 = (v - t) / 2 + π / 2 by ring, sin_add_pi_div_two, ← sin_two_mul]
  congr 1
  ring

/-- If the points `u_i` include the points `v_l` and `v_l + π` (no two of them equal or
antipodal), then `∏_l sin(v_l − t) = ε 2^{2k−1} ∏_i sin((u_i − t)/2)` for a constant `ε ≠ 0`. -/
theorem prod_sin_sub_eq_prod_half {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k - 1) → ℝ)
    (hv : ∀ i j, i ≠ j → (v i : Real.Angle) ≠ v j ∧ (v i : Real.Angle) ≠ (v j + π : ℝ))
    (u : Fin (4 * k - 2) → ℝ)
    (hu_set : Set.range (fun l => (v l : Real.Angle)) ∪
      Set.range (fun l => ((v l + π : ℝ) : Real.Angle)) ⊆ Set.range (fun i => (u i : Real.Angle))) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ t, ∏ l, sin (v l - t) = ε * 2 ^ (2 * k - 1) * ∏ i, sin ((u i - t) / 2) := by
  classical
  set w : Fin (2 * k - 1) × Bool → ℝ := fun p => v p.1 + cond p.2 π 0 with hw
  have hex : ∀ p, ∃ i, (u i : Real.Angle) = w p := by
    rintro ⟨l, b⟩
    cases b
    · obtain ⟨i, hi⟩ := hu_set (Or.inl ⟨l, rfl⟩)
      exact ⟨i, by simpa [hw] using hi⟩
    · obtain ⟨i, hi⟩ := hu_set (Or.inr ⟨l, rfl⟩)
      exact ⟨i, by simpa [hw] using hi⟩
  choose σ hσ using hex
  have hinj : Function.Injective σ := by
    rintro ⟨l, b⟩ ⟨l', b'⟩ h
    have hw' : ((w (l, b) : ℝ) : Real.Angle) = w (l', b') := by rw [← hσ, ← hσ, h]
    simp only [hw] at hw'
    by_cases hl : l = l'
    · subst hl
      cases b <;> cases b'
      · rfl
      · exfalso
        simp only [Bool.cond_true, Bool.cond_false, add_zero, Real.Angle.coe_add] at hw'
        exact Real.Angle.pi_ne_zero (add_eq_left.mp hw'.symm)
      · exfalso
        simp only [Bool.cond_true, Bool.cond_false, add_zero, Real.Angle.coe_add] at hw'
        exact Real.Angle.pi_ne_zero (add_eq_left.mp hw')
      · rfl
    · exfalso
      cases b <;> cases b' <;> simp only [Bool.cond_true, Bool.cond_false, add_zero] at hw'
      · exact (hv l l' hl).1 hw'
      · exact (hv l l' hl).2 hw'
      · exact (hv l' l (Ne.symm hl)).2 hw'.symm
      · rw [Real.Angle.coe_add, Real.Angle.coe_add] at hw'
        exact (hv l l' hl).1 (add_right_cancel hw')
  have hbij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr
    ⟨hinj, by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega⟩
  set e := Equiv.ofBijective σ hbij with he
  have hn : ∀ p, ∃ n : ℤ, w p = u (σ p) + (n : ℝ) * (2 * π) := fun p => by
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (hσ p)
    exact ⟨-n, by push_cast; linarith⟩
  choose n hn using hn
  refine ⟨∏ p, (-1 : ℝ) ^ (n p), prod_ne_zero_iff.mpr fun p _ => zpow_ne_zero _ (by norm_num),
    fun t => ?_⟩
  have hhalf : ∀ p, sin ((w p - t) / 2) = (-1 : ℝ) ^ (n p) * sin ((u (σ p) - t) / 2) := by
    intro p
    rw [hn p, show (u (σ p) + (n p : ℝ) * (2 * π) - t) / 2 = (u (σ p) - t) / 2 + (n p : ℝ) * π by
      ring, sin_add_int_mul_pi]
  calc ∏ l, sin (v l - t)
      = ∏ l, (2 * (sin ((w (l, true) - t) / 2) * sin ((w (l, false) - t) / 2))) := by
        refine prod_congr rfl fun l _ => ?_
        rw [sin_sub_eq_mul_half, mul_assoc, mul_comm (sin ((v l - t) / 2))]
        simp [hw]
    _ = 2 ^ (2 * k - 1) * ∏ p, sin ((w p - t) / 2) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.prod_prod_type]
        simp only [Fintype.prod_bool]
    _ = 2 ^ (2 * k - 1) * ((∏ p, (-1 : ℝ) ^ (n p)) * ∏ p, sin ((u (e p) - t) / 2)) := by
        rw [← prod_mul_distrib]
        simp only [hhalf, he, Equiv.ofBijective_apply]
    _ = (∏ p, (-1 : ℝ) ^ (n p)) * 2 ^ (2 * k - 1) * ∏ i, sin ((u i - t) / 2) := by
        rw [Equiv.prod_comp e (fun i => sin ((u i - t) / 2))]
        ring

/-- On the arc `(u_i, u_{i+1})_{S¹}` (with `u_N = u_0`) the product `∏_j sin((u_j − t)/2)` has the
sign `(−1)^{i+1}`, for real representatives `u_0 < ⋯ < u_{N−1} < u_0 + 2π` and `t` in the real
interval of the arc starting at `u_i`. -/
theorem sign_prod_sin_half {N : ℕ} (u : Fin N → ℝ) (hu : StrictMono u)
    (hu_lt : ∀ i j, u j < u i + 2 * π) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Ioo (u i) (u i + arcLength (u i) (u (finRotate N i)))) :
    SignType.sign (∏ j, sin ((u j - t) / 2)) = (-1) ^ (i.val + 1) := by
  classical
  cases N with
  | zero => exact i.elim0
  | succ n =>
  have key : ∀ j, (j ≤ i → sin ((u j - t) / 2) < 0) ∧ (i < j → 0 < sin ((u j - t) / 2)) := by
    by_cases hi : i = Fin.last n
    · subst hi
      rw [finRotate_last, arcLength_of_le (hu.monotone (Fin.zero_le _)) (hu_lt _ _)] at ht
      intro j
      refine ⟨fun _ => sin_neg_of_neg_of_neg_pi_lt ?_ ?_,
        fun h => absurd h (not_lt.mpr (Fin.le_last j))⟩
      · have := hu.monotone (Fin.le_last j)
        linarith [ht.1]
      · have := hu.monotone (Fin.zero_le j)
        linarith [ht.2]
    · have hval : (finRotate (n + 1) i).val = i.val + 1 := coe_finRotate_of_ne_last hi
      set i' := finRotate (n + 1) i with hi'
      have hii' : i < i' := by rw [Fin.lt_def, hval]; omega
      rw [arcLength_of_lt (hu hii') (hu_lt i i').le] at ht
      intro j
      constructor
      · intro hj
        apply sin_neg_of_neg_of_neg_pi_lt
        · have := hu.monotone hj
          linarith [ht.1]
        · have := hu_lt j i'
          linarith [ht.2]
      · intro hj
        have hj' : i' ≤ j := by rw [Fin.le_def, hval]; exact Fin.lt_def.mp hj
        apply sin_pos_of_pos_of_lt_pi
        · have := hu.monotone hj'
          linarith [ht.2]
        · have := hu_lt i j
          linarith [ht.1]
  have hne : ∀ j ∈ univ, sin ((u j - t) / 2) ≠ 0 := fun j _ => by
    rcases le_or_gt j i with h | h
    · exact ((key j).1 h).ne
    · exact ((key j).2 h).ne'
  rw [sign_prod_eq_neg_one_pow _ _ hne]
  congr 1
  have : ({j | sin ((u j - t) / 2) < 0} : Finset (Fin (n + 1))) = Iic i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Iic]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      exact absurd ((key j).2 h') (not_lt.mpr h.le)
    · exact (key j).1
  rw [this, Fin.card_Iic]

/-- **Theorem 26** of arXiv:1907.06276. Fix a positive integer `k` and distinct
`v_1, …, v_{2k−1} ∈ S¹` with no two points antipodal. Let `u_1, …, u_{4k−2}` be the points of
`{v_1, …, v_{2k−1}} ∪ {v_1 + π, …, v_{2k−1} + π}` labeled in counterclockwise order. Then there is
a raked homogeneous trigonometric polynomial `f` of degree `2k − 1` with `f(u_i) = 0` for all `i`
and `sign(f(t)) = (−1)^i` for `t ∈ (u_i, u_{i+1})_{S¹}`, where `u_{4k−1} = u_1`.

The labels run over `Fin (4k − 2)`, so the paper's `u_i` is `u (i − 1)` and its sign `(−1)^i` is
`(−1)^{i.val + 1}`; the successor of the last label is the first (`finRotate`). The counterclockwise
order is given by real representatives `u_1 < ⋯ < u_{4k−2} < u_1 + 2π`. -/
theorem exists_rakedPoly_alternating_signs (k : ℕ) (hk : 1 ≤ k) (v : Fin (2 * k - 1) → ℝ)
    (hv : ∀ i j, i ≠ j → (v i : Real.Angle) ≠ v j ∧ (v i : Real.Angle) ≠ (v j + π : ℝ))
    (u : Fin (4 * k - 2) → ℝ) (hu : StrictMono u) (hu_lt : ∀ i j, u j < u i + 2 * π)
    (hu_set : Set.range (fun i => (u i : Real.Angle)) =
      Set.range (fun l => (v l : Real.Angle)) ∪ Set.range (fun l => ((v l + π : ℝ) : Real.Angle))) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * k)), RakedDegreeEq k z ∧ (∀ i, rakedPoly k z (u i) = 0) ∧
      ∀ i, ∀ t ∈ openArc (u i) (u (finRotate _ i)),
        SignType.sign (rakedPoly k z t) = (-1) ^ (i.val + 1) := by
  obtain ⟨ε, hε, hεeq⟩ := prod_sin_sub_eq_prod_half hk v hv u hu_set.symm.subset
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hfin : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  obtain ⟨z, hdeg, hz⟩ := exists_rakedPoly_eq_prod_sin m (fun l => v (Fin.cast hfin.symm l))
  have hz' : ∀ t, rakedPoly (m + 1) z t = ∏ l, sin (v l - t) := fun t => by
    rw [hz t]
    exact Fin.prod_congr' (fun l => sin (v l - t)) hfin.symm
  have hval : ∀ t, rakedPoly (m + 1) (ε • z) t =
      ε ^ 2 * 2 ^ (2 * (m + 1) - 1) * ∏ i, sin ((u i - t) / 2) := fun t => by
    rw [rakedPoly_smul, hz', hεeq]
    ring
  refine ⟨ε • z, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, hzi⟩ := hdeg
    exact ⟨i, hi, by simp [hε, hzi]⟩
  · intro i
    rw [hval, prod_eq_zero (mem_univ i) (by simp), mul_zero]
  · intro i t ht
    obtain ⟨t', ht', htt'⟩ := mem_openArc_iff.mp ht
    have hper : rakedPoly (m + 1) (ε • z) t = rakedPoly (m + 1) (ε • z) t' := by
      rw [rakedPoly_smul, rakedPoly_smul, hz', hz']
      congr 1
      refine prod_congr rfl fun l _ => sin_eq_of_coe_eq ?_
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub, htt']
    have hpos : 0 < ε ^ 2 * 2 ^ (2 * (m + 1) - 1) := by positivity
    rw [hper, hval, sign_mul, sign_pos hpos, one_mul]
    exact sign_prod_sin_half u hu hu_lt i ht'

/-- **Remark 27** of arXiv:1907.06276. In the setting of Theorem 26 there is a vector
`y ∈ ℝ^{2k}` with `sm_{2k}(u_i)ᵀ y = 0` for all `i` and `sign(sm_{2k}(t)ᵀ y) = (−1)^i` for
`t ∈ (u_i, u_{i+1})_{S¹}`, where `u_{4k−1} = u_1`. -/
theorem exists_momentSeparator_alternating_signs (k : ℕ) (hk : 1 ≤ k) (v : Fin (2 * k - 1) → ℝ)
    (hv : ∀ i j, i ≠ j → (v i : Real.Angle) ≠ v j ∧ (v i : Real.Angle) ≠ (v j + π : ℝ))
    (u : Fin (4 * k - 2) → ℝ) (hu : StrictMono u) (hu_lt : ∀ i j, u j < u i + 2 * π)
    (hu_set : Set.range (fun i => (u i : Real.Angle)) =
      Set.range (fun l => (v l : Real.Angle)) ∪ Set.range (fun l => ((v l + π : ℝ) : Real.Angle))) :
    ∃ y : EuclideanSpace ℝ (Fin (2 * k)), (∀ i, inner ℝ (symTrigMoment k (u i)) y = 0) ∧
      ∀ i, ∀ t ∈ openArc (u i) (u (finRotate _ i)),
        SignType.sign (inner ℝ (symTrigMoment k t) y) = (-1) ^ (i.val + 1) := by
  obtain ⟨z, -, hz0, hzs⟩ := exists_rakedPoly_alternating_signs k hk v hv u hu hu_lt hu_set
  refine ⟨z, fun i => ?_, fun i t ht => ?_⟩
  · rw [real_inner_comm]
    exact hz0 i
  · rw [real_inner_comm]
    exact hzs i t ht

end Theorem26

end TopComb.CircleThickening
