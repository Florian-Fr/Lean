module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TopComb.FinslerVolume.JohnNorm

/-!
# Chapter 1, Section 2: normed spaces and Euclidean spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Sections 1.2.1 and 1.2.2, pp. 4–7.

* All vector spaces are over `ℝ`. A norm on a vector space `V` is a definite seminorm.
* The space `ℝⁿ₁` is `PiLp 1 (fun _ : Fin n => ℝ)`, the space `ℝⁿ_∞` is `Fin n → ℝ`, and `ℓ_∞(X)`
  is `lp (fun _ : X => ℝ) ∞`.
* `IsScalarProduct B`: the bilinear form `B` is symmetric and positive definite.
* `IsEuclidean V`: the norm of `V` is associated with a scalar product.
-/

@[expose] public section

open Set Module
open scoped ENNReal RealInnerProductSpace

namespace MetricGeometry

/-! ### Norms -/

section Norms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Definition 1.2.11** (p. 4): a function `N` on `V` is a norm, that is, a seminorm that vanishes
only at `0`, if and only if it is positive for `v ≠ 0` with `N(0) = 0`, homogeneous, and
subadditive. -/
theorem definition_1_2_11 (N : V → ℝ) :
    (∃ p : Seminorm ℝ V, ⇑p = N ∧ ∀ v, p v = 0 → v = 0) ↔
      ((∀ v, v ≠ 0 → 0 < N v) ∧ N 0 = 0) ∧ (∀ (k : ℝ) v, N (k • v) = |k| * N v) ∧
        ∀ v w, N (v + w) ≤ N v + N w := by
  constructor
  · rintro ⟨p, rfl, h⟩
    exact ⟨⟨fun v hv => (apply_nonneg p v).lt_of_ne' fun h0 => hv (h v h0), map_zero p⟩,
      map_smul_eq_mul p, map_add_le_add p⟩
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    exact ⟨.of N h3 h2, rfl, fun v hv => by_contra fun hne => (h0 v hne).ne' hv⟩

/-- **Definition 1.2.11** (p. 5): the function `d(v, w) = |v - w|` of a norm is a metric, and the
norm is the distance from the origin. -/
theorem definition_1_2_11_metric (N : V → ℝ) (h0 : ∀ v, v ≠ 0 → 0 < N v) (h1 : N 0 = 0)
    (h2 : ∀ (k : ℝ) v, N (k • v) = |k| * N v) (h3 : ∀ v w, N (v + w) ≤ N v + N w) :
    ∃ m : MetricSpace V, (∀ v w, m.dist v w = N (v - w)) ∧ ∀ v, N v = m.dist v 0 := by
  refine ⟨{ dist := fun v w => N (v - w)
            dist_self := fun v => by simp [h1]
            dist_comm := fun v w => ?_
            dist_triangle := fun u v w => ?_
            eq_of_dist_eq_zero := fun {v w} h =>
              by_contra fun hne => (h0 _ (sub_ne_zero.2 hne)).ne' h },
    fun _ _ => rfl, fun v => congrArg N (sub_zero v).symm⟩
  · have := h2 (-1) (v - w)
    rw [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] at this
    exact this.symm
  · have := h3 (u - v) (v - w)
    rwa [sub_add_sub_cancel] at this

end Norms

/-- **Example 1.2.12** (p. 5): the norm of `ℝⁿ₁`. -/
theorem example_1_2_12 {n : ℕ} (x : PiLp 1 fun _ : Fin n => ℝ) : ‖x‖ = ∑ i, |x i| := by
  simp [PiLp.norm_eq_sum (p := 1) (by simp)]

/-- **Example 1.2.13** (p. 5): the norm of `ℝⁿ_∞` is the largest of the numbers `|xᵢ|`. -/
theorem example_1_2_13 {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    IsGreatest (range fun i => |x i|) ‖x‖ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
      Finset.univ_nonempty
    refine ⟨i, le_antisymm (norm_le_pi_norm x i) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
      fun j => hi j (Finset.mem_univ j))⟩
  · rintro _ ⟨i, rfl⟩
    exact norm_le_pi_norm x i

/-- **Exercise 1.2.14** (a) (p. 5): `ℝ²₁` and `ℝ²_∞` are isometric. -/
theorem exercise_1_2_14_a : Nonempty ((PiLp 1 fun _ : Fin 2 => ℝ) ≃ᵢ (Fin 2 → ℝ)) := by
  refine ⟨⟨⟨fun x => ![x 0 + x 1, x 0 - x 1],
    fun y => WithLp.toLp 1 ![(y 0 + y 1) / 2, (y 0 - y 1) / 2], fun x => ?_, fun y => ?_⟩,
    Isometry.of_dist_eq fun x y => ?_⟩⟩
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp <;> ring
  · rw [dist_eq_norm, dist_eq_norm, example_1_2_12, Fin.sum_univ_two]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
    · fin_cases i
      · change |x 0 + x 1 - (y 0 + y 1)| ≤ |x 0 - y 0| + |x 1 - y 1|
        rw [add_sub_add_comm]
        exact abs_add_le _ _
      · change |x 0 - x 1 - (y 0 - y 1)| ≤ |x 0 - y 0| + |x 1 - y 1|
        rw [sub_sub_sub_comm]
        exact abs_sub _ _
    · set z : Fin 2 → ℝ := ![x 0 + x 1, x 0 - x 1] - ![y 0 + y 1, y 0 - y 1]
      have h0 : |x 0 - y 0 + (x 1 - y 1)| ≤ ‖z‖ := by
        rw [← add_sub_add_comm]
        exact norm_le_pi_norm z 0
      have h1 : |x 0 - y 0 - (x 1 - y 1)| ≤ ‖z‖ := by
        rw [← sub_sub_sub_comm]
        exact norm_le_pi_norm z 1
      change |x 0 - y 0| + |x 1 - y 1| ≤ ‖z‖
      rcases abs_cases (x 0 - y 0) with h | h <;> rcases abs_cases (x 1 - y 1) with h' | h' <;>
        linarith [le_abs_self (x 0 - y 0 + (x 1 - y 1)), neg_le_abs (x 0 - y 0 + (x 1 - y 1)),
          le_abs_self (x 0 - y 0 - (x 1 - y 1)), neg_le_abs (x 0 - y 0 - (x 1 - y 1))]

/-- For `n > 2` there is no distance-preserving map from `ℝⁿ_∞` to `ℝⁿ₁`. The unit ball of `ℝⁿ_∞`
contains `2ⁿ` points with pairwise distances `2`. In a ball of radius `1` in `ℝⁿ₁` there are at most
`2n` such points: two of them cannot have a nonzero coordinate with the same sign at the same
place. -/
theorem not_exists_isometry_sup_to_sum {n : ℕ} (hn : 2 < n) :
    ¬∃ f : (Fin n → ℝ) → PiLp 1 fun _ : Fin n => ℝ, Isometry f := by
  rintro ⟨f, hf⟩
  let v (s : Fin n → Bool) : Fin n → ℝ := fun i => if s i then 1 else -1
  let g (s : Fin n → Bool) : PiLp 1 fun _ : Fin n => ℝ := f (v s) - f 0
  have : NeZero n := ⟨by lia⟩
  have h1 (s) : ∑ i, |g s i| = 1 := by
    rw [← example_1_2_12, ← dist_eq_norm, hf.dist_eq, dist_zero_right]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
    · by_cases h : s i <;> simp [v, h]
    · have := norm_le_pi_norm (v s) 0
      by_cases h : s 0 <;> simpa [v, h] using this
  have h2 (s t) (hst : s ≠ t) : ∑ i, |g s i - g t i| = 2 := by
    have h3 : dist (g s) (g t) = 2 := by
      rw [dist_sub_right, hf.dist_eq, dist_eq_norm]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hst
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_two).2 fun j => ?_) ?_
      · by_cases h : s j <;> by_cases h' : t j <;> simp [v, h, h'] <;> norm_num
      · have := norm_le_pi_norm (v s - v t) i
        refine le_trans (le_of_eq ?_) this
        by_cases h : s i <;> by_cases h' : t i <;> simp [v, h, h'] at hi ⊢ <;> norm_num
    rwa [dist_eq_norm, example_1_2_12] at h3
  -- at each place the coordinates of two points have no common sign
  have h3 (s t) (hst : s ≠ t) (i) : |g s i - g t i| = |g s i| + |g t i| := by
    have hle (j) : |g s j - g t j| ≤ |g s j| + |g t j| := abs_sub _ _
    refine (hle i).antisymm (not_lt.1 fun hlt => ?_)
    have := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [Finset.sum_add_distrib, h1, h1, h2 s t hst] at this
    norm_num at this
  have h4 (s) : ∃ i, g s i ≠ 0 := by
    by_contra! h
    have := h1 s
    simp [h] at this
  choose i hi using h4
  have hinj : Function.Injective fun s => (i s, decide (0 < g s (i s))) := by
    intro s t hst
    by_contra hne
    simp only [Prod.mk.injEq, decide_eq_decide] at hst
    have h5 := h3 s t hne (i s)
    have hs := hi s
    have ht : g t (i s) ≠ 0 := hst.1 ▸ hi t
    have hst' : 0 < g s (i s) ↔ 0 < g t (i s) := by rw [hst.2, hst.1]
    rcases lt_or_gt_of_ne hs with h | h
    · have h' : g t (i s) < 0 := lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt (hst'.2 h')) ht
      rw [abs_of_neg h, abs_of_neg h'] at h5
      rcases abs_cases (g s (i s) - g t (i s)) with h6 | h6 <;> linarith
    · have h' := hst'.1 h
      rw [abs_of_pos h, abs_of_pos h'] at h5
      rcases abs_cases (g s (i s) - g t (i s)) with h6 | h6 <;> linarith
  have h6 := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_prod] at h6
  have h7 (m : ℕ) : (m + 3) * 2 < 2 ^ (m + 3) := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [show m + 1 + 3 = m + 3 + 1 by ring, pow_succ]; lia
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have := h7 m
  rw [show 2 + m + 1 = m + 3 by ring] at h6
  lia

/-- **Exercise 1.2.14** (b) (p. 5): `ℝⁿ₁` and `ℝⁿ_∞` are not isometric for `n > 2`. -/
theorem exercise_1_2_14_b {n : ℕ} (hn : 2 < n) :
    IsEmpty ((PiLp 1 fun _ : Fin n => ℝ) ≃ᵢ (Fin n → ℝ)) :=
  ⟨fun e => not_exists_isometry_sup_to_sum hn ⟨e.symm, e.symm.isometry⟩⟩

/-- **Example 1.2.15** (p. 5): the space `ℓ_∞(X)` consists of the bounded functions on `X`, with
pointwise addition and multiplication by scalars, and with the norm `sup |f(x)|`. -/
theorem example_1_2_15 {X : Type*} :
    (∀ f : X → ℝ, (∃ F : lp (fun _ : X => ℝ) ∞, ⇑F = f) ↔ BddAbove (range fun x => |f x|)) ∧
      (∀ (F G : lp (fun _ : X => ℝ) ∞) (c : ℝ) x, (F + c • G) x = F x + c * G x) ∧
        ∀ F : lp (fun _ : X => ℝ) ∞, ‖F‖ = ⨆ x, |F x| := by
  refine ⟨fun f => ⟨?_, fun h => ⟨⟨f, memℓp_infty_iff.2 h⟩, rfl⟩⟩, fun F G c x => rfl,
    fun F => lp.norm_eq_ciSup F⟩
  rintro ⟨F, rfl⟩
  exact memℓp_infty_iff.1 (lp.memℓp F)

/-- **Exercise 1.2.16** (p. 5): `ℝⁿ_∞ = ℓ_∞(X)` for the set `X = {1, …, n}`: a tuple is a function
on `X`. -/
theorem exercise_1_2_16 (n : ℕ) :
    ∃ e : (Fin n → ℝ) ≃ₗᵢ[ℝ] lp (fun _ : Fin n => ℝ) ∞, ∀ x i, e x i = x i := by
  refine ⟨⟨⟨⟨⟨fun x => ⟨x, memℓp_infty_iff.2 (finite_range _).bddAbove⟩, fun x y => rfl⟩,
    fun c x => rfl⟩, fun F => F, fun x => rfl, fun F => rfl⟩, fun x => ?_⟩, fun x i => rfl⟩
  refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg x) fun i => norm_le_pi_norm x i) ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (⟨x, _⟩ : lp (fun _ : Fin n => ℝ) ∞) i

/-! ### Scalar products -/

section ScalarProducts

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Definition 1.2.17** (p. 6): a scalar product is a symmetric bilinear form that is positive
definite. -/
structure IsScalarProduct (B : LinearMap.BilinForm ℝ V) : Prop where
  symm : ∀ v w, B v w = B w v
  pos : ∀ v, v ≠ 0 → 0 < B v v

/-- **Definition 1.2.17** (p. 6): the scalar products on `V` are the inner products in the sense of
Mathlib. -/
theorem definition_1_2_17 (B : LinearMap.BilinForm ℝ V) :
    IsScalarProduct B ↔ ∃ c : InnerProductSpace.Core ℝ V, ∀ v w, c.inner v w = B v w := by
  constructor
  · intro h
    exact ⟨{ inner := fun v w => B v w
             conj_inner_symm := fun v w => h.symm w v
             re_inner_nonneg := fun v => by
               rcases eq_or_ne v 0 with rfl | hv
               · simp
               · exact (h.pos v hv).le
             add_left := fun u v w => by simp
             smul_left := fun u v c => by simp
             definite := fun v hv => by_contra fun hne => (h.pos v hne).ne' hv }, fun _ _ => rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · rw [← hc, ← hc]
      exact (c.conj_inner_symm v w).symm
    · rw [← hc]
      exact lt_of_le_of_ne (c.re_inner_nonneg v) fun h => hv (c.definite v h.symm)

/-- The formula before Definition 1.2.17 (p. 5): a symmetric bilinear form is determined by its
quadratic form. -/
theorem four_mul_eq_sub {B : LinearMap.BilinForm ℝ V} (h : ∀ v w, B v w = B w v) (v w : V) :
    4 * B v w = B (v + w) (v + w) - B (v - w) (v - w) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, h w v]
  ring

/-- **Exercise 1.2.19** (p. 6), the inequality of the hint: `⟨v, w⟩ ≤ |v| |w|`. -/
theorem exercise_1_2_19_cauchySchwarz {B : LinearMap.BilinForm ℝ V} (hB : IsScalarProduct B)
    (v w : V) : B v w ≤ √(B v v) * √(B w w) := by
  have h0 (u : V) : 0 ≤ B u u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hB.pos u hu).le
  rw [← Real.sqrt_mul (h0 v)]
  refine Real.le_sqrt_of_sq_le ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hpos := hB.pos w hw
  have h := h0 (v - (B v w / B w w) • w)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hB.symm w v] at h
  have h2 : B v v - B v w / B w w * B v w - B v w / B w w * (B v w - B v w / B w w * B w w) =
      (B v v * B w w - B v w ^ 2) / B w w := by
    field_simp
    ring
  rw [h2, le_div_iff₀ hpos, zero_mul] at h
  linarith

/-- **Exercise 1.2.19** (p. 6): the triangle inequality for the norm `√⟨v, v⟩` associated with a
scalar product. -/
theorem exercise_1_2_19 {B : LinearMap.BilinForm ℝ V} (hB : IsScalarProduct B) (v w : V) :
    √(B (v + w) (v + w)) ≤ √(B v v) + √(B w w) := by
  have h0 (u : V) : 0 ≤ B u u := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (hB.pos u hu).le
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h := exercise_1_2_19_cauchySchwarz hB v w
  rw [add_sq, Real.sq_sqrt (h0 v), Real.sq_sqrt (h0 w)]
  simp only [map_add, LinearMap.add_apply, hB.symm w v]
  linarith

end ScalarProducts

/-! ### Euclidean norms -/

/-- **Definition 1.2.18** (p. 6): a norm is Euclidean if it is associated with a scalar product `B`,
`|v| = √⟨v, v⟩`. -/
def IsEuclidean (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∃ B : LinearMap.BilinForm ℝ V, IsScalarProduct B ∧ ∀ v, ‖v‖ = √(B v v)

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isEuclidean_of_innerProductSpace (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : IsEuclidean V := by
  refine ⟨LinearMap.mk₂ ℝ (fun v w => ⟪v, w⟫) inner_add_left
    (fun c v w => real_inner_smul_left v w c) inner_add_right
    (fun c v w => real_inner_smul_right v w c), ⟨fun v w => real_inner_comm w v,
    fun v hv => real_inner_self_pos.2 hv⟩, norm_eq_sqrt_real_inner⟩

/-- **Definition 1.2.18** (p. 6): the norm is Euclidean if and only if the normed space `V` is an
inner product space in the sense of Mathlib. -/
theorem definition_1_2_18 :
    IsEuclidean V ↔ ∃ i : InnerProductSpace ℝ V, i.toNormedSpace = ‹NormedSpace ℝ V› := by
  constructor
  · rintro ⟨B, hB, h⟩
    refine ⟨{ ‹NormedSpace ℝ V› with
              inner := fun v w => B v w
              norm_sq_eq_re_inner := fun v => ?_
              conj_inner_symm := fun v w => hB.symm w v
              add_left := fun u v w => by simp
              smul_left := fun u v c => by simp }, rfl⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [h, Real.sq_sqrt (hB.pos v hv).le]
      rfl
  · rintro ⟨i, rfl⟩
    exact isEuclidean_of_innerProductSpace V

/-- **Exercise 1.2.20** (p. 6): a norm is Euclidean if and only if it satisfies the parallelogram
law. -/
theorem exercise_1_2_20 :
    IsEuclidean V ↔ ∀ v w : V, ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  constructor
  · rintro ⟨B, hB, h⟩ v w
    have h0 (u : V) : ‖u‖ ^ 2 = B u u := by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · rw [h, Real.sq_sqrt (hB.pos u hu).le]
    simp only [h0, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  · intro h
    let i : InnerProductSpace ℝ V := .ofNorm ℝ fun x y => by simpa only [sq] using h x y
    exact isEuclidean_of_innerProductSpace V

/-- **Exercise 1.2.21** (p. 6): `ℝⁿ₁` is not a Euclidean space for `n > 1`. -/
theorem exercise_1_2_21_sum {n : ℕ} (hn : 1 < n) :
    ¬IsEuclidean (PiLp 1 fun _ : Fin n => ℝ) := by
  intro h
  let i : Fin n := ⟨0, by lia⟩
  let j : Fin n := ⟨1, hn⟩
  have hij : i ≠ j := by simp [i, j]
  have := exercise_1_2_20.1 h (WithLp.toLp 1 (Pi.single i 1)) (WithLp.toLp 1 (Pi.single j 1))
  have hs (c : ℝ) (hc : |c| = 1) : ∑ k, |(Pi.single i 1 : Fin n → ℝ) k +
      c * (Pi.single j 1 : Fin n → ℝ) k| = 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}), Finset.sum_pair hij]
    · simp [hij, hij.symm, hc]
      norm_num
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  have h1 := hs 1 (by simp)
  have h2 := hs (-1) (by simp)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  rw [example_1_2_12, example_1_2_12, example_1_2_12, example_1_2_12] at this
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, h1, h2] at this
  have h3 (l : Fin n) : ∑ k, |(Pi.single l 1 : Fin n → ℝ) k| = 1 := by
    rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]
    simp
  rw [h3, h3] at this
  norm_num at this

/-- **Exercise 1.2.21** (p. 6): `ℝⁿ_∞` is not a Euclidean space for `n > 1`. -/
theorem exercise_1_2_21_sup {n : ℕ} (hn : 1 < n) : ¬IsEuclidean (Fin n → ℝ) := by
  intro h
  let i : Fin n := ⟨0, by lia⟩
  let j : Fin n := ⟨1, hn⟩
  have hij : i ≠ j := by simp [i, j]
  have := exercise_1_2_20.1 h (Pi.single i 1) (Pi.single j 1)
  have hs (c : ℝ) (hc : |c| = 1) : ‖(Pi.single i 1 + c • Pi.single j 1 : Fin n → ℝ)‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_) ?_
    · by_cases h1 : k = i
      · subst h1; simp [hij]
      · by_cases h2 : k = j
        · subst h2; simp [hij.symm, hc]
        · simp [h1, h2]
    · refine le_trans ?_ (norm_le_pi_norm _ i)
      simp [hij]
  have h1 := hs 1 (by simp)
  have h2 := hs (-1) (by simp)
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at h1 h2
  rw [h1, h2, Pi.norm_single, Pi.norm_single] at this
  norm_num at this

/-- **Proposition 1.2.22** (p. 7): every `n`-dimensional Euclidean space is isomorphic to `ℝⁿ` by a
linear map that preserves the scalar products, and hence the distances. -/
theorem proposition_1_2_22 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    [FiniteDimensional ℝ V] (hn : finrank ℝ V = n) :
    ∃ f : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] V, (∀ x y, ⟪f x, f y⟫ = ⟪x, y⟫) ∧ Isometry f := by
  subst hn
  let f := (stdOrthonormalBasis ℝ V).repr.symm
  exact ⟨f.toLinearEquiv, f.inner_map_map, f.isometry⟩

/-- **Exercise 1.2.23** (p. 7): a distance-preserving map between Euclidean spaces is the
composition of a linear map and a parallel translation. -/
theorem exercise_1_2_23 {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {f : V → W} (hf : Isometry f) :
    ∃ (L : V →ₗ[ℝ] W) (b : W), ∀ v, f v = L v + b := by
  refine ⟨hf.affineIsometryOfStrictConvexSpace.linear, f 0, fun v => ?_⟩
  have := hf.affineIsometryOfStrictConvexSpace.toAffineMap.map_vadd 0 v
  simpa using this

/-- **Exercise 1.2.23** (p. 7), the example: the map `t ↦ (t, |t|)` from `ℝ` to `ℝ²_∞` preserves the
distances and is not affine. -/
theorem exercise_1_2_23_example : Isometry (fun t : ℝ => ![t, |t|]) ∧
    ¬∃ (L : ℝ →ₗ[ℝ] Fin 2 → ℝ) (b : Fin 2 → ℝ), ∀ t, ![t, |t|] = L t + b := by
  constructor
  · refine Isometry.of_dist_eq fun s t => ?_
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
      (dist_le_pi_dist ![s, |s|] ![t, |t|] 0)
    fin_cases i
    · exact le_rfl
    · exact abs_abs_sub_abs_le_abs_sub s t
  · rintro ⟨L, b, h⟩
    have h0 := congrFun (h 0) 1
    have h1 := congrFun (h 1) 1
    have h2 := congrFun (h (-1)) 1
    simp only [map_zero, map_neg, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h0 h1 h2
    simp at h0 h1 h2
    linarith

/-- **Exercise 1.2.24** (p. 7): a finite-dimensional normed space is Euclidean if and only if for
any two vectors with the same norm there is a linear isometry that maps one to the other. The norm
whose unit ball is the ellipsoid of largest volume in the unit ball of `V` is invariant under the
linear isometries of `V`; if they act transitively, it is a multiple of the norm of `V`. -/
theorem exercise_1_2_24 [FiniteDimensional ℝ V] :
    IsEuclidean V ↔ ∀ v w : V, ‖v‖ = ‖w‖ → ∃ f : V →ₗᵢ[ℝ] V, f v = w := by
  constructor
  · intro h v w hvw
    obtain ⟨i, rfl⟩ := definition_1_2_18.1 h
    exact ⟨((ℝ ∙ (v - w))ᗮ.reflection).toLinearIsometry, Submodule.reflection_sub hvw⟩
  intro h
  let e : EuclideanSpace ℝ (Fin (finrank ℝ V)) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V))) :=
    (normSeminorm ℝ V).comp e.toLinearEquiv.toLinearMap
  have hpe (x) : p x = ‖e x‖ := rfl
  have hp : TopComb.FinslerVolume.IsDefinite p := fun x hx => by
    rwa [hpe, norm_eq_zero, map_eq_zero_iff e e.injective] at hx
  obtain ⟨B, hB, hd, -⟩ := TopComb.FinslerVolume.exists_johnNorm_eq hp
  -- the norm `johnNorm p` has the same value at two vectors of the same length
  have h1 (x y) (hxy : p x = p y) : ‖B x‖ = ‖B y‖ := by
    obtain ⟨f, hf⟩ := h (e x) (e y) hxy
    let f' : V ≃ₗᵢ[ℝ] V := f.toLinearIsometryEquiv rfl
    let A := (e.toLinearEquiv.trans f'.toLinearEquiv).trans e.symm.toLinearEquiv
    have hA (z) : e (A z) = f (e z) := e.apply_symm_apply _
    have h2 := TopComb.FinslerVolume.johnNorm_comp hp (A := A.toLinearMap)
      (LinearEquiv.isUnit_det' A).ne_zero
    have h3 : p.comp A.toLinearMap = p := Seminorm.ext fun z => by
      change ‖e (A z)‖ = ‖e z‖
      rw [hA, f.norm_map]
    rw [h3] at h2
    have h4 : A x = y := e.injective ((hA x).trans hf)
    have h5 := DFunLike.congr_fun h2 x
    change _ = TopComb.FinslerVolume.johnNorm p (A x) at h5
    rwa [h4, hB, hB] at h5
  -- so it is a multiple of the norm of `V`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, p x = c * ‖B x‖ := by
    by_cases hV : ∃ u, p u ≠ 0
    · obtain ⟨u, hu⟩ := hV
      have hu0 : 0 < p u := (apply_nonneg p u).lt_of_ne' hu
      have hBu : 0 < ‖B u‖ := by
        rw [← hB]
        exact lt_of_lt_of_le hu0 (TopComb.FinslerVolume.le_johnNorm hp u)
      refine ⟨p u / ‖B u‖, fun x => ?_⟩
      rcases eq_or_ne (p x) 0 with hx | hx
      · rw [hx, hp x hx, map_zero, norm_zero, mul_zero]
      · have hx0 : 0 < p x := (apply_nonneg p x).lt_of_ne' hx
        have := h1 ((p u / p x) • x) u (by
          rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx])
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at this
        have hBx : ‖B x‖ ≠ 0 := by
          rintro h0
          rw [h0, mul_zero] at this
          exact hBu.ne this
        rw [← this]
        field_simp
    · push Not at hV
      exact ⟨0, fun x => by rw [hV, zero_mul]⟩
  refine exercise_1_2_20.2 fun v w => ?_
  have h2 (v : V) : ‖v‖ = c * ‖B (e.symm v)‖ := by
    rw [← hc, hpe, e.apply_symm_apply]
  have h3 := parallelogram_law_with_norm ℝ (B (e.symm v)) (B (e.symm w))
  simp only [h2, map_add, map_sub, mul_pow]
  linear_combination c ^ 2 * h3

end Euclidean

end MetricGeometry
