module

public import TopComb.Strainers.Precompactness
public import TopComb.PointedConvergence.Nets
import TopComb.AlexandrovSpaces.Conditions
import TopComb.QuasiIsometries.SeparatedNets
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Packing in balls of Alexandrov spaces

A ball of radius `R` in an Alexandrov space of curvature at least `κ` and dimension at most `n`
contains at most `C / ε ^ n` points with pairwise distances at least `ε R`, for `0 < ε ≤ 1`, where
the number `C` depends only on `n`, `κ` and `R`. For `R ≤ 1` it can be chosen independently of `R`,
and for `κ ≥ 0` it is `5 ^ n` for all `R`. This is Lemma 10.9.2 of D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, with explicit constants. The proof compares volumes in the
inequality of Bishop and Gromov; positive curvature bounds are replaced by `0`.

## Main results

* `le_radialVolume_of_nonpos`, `radialVolume_le_of_nonpos`: the volume of balls in the plane of
  curvature `κ ≤ 0` lies between `r ^ n / n` and `cosh (√(-κ) r) ^ n * r ^ n / n`.
* `IsAlexandrov.card_le_of_dimH_le`: **the packing estimate**, and
  `IsAlexandrov.card_le_of_dimH_le_of_nonneg` for `κ ≥ 0`;
  `IsAlexandrov.finite_and_ncard_le_of_dimH_le` for sets that are not assumed to be finite.
* `exists_forall_ballHasNet`: balls have finite nets with a number of points that depends only on
  `κ`, `n` and the two radii.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.AlexandrovVolume TopComb.Strainers TopComb.PointedConvergence MeasureTheory
open scoped Topology ENNReal

namespace TopComb.AlexandrovLimits

/-! ### The volume of balls in planes of nonpositive curvature -/

private theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have hd (y : ℝ) : HasDerivAt (fun y => y * cosh y - sinh y) (y * sinh y) y := by
    have := ((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).fun_sub (hasDerivAt_sinh y)
    exact this.congr_deriv (by ring)
  have hm : MonotoneOn (fun y => y * cosh y - sinh y) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    exact mul_nonneg hy.le (sinh_nonneg_iff.2 hy.le)
  have := hm self_mem_Ici hx hx
  simp only [zero_mul, sinh_zero, sub_zero] at this
  linarith

variable {κ r s : ℝ} {n : ℕ}

/-- For `κ ≤ 0` and `t ≥ 0` the generalized sine is at least `t`. -/
theorem le_curvatureSine_of_nonpos (hκ : κ ≤ 0) (hr : 0 ≤ r) : r ≤ curvatureSine κ r := by
  rcases hκ.eq_or_lt with rfl | hκ
  · simp
  have h1 := sqrt_pos.2 (neg_pos.2 hκ)
  rw [curvatureSine_of_neg hκ, le_div_iff₀ h1, mul_comm]
  exact self_le_sinh_iff.2 (by positivity)

/-- For `κ ≤ 0` and `t ≥ 0` the generalized sine is at most `t cosh (√(-κ) t)`. -/
theorem curvatureSine_le_mul_cosh (hκ : κ ≤ 0) (hr : 0 ≤ r) :
    curvatureSine κ r ≤ r * cosh (√(-κ) * r) := by
  rcases hκ.eq_or_lt with rfl | hκ
  · simp
  have h1 := sqrt_pos.2 (neg_pos.2 hκ)
  rw [curvatureSine_of_neg hκ, div_le_iff₀ h1]
  calc _ ≤ _ := sinh_le_mul_cosh (by positivity)
    _ = _ := by ring

private theorem radialVolume_eq_of_nonpos (hκ : κ ≤ 0) (hr : 0 ≤ r) :
    radialVolume κ n r = ∫ t in (0 : ℝ)..r, curvatureSine κ t ^ (n - 1) :=
  radialVolume_eq_integral hr (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos.le)

private theorem integral_pow_sub_one (hn : n ≠ 0) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, t ^ (n - 1) = r ^ n / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [integral_pow]

/-- Balls in spaces of curvature `κ ≤ 0` are at least as large as Euclidean balls. -/
theorem le_radialVolume_of_nonpos (hκ : κ ≤ 0) (hn : n ≠ 0) (hr : 0 ≤ r) :
    r ^ n / n ≤ radialVolume κ n r := by
  rw [radialVolume_eq_of_nonpos hκ hr, ← integral_pow_sub_one hn]
  exact intervalIntegral.integral_mono_on hr ((continuous_pow _).intervalIntegrable _ _)
    ((continuous_curvatureSine_pow κ (n - 1)).intervalIntegrable _ _)
    fun t ht => pow_le_pow_left₀ ht.1 (le_curvatureSine_of_nonpos hκ ht.1) _

/-- An upper bound for the volume of balls in spaces of curvature `κ ≤ 0`. -/
theorem radialVolume_le_of_nonpos (hκ : κ ≤ 0) (hn : n ≠ 0) (hr : 0 ≤ r) :
    radialVolume κ n r ≤ cosh (√(-κ) * r) ^ n * (r ^ n / n) := by
  rw [radialVolume_eq_of_nonpos hκ hr, ← integral_pow_sub_one hn,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hr
    ((continuous_curvatureSine_pow κ (n - 1)).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  have h1 : cosh (√(-κ) * t) ≤ cosh (√(-κ) * r) := by
    have h2 := mul_nonneg (sqrt_nonneg (-κ)) ht.1
    have h3 := mul_le_mul_of_nonneg_left ht.2 (sqrt_nonneg (-κ))
    rw [cosh_le_cosh, abs_of_nonneg h2, abs_of_nonneg (h2.trans h3)]
    exact h3
  calc curvatureSine κ t ^ (n - 1) ≤ (t * cosh (√(-κ) * r)) ^ (n - 1) :=
        pow_le_pow_left₀ (ht.1.trans (le_curvatureSine_of_nonpos hκ ht.1))
          ((curvatureSine_le_mul_cosh hκ ht.1).trans (mul_le_mul_of_nonneg_left h1 ht.1)) _
    _ = cosh (√(-κ) * r) ^ (n - 1) * t ^ (n - 1) := by rw [mul_pow, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_cosh _) (Nat.sub_le n 1)) (pow_nonneg ht.1 _)

/-! ### The packing estimate -/

section Space

variable {X : Type*} [MetricSpace X] {R ε : ℝ} {p : X}

/-- The packing estimate for one dimension and a nonpositive bound. -/
private theorem card_le_of_dimH_eq [H : IsAlexandrov κ X] (hκ : κ ≤ 0) {m : ℕ}
    (hm : dimH (univ : Set X) = m) (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1) (s : Finset X)
    (hs : ∀ x ∈ s, dist x p ≤ R) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε * R ≤ dist x y) :
    (s.card : ℝ) ≤ (5 * cosh (√(-κ) * (5 * R / 2)) / ε) ^ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have := H.subsingleton_of_dimH_eq_zero (by simpa using hm)
    rw [pow_zero]
    exact_mod_cast Finset.card_le_one.2 fun x _ y _ => Subsingleton.elim x y
  have h1 := H.card_mul_radialVolume_le_of_dimH_eq κ hm hm0 (p := p) hR.le (mul_pos hε hR) s hs hsep
  have h2 := le_radialVolume_of_nonpos hκ hm0 (r := ε * R / 2) (by positivity)
  have h3 : radialVolume κ m (2 * R + ε * R / 2) ≤ radialVolume κ m (5 * R / 2) :=
    radialVolume_mono (by positivity) (by nlinarith)
  have h4 := radialVolume_le_of_nonpos hκ hm0 (r := 5 * R / 2) (by positivity)
  have h5 : (s.card : ℝ) * ((ε * R / 2) ^ m / m) ≤
      cosh (√(-κ) * (5 * R / 2)) ^ m * ((5 * R / 2) ^ m / m) :=
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (h1.trans (h3.trans h4))
  have hm1 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have h6 : 0 < (ε * R / 2) ^ m / (m : ℝ) := by positivity
  refine le_of_mul_le_mul_right (h5.trans_eq ?_) h6
  generalize cosh (√(-κ) * (5 * R / 2)) = c
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_pow, ← mul_pow]
  congr 2
  field_simp

variable (κ) in
/-- **The packing estimate** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Lemma 10.9.2): let `X` be an Alexandrov space of curvature at least `κ` and dimension at most `n`,
and let `0 < ε ≤ 1`. Then a ball of radius `R` contains at most `C / ε ^ n` points with pairwise
distances at least `ε R`, where `C = (5 cosh (5 √(-κ) R / 2)) ^ n`. In Mathlib `√(-κ) = 0` for
`κ ≥ 0`, so that `C = 5 ^ n` in this case. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.card_le_of_dimH_le [H : IsAlexandrov κ X]
    (hn : dimH (univ : Set X) ≤ n) (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1) (s : Finset X)
    (hs : ∀ x ∈ s, dist x p ≤ R) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε * R ≤ dist x y) :
    (s.card : ℝ) ≤ (5 * cosh (√(-κ) * (5 * R / 2))) ^ n / ε ^ n := by
  obtain ⟨m, hm⟩ := (H.exists_dimH_eq X κ).resolve_left
    (hn.trans_lt (ENNReal.natCast_lt_top n)).ne
  have hmn : m ≤ n := by rw [hm] at hn; exact_mod_cast hn
  have H' : IsAlexandrov (min κ 0) X := H.anti_curvature (min_le_left _ _)
  have h1 := card_le_of_dimH_eq (min_le_right κ 0) hm hR hε hε1 s hs hsep
  have h2 : √(-min κ 0) = √(-κ) := by
    rcases le_total κ 0 with hκ | hκ
    · rw [min_eq_left hκ]
    · rw [min_eq_right hκ, neg_zero, sqrt_zero, sqrt_eq_zero_of_nonpos (neg_nonpos.2 hκ)]
  rw [h2] at h1
  rw [← div_pow]
  refine h1.trans (pow_le_pow_right₀ ?_ hmn)
  rw [le_div_iff₀ hε]
  linarith [one_le_cosh (√(-κ) * (5 * R / 2))]

/-- The packing estimate for curvature at least `0`: a ball of radius `R` contains at most
`(5 / ε) ^ n` points with pairwise distances at least `ε R`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.card_le_of_dimH_le_of_nonneg
    [H : IsAlexandrov 0 X] (hn : dimH (univ : Set X) ≤ n) (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (s : Finset X) (hs : ∀ x ∈ s, dist x p ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε * R ≤ dist x y) : (s.card : ℝ) ≤ (5 / ε) ^ n := by
  simpa [div_pow] using H.card_le_of_dimH_le 0 hn hR hε hε1 s hs hsep

variable (κ) in
/-- The packing estimate for a set `S` of points that is not assumed to be finite. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.finite_and_ncard_le_of_dimH_le
    [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) ≤ n) (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {S : Set X} (hS : S ⊆ closedBall p R) (hsep : S.Pairwise fun x y => ε * R ≤ dist x y) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (5 * cosh (√(-κ) * (5 * R / 2))) ^ n / ε ^ n := by
  have hb (s : Finset X) (hs : (s : Set X) ⊆ S) :=
    H.card_le_of_dimH_le κ hn hR hε hε1 s (fun x hx => mem_closedBall.1 (hS (hs hx)))
      fun x hx y hy hxy => hsep (hs hx) (hs hy) hxy
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt ((5 * cosh (√(-κ) * (5 * R / 2))) ^ n / ε ^ n)
    obtain ⟨s, hs, hsN⟩ := Set.Infinite.exists_subset_card_eq hinf N
    exact absurd (hb s hs) (by rw [hsN]; exact not_le.2 hN)
  refine ⟨hfin, ?_⟩
  rw [ncard_eq_toFinset_card S hfin]
  exact hb _ (by simp)

end Space

/-- **Nets with a bounded number of points**: for all `κ`, `n`, `R` and `ε > 0` there is a number
`N` such that every ball of radius `R` in every Alexandrov space of curvature at least `κ` and
dimension at most `n` has an `ε`-net of at most `N` points. -/
theorem exists_forall_ballHasNet.{u} (κ : ℝ) (n : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (X : Type u) [MetricSpace X] [IsAlexandrov κ X], dimH (univ : Set X) ≤ n →
      ∀ p : X, BallHasNet p R ε N := by
  set S := max R 0 + ε
  have hS : 0 < S := add_pos_of_nonneg_of_pos (le_max_right _ _) hε
  set δ := ε / S
  have hδ : 0 < δ := div_pos hε hS
  have hδ1 : δ ≤ 1 := (div_le_one hS).2 (le_add_of_nonneg_left (le_max_right _ _))
  set B := (5 * cosh (√(-κ) * (5 * S / 2))) ^ n / δ ^ n
  refine ⟨⌊B⌋₊, fun X _ H hn p => ?_⟩
  obtain ⟨T, hT, hnet⟩ := QuasiIsometries.exists_pairwise_le_dist X hε
  obtain ⟨hfin, hcard⟩ := H.finite_and_ncard_le_of_dimH_le κ (S := T ∩ closedBall p S) hn hS hδ hδ1
    inter_subset_right fun x hx y hy hxy => by
      rw [div_mul_cancel₀ _ hS.ne']
      exact hT hx.1 hy.1 hxy
  rw [ncard_eq_toFinset_card _ hfin] at hcard
  refine ⟨hfin.toFinset, Nat.le_floor hcard, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hnet x
  refine ⟨y, ?_, hxy.le⟩
  rw [Finite.mem_toFinset]
  refine ⟨hy, mem_closedBall.2 ?_⟩
  linarith [dist_triangle_left y p x, mem_closedBall.1 hx, le_max_left R 0]

end TopComb.AlexandrovLimits
