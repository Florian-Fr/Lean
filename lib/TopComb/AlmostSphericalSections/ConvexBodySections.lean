module

public import TopComb.AlmostSphericalSections.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Norm
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TopComb.AlmostSphericalSections.DvoretzkyRogersBasis
import TopComb.AlmostSphericalSections.GaussianIncrements

/-!
# Dvoretzky's theorem for convex bodies with the origin in the interior

Let `K` be a compact convex set in the `n`-dimensional Euclidean space with the origin in its
interior. For `0 < ε ≤ 1` and every `k ≤ c ε² log n` there is a linear subspace `L` of dimension `k`
such that `K ∩ L` contains a ball of `L` with the center `0` and lies in the ball with the same
center and the radius multiplied by `1 + ε`. Here `c = 1 / 40000000`. The set `K` need not be
symmetric, and the bound has the order `ε²` in `ε` without a logarithmic factor. In other words the
dimension `n = exp (O (k / ε²))` is sufficient.

The gauge `p` of `K` is subadditive and positively homogeneous. If `p ≤ b ‖·‖`, then it has the
Lipschitz constant `b`, and the bound for Lipschitz functions of Gaussian linear maps gives sections
of dimension proportional to `ε² (M / b)²`, where `M` is the Gaussian mean of `p`. For the lower
bound of `M` the lemma of Dvoretzky and Rogers is applied to the symmetric body `K ∩ -K`, whose norm
is at most `p x + p (-x)`; the two summands have the same mean.

* `TopComb.exists_linearMap_gauge_bounds`: almost isometric maps from a Euclidean space.
* `TopComb.exists_section_closedBall_of_linearMap`: from linear maps to sections between two balls.
* `TopComb.exists_section_closedBall_of_mul_le`: sections in terms of `M / b`.
* `TopComb.exists_section_closedBall_of_le_log`: Dvoretzky's theorem.

## References

* D. G. Larman, P. Mani, *Almost ellipsoidal sections and projections of convex bodies*, Math. Proc.
  Cambridge Philos. Soc. 77 (1975), 529–546.
* Y. Gordon, *Gaussian processes and almost spherical sections of convex bodies*, Ann. Probab. 16
  (1988), 180–188.
* G. Schechtman, *A remark concerning the dependence on ε in Dvoretzky's theorem*, Geometric Aspects
  of Functional Analysis (1987–88), Lecture Notes in Math. 1376 (1989), 274–277.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.6.
-/

public section

open MeasureTheory ProbabilityTheory Metric Module

open scoped NNReal Topology Pointwise

namespace TopComb

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {K : Set E}

/-- The gauge of a convex neighborhood of `0` that is at most `b ‖·‖` has the Lipschitz constant
`b`. -/
theorem lipschitzWith_gauge_of_le (hK : Convex ℝ K) (h0 : K ∈ 𝓝 0) {b : ℝ≥0}
    (hp : ∀ x, gauge K x ≤ b * ‖x‖) : LipschitzWith b (gauge K) := by
  refine LipschitzWith.of_le_add_mul b fun x y => ?_
  have h1 := gauge_add_le hK (absorbent_nhds_zero h0) y (x - y)
  rw [add_sub_cancel] at h1
  rw [dist_eq_norm]
  exact h1.trans (by gcongr; exact hp _)

section Gaussian

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Almost isometric maps from a Euclidean space.** Let `K` be a convex neighborhood of `0` in
`E` whose gauge `p` satisfies `p x ≤ b ‖x‖`, let `M` be the mean of `p` with respect to the standard
Gaussian measure, and let `0 < ε ≤ 1`. If `1089 b² k ≤ ε² M²`, then there are an injective linear
map `S` from the Euclidean space `ℝᵏ` to `E` and a number `a > 0` such that
`a ‖x‖ ≤ p (S x) ≤ (1 + ε) a ‖x‖` for all `x`. -/
theorem exists_linearMap_gauge_bounds (hK : Convex ℝ K) (h0 : K ∈ 𝓝 0) {b : ℝ} (hb : 0 < b)
    (hp : ∀ x, gauge K x ≤ b * ‖x‖) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : 1089 * b ^ 2 * k ≤ ε ^ 2 * (∫ x, gauge K x ∂stdGaussian E) ^ 2) :
    ∃ S : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E, Function.Injective S ∧ ∃ a : ℝ, 0 < a ∧
      ∀ x, a * ‖x‖ ≤ gauge K (S x) ∧ gauge K (S x) ≤ (1 + ε) * a * ‖x‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨0, Function.injective_of_subsingleton _, 1, one_pos, fun x => ?_⟩
    simp [Subsingleton.elim x 0]
  set M := ∫ x, gauge K x ∂stdGaussian E with hM
  have hM0 : 0 ≤ M := integral_nonneg fun x => gauge_nonneg x
  have hk1 : (0 : ℝ) < k := by exact_mod_cast hk0
  have hMpos : 0 < M := by
    refine hM0.lt_of_ne fun h => ?_
    rw [← h] at hk
    have h1 : 0 < 1089 * b ^ 2 * k := by positivity
    norm_num at hk
    linarith
  lift b to ℝ≥0 using hb.le
  have hf := lipschitzWith_gauge_of_le hK h0 hp
  have hprob := measureReal_exists_lt_abs_sub_integral_le (k := k) (by exact_mod_cast hb) hf
  obtain ⟨ω, hω⟩ : ∃ ω : Fin k → E, ¬∃ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 ∧
      11 * b * √k < |gauge K (∑ i, x i • ω i) - M| := by
    by_contra! hall
    rw [Set.eq_univ_of_forall (s := {ω | _}) hall, probReal_univ] at hprob
    norm_num at hprob
  push Not at hω
  have hs : 11 * b * √k ≤ ε / 3 * M := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hk1.le]
    nlinarith
  let S : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E :=
    { toFun := fun x => ∑ i, x i • ω i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] }
  set a := (1 - ε / 3) * M with ha
  have ha0 : 0 < a := mul_pos (by linarith) hMpos
  have h1 : ∀ x, ‖x‖ = 1 → a ≤ gauge K (S x) ∧ gauge K (S x) ≤ (1 + ε) * a := fun x hx => by
    have h2 := abs_le.1 ((hω x hx).trans hs)
    have h3 : gauge K (S x) = gauge K (∑ i, x i • ω i) := rfl
    rw [h3]
    refine ⟨by linarith [h2.1], ?_⟩
    have h4 : (1 + ε / 3) * M ≤ (1 + ε) * a := by
      rw [ha, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hM0
    linarith [h2.2]
  have h2 : ∀ x, a * ‖x‖ ≤ gauge K (S x) ∧ gauge K (S x) ≤ (1 + ε) * a * ‖x‖ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h3 := h1 (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜 := ℝ) hx)
    rwa [map_smul, gauge_smul_of_nonneg (inv_pos.2 hx').le, smul_eq_mul, inv_mul_eq_div,
      le_div_iff₀ hx', div_le_iff₀ hx'] at h3
  refine ⟨S, (injective_iff_map_eq_zero S).2 fun x hx => ?_, a, ha0, h2⟩
  have h3 := (h2 x).1
  rw [hx, gauge_zero] at h3
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h3 ha0)

end Gaussian

/-- **Sections between two balls.** Let `K` be a closed convex neighborhood of `0` in `E` and let
`S` be an injective linear map from a Euclidean space `V` to `E` with `a ‖x‖ ≤ p (S x) ≤ t a ‖x‖`
for the gauge `p` of `K`, where `a, t > 0`. For every `k` with `2 k ≤ dim V + 1` the range of `S`
has a subspace `L` of dimension `k` such that `K ∩ L` lies between the balls of `L` with the center
`0` and the radii `r` and `t r`, for some `r > 0`. -/
theorem exists_section_closedBall_of_linearMap [FiniteDimensional ℝ V] (hK : Convex ℝ K)
    (hKc : IsClosed K) (h0 : K ∈ 𝓝 0) {t : ℝ} (ht : 0 < t) {S : V →ₗ[ℝ] E}
    (hS : Function.Injective S) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, a * ‖x‖ ≤ gauge K (S x) ∧ gauge K (S x) ≤ t * a * ‖x‖) {k : ℕ}
    (hk : 2 * k ≤ finrank ℝ V + 1) :
    ∃ L ≤ S.range, finrank ℝ L = k ∧ ∃ r : ℝ, 0 < r ∧ closedBall 0 r ⊆ ((↑) ⁻¹' K : Set L) ∧
      ((↑) ⁻¹' K : Set L) ⊆ closedBall 0 (t * r) := by
  have hmem : ∀ x, x ∈ K ↔ gauge K x ≤ 1 := fun x => by
    rw [gauge_le_one_iff_mem_closure hK h0, hKc.closure_eq]
  let e : V ≃ₗ[ℝ] S.range := LinearEquiv.ofInjective S hS
  have he : ∀ y : S.range, S (e.symm y) = y := fun y => by
    conv_rhs => rw [← e.apply_symm_apply y]
    exact (LinearEquiv.ofInjective_apply _ _).symm
  obtain ⟨L, hL, hLk, r, hr, h1⟩ := exists_submodule_le_norm_map_eq S.range
    (e.symm.toLinearMap.toContinuousLinearMap) (k := k) (by rwa [← e.finrank_eq])
  have h2 : ∀ x ∈ L, a * (r * ‖x‖) ≤ gauge K x ∧ gauge K x ≤ t * a * (r * ‖x‖) := fun x hx => by
    have h3 := h (e.symm ⟨x, hL hx⟩)
    rw [he] at h3
    rw [← h1 x hx]
    exact h3
  refine ⟨L, hL, hLk, ?_⟩
  rcases hr.eq_or_lt with hr0 | hr0
  · -- the subspace is trivial
    have h3 : ∀ x : L, x = 0 := fun x => by
      have h4 := h1 x x.2
      rw [← hr0, zero_mul, norm_eq_zero] at h4
      have h5 := e.symm.injective (h4.trans (map_zero e.symm).symm)
      exact Subtype.ext (congrArg (Subtype.val : S.range → E) h5)
    refine ⟨1, one_pos, fun x _ => ?_, fun x _ => ?_⟩
    · rw [h3 x]
      exact mem_of_mem_nhds (x := (0 : E)) h0
    · rw [h3 x]
      exact mem_closedBall_self (by linarith)
  · refine ⟨(t * a * r)⁻¹, by positivity, fun x hx => ?_, fun x hx => ?_⟩
    · rw [mem_closedBall_zero_iff, ← div_one (‖x‖), ← one_div,
        div_le_div_iff₀ one_pos (by positivity)] at hx
      rw [Set.mem_preimage, hmem]
      rw [← Submodule.norm_coe] at hx
      exact (h2 x x.2).2.trans (by linarith)
    · rw [Set.mem_preimage, hmem] at hx
      have h3 := (h2 x x.2).1.trans hx
      rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, mul_assoc t, mul_inv,
        mul_inv_cancel_left₀ ht.ne', ← one_div,
        le_div_iff₀ (by positivity)]
      linarith

section Sections

variable [FiniteDimensional ℝ E]

/-- **Almost spherical sections in terms of the Gaussian mean.** Let `K` be a closed convex
neighborhood of `0` in `E` whose gauge is at most `b ‖·‖`, let `M` be the mean of the gauge with
respect to the standard Gaussian measure, and let `0 < ε ≤ 1`. If `2178 b² k ≤ ε² M²`, then there is
a linear subspace `L` of dimension `k` such that `K ∩ L` lies between the balls of `L` with the
center `0` and the radii `r` and `(1 + ε) r`, for some `r > 0`. -/
theorem exists_section_closedBall_of_mul_le [MeasurableSpace E] [BorelSpace E] (hK : Convex ℝ K)
    (hKc : IsClosed K) (h0 : K ∈ 𝓝 0) {b : ℝ} (hb : 0 < b) (hp : ∀ x, gauge K x ≤ b * ‖x‖) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : 2178 * b ^ 2 * k ≤ ε ^ 2 * (∫ x, gauge K x ∂stdGaussian E) ^ 2) :
    ∃ L : Submodule ℝ E, finrank ℝ L = k ∧ ∃ r : ℝ, 0 < r ∧
      closedBall 0 r ⊆ ((↑) ⁻¹' K : Set L) ∧ ((↑) ⁻¹' K : Set L) ⊆ closedBall 0 ((1 + ε) * r) := by
  have h1 : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast Nat.sub_le _ _
  obtain ⟨S, hS, a, ha, h⟩ := exists_linearMap_gauge_bounds hK h0 hb hp hε hε1 (k := 2 * k - 1)
    (le_trans (by nlinarith [sq_nonneg b]) hk)
  obtain ⟨L, -, hL⟩ := exists_section_closedBall_of_linearMap hK hKc h0 (by linarith) hS ha h
    (k := k) (by rw [finrank_euclideanSpace_fin]; omega)
  exact ⟨L, hL⟩

/-- **The Gaussian mean of a gauge.** Let `K` be a compact convex neighborhood of `0` in the
`n`-dimensional space `E`, and let `m ≤ (n + 1) / 2`, `m ≥ 1`. There is an injective linear map `J`
from `ℝᵐ` to `E` such that the gauge of `J⁻¹(K)` is at most the Euclidean norm and the square of its
Gaussian mean is at least `log m / 8192`. -/
theorem exists_linearMap_log_le_integral_gauge (hK : Convex ℝ K) (hKc : IsCompact K) (h0 : K ∈ 𝓝 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : 2 * m ≤ finrank ℝ E + 1) :
    ∃ J : EuclideanSpace ℝ (Fin m) →L[ℝ] E, Function.Injective J ∧
      (∀ x, gauge (J ⁻¹' K) x ≤ ‖x‖) ∧
        Real.log m / 8192 ≤
          (∫ x, gauge (J ⁻¹' K) x ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ 2 := by
  have hn : m ≤ finrank ℝ E := by omega
  have hn0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  -- the symmetric body
  have h0' : -K ∈ 𝓝 (0 : E) := by simpa using neg_mem_nhds_zero E h0
  have hK₂ : IsSymmetricBody (K ∩ -K) :=
    ⟨hK.inter hK.neg, hKc.inter hKc.neg, fun x hx => ⟨hx.2, by simpa using hx.1⟩,
      ⟨0, mem_interior_iff_mem_nhds.2 (Filter.inter_mem h0 h0')⟩⟩
  obtain ⟨T, u, h1, h2⟩ := hK₂.exists_orthonormalBasis_gauge_image_ge
  -- the isometry given by the first vectors of the basis
  let B := EuclideanSpace.basisFun (Fin m) ℝ
  let v : Fin m → E := fun i => u (Fin.castLE hn i)
  have hv : Orthonormal ℝ v := u.orthonormal.comp _ (Fin.castLE_injective hn)
  let I₀ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E := B.toBasis.constr ℝ v
  have hI₀ : ∀ i, I₀ (B i) = v i := fun i => by
    rw [← B.coe_toBasis]
    exact B.toBasis.constr_basis ℝ v i
  let I : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E :=
    I₀.isometryOfOrthonormal (v := B.toBasis) (by rw [B.coe_toBasis]; exact B.orthonormal) (by
      rw [B.coe_toBasis, show I₀ ∘ B = v from funext hI₀]
      exact hv)
  have hIB : ∀ i, I (B i) = v i := hI₀
  let J : EuclideanSpace ℝ (Fin m) →L[ℝ] E :=
    (T.symm : E →L[ℝ] E).comp I.toContinuousLinearMap
  have hJ : ∀ x, J x = T.symm (I x) := fun x => rfl
  have hJinj : Function.Injective J := T.symm.injective.comp I.injective
  set p : EuclideanSpace ℝ (Fin m) → ℝ := gauge (J ⁻¹' K) with hp
  have hpq : ∀ x, gauge (K ∩ -K) (J x) = gauge (T '' (K ∩ -K)) (I x) := fun x => by
    rw [← gauge_image_apply (K ∩ -K) T, hJ, T.apply_symm_apply]
  have hple : ∀ x, p x ≤ ‖x‖ := fun x => by
    rw [hp, gauge_preimage_apply]
    refine (gauge_mono hK₂.absorbent Set.inter_subset_left _).trans ?_
    rw [hpq, ← I.norm_map x]
    exact h1 _
  refine ⟨J, hJinj, hple, ?_⟩
  -- the norm of the symmetric body
  let q : Seminorm ℝ (EuclideanSpace ℝ (Fin m)) := hK₂.seminorm.comp (J : _ →ₗ[ℝ] E)
  have hq : ∀ x, q x = gauge (K ∩ -K) (J x) := fun x => rfl
  have hqp : ∀ x, q x ≤ p x + p (-x) := fun x => by
    rw [hq, hp, gauge_preimage_apply, gauge_preimage_apply, map_neg]
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨a, ha, ha1, y, hy, hya⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero h0)
      (lt_add_of_pos_right (gauge K (J x)) (half_pos hδ))
    obtain ⟨c, hc, hc1, z, hz, hzc⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero h0)
      (lt_add_of_pos_right (gauge K (-J x)) (half_pos hδ))
    have h0K := mem_of_mem_nhds h0
    have hac : 0 < a + c := by positivity
    have hx : J x ∈ (a + c) • (K ∩ -K) := by
      refine ⟨(a + c)⁻¹ • J x, ⟨?_, ?_⟩, by
        change (a + c) • (a + c)⁻¹ • J x = J x
        rw [smul_inv_smul₀ hac.ne']⟩
      · have h3 := hK hy h0K (a := a / (a + c)) (b := c / (a + c)) (by positivity) (by positivity)
          (by field_simp)
        rw [smul_zero, add_zero] at h3
        convert h3 using 1
        rw [← hya]
        change (a + c)⁻¹ • a • y = _
        rw [smul_smul, inv_mul_eq_div]
      · have h3 := hK hz h0K (a := c / (a + c)) (b := a / (a + c)) (by positivity) (by positivity)
          (by field_simp; ring)
        rw [smul_zero, add_zero] at h3
        rw [Set.mem_neg]
        convert h3 using 1
        rw [← smul_neg, ← hzc]
        change (a + c)⁻¹ • c • z = _
        rw [smul_smul, inv_mul_eq_div]
    linarith [gauge_le_of_mem hac.le hx]
  have hpc : Convex ℝ (J ⁻¹' K) := hK.linear_preimage J.toLinearMap
  have hp0 : J ⁻¹' K ∈ 𝓝 0 := J.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  have hpi : Integrable p (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    integrable_stdGaussian_of_lipschitzWith (lipschitzWith_gauge_of_le hpc hp0 (b := 1) fun x => by
      simpa using hple x)
  have hneg : (stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun x => -x) = stdGaussian _ :=
    IsGaussian.map_neg_eq_self _ integral_id_stdGaussian
  have hpi' : Integrable (fun x => p (-x)) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    rw [← hneg] at hpi
    exact hpi.comp_measurable measurable_neg
  have hint : ∫ x, p (-x) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = ∫ x, p x ∂stdGaussian _ := by
    conv_rhs => rw [← hneg]
    rw [integral_map measurable_neg.aemeasurable (by rw [hneg]; exact hpi.aestronglyMeasurable)]
  have hM : ∫ x, q x ∂stdGaussian (EuclideanSpace ℝ (Fin m)) ≤ 2 * ∫ x, p x ∂stdGaussian _ := by
    refine (integral_mono (q.integrable_seminorm_stdGaussian)
      (hpi.add hpi') hqp).trans (le_of_eq ?_)
    rw [integral_add' hpi hpi', hint]
    ring
  have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hlow := q.mul_sqrt_log_finrank_div_le_integral_seminorm_stdGaussian B
    (Real.sqrt_nonneg (1 / 2)) fun i => by
      rw [hq, hpq, hIB]
      refine (Real.sqrt_le_sqrt ?_).trans (h2 _)
      have h3 : ((Fin.castLE hn i : Fin _) : ℕ) = i := rfl
      rw [h3, le_sub_comm, div_le_iff₀ hn0]
      have h4 : 2 * (i : ℕ) + 1 ≤ finrank ℝ E := by omega
      have h5 : 2 * ((i : ℕ) : ℝ) + 1 ≤ finrank ℝ E := by exact_mod_cast h4
      linarith
  rw [finrank_euclideanSpace_fin] at hlow
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  have h3 := pow_le_pow_left₀ (by positivity) (hlow.trans hM) 2
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hlogm, Real.sq_sqrt (by norm_num)] at h3
  linarith

/-- **Dvoretzky's theorem for convex bodies with the origin in the interior** (J. Matoušek,
*Lectures on Discrete Geometry*, Section 14.6). Let `K` be a compact convex set in the
`n`-dimensional Euclidean space `E` with `0` in its interior, and let `0 < ε ≤ 1`. For every `k`
with `k ≤ ε² log n / 40000000` there is a linear subspace `L` of dimension `k` such that `K ∩ L`
lies between the balls of `L` with the center `0` and the radii `r` and `(1 + ε) r`, for some `r >
0`. -/
theorem exists_section_closedBall_of_le_log (hK : Convex ℝ K) (hKc : IsCompact K)
    (h0 : 0 ∈ interior K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : k ≤ ε ^ 2 * Real.log (finrank ℝ E) / 40000000) :
    ∃ L : Submodule ℝ E, finrank ℝ L = k ∧ ∃ r : ℝ, 0 < r ∧
      closedBall 0 r ⊆ ((↑) ⁻¹' K : Set L) ∧ ((↑) ⁻¹' K : Set L) ⊆ closedBall 0 ((1 + ε) * r) := by
  rw [mem_interior_iff_mem_nhds] at h0
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨⊥, finrank_bot ℝ E, 1, one_pos, fun x _ => ?_, fun x _ => ?_⟩
    · rw [Subsingleton.elim x 0]
      exact mem_of_mem_nhds (x := (0 : E)) h0
    · rw [Subsingleton.elim x 0]
      exact mem_closedBall_self (by linarith)
  set n := finrank ℝ E with hn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hlogn : 40000000 ≤ Real.log n := by
    by_contra! hlt
    rcases le_or_gt (Real.log n) 0 with h1 | h1
    · nlinarith [sq_nonneg ε]
    · nlinarith [sq_nonneg ε]
  have hn1 : (0 : ℝ) < n := by
    refine (Nat.cast_nonneg n).lt_of_ne fun h => ?_
    rw [← h, Real.log_zero] at hlogn
    norm_num at hlogn
  set m := (n + 1) / 2 with hm
  have hnm : (n : ℝ) / 2 ≤ m := by
    rw [div_le_iff₀ two_pos]
    exact_mod_cast (by omega : n ≤ m * 2)
  have hm1 : 1 ≤ m := by
    have h1 : 0 < n := by exact_mod_cast hn1
    omega
  have hlogm : Real.log n / 2 ≤ Real.log m := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hnm)
    rw [Real.log_div hn1.ne' two_ne_zero]
    linarith [Real.log_two_lt_d9]
  obtain ⟨J, hJ, hp, hM⟩ := exists_linearMap_log_le_integral_gauge hK hKc h0 hm1 (by omega)
  have hpc : Convex ℝ (J ⁻¹' K) := hK.linear_preimage J.toLinearMap
  have hp0 : J ⁻¹' K ∈ 𝓝 0 := J.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨S, hS, a, ha, h⟩ := exists_linearMap_gauge_bounds hpc hp0 one_pos
    (fun x => by simpa using hp x) hε hε1 (k := 2 * k - 1) (by
      have h1 : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast Nat.sub_le _ _
      have h2 : ε ^ 2 * (Real.log n / 2 / 8192) ≤ ε ^ 2 * (Real.log m / 8192) := by gcongr
      have h3 := mul_le_mul_of_nonneg_left hM (sq_nonneg ε)
      have h4 : 0 ≤ ε ^ 2 * Real.log n := mul_nonneg (sq_nonneg ε) (by linarith)
      rw [one_pow, mul_one]
      linarith)
  obtain ⟨L, -, hL⟩ := exists_section_closedBall_of_linearMap hK hKc.isClosed h0
    (t := 1 + ε) (by linarith) (S := J.toLinearMap ∘ₗ S) (hJ.comp hS) ha (fun x => by
      have h1 := h x
      rw [gauge_preimage_apply] at h1
      exact h1) (k := k) (by rw [finrank_euclideanSpace_fin]; omega)
  exact ⟨L, hL⟩

end Sections

end TopComb
