module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TopComb.MassAssignments.PolynomialPartitions

/-!
# Polynomial partitioning on spheres and in Euclidean space

Let `μ₁, …, μ_j` be probability measures on the unit sphere of `ℝ^n`. For every degree `d ≥ 1` there
is a nonzero homogeneous polynomial of degree `d` in `n` variables such that every connected
component of the complement of its zero set in the sphere has measure less than `C_n j / d^(n-1)`
for each of the measures, with a constant `C_n` that depends only on `n`
(`TopComb.MassAssignments.exists_mvPolynomial_component_lt`).

* `TopComb.MassAssignments.componentConst n`: the constant
  `C_n = 2 (2 (n - 1) / (2^(1/(n-1)) - 1))^(n-1)`, which is read as `C_1 = 2` for `n = 1`;
* `TopComb.MassAssignments.exists_homPoly_component_lt`: the same for the unit sphere of a Euclidean
  space `V` of dimension `n`;
* `TopComb.MassAssignments.exists_mvPolynomial_component_lt_affine`: for `j` probability measures on
  `ℝ^m` there is a nonzero polynomial of degree at most `d` such that every connected component of
  the complement of its zero set has measure less than `C_{m+1} j / d^m`. This is a form of the
  polynomial partitioning theorem of L. Guth and N. H. Katz for several measures.

The polynomial is a product of homogeneous polynomials `p₁, …, p_k` for which each of the `2^k` sets
`{ε_r p_r > 0 for all r}` has measure at most `2^(-k)`, and of a power of a variable. On a connected
subset of the complement of the zero set of the product the signs of the `p_r` are constant. All
statements are for preconnected subsets of the complement, in particular for its components.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Corollary 9.4.
* P. V. M. Blagojević, A. S. Dimitrijević Blagojević, G. M. Ziegler, *Polynomial partitioning for
  several sets of varieties*, J. Fixed Point Theory Appl. 19 (2017), 1653–1660.
* L. Guth, N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math. 181
  (2015), 155–190.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module Function

namespace TopComb.MassAssignments

/-! ### Degrees -/

/-- The number `s ^ i` is at most the number of subsets of size `i` of a set of size `i * s`. -/
theorem pow_le_choose_mul (s i : ℕ) : s ^ i ≤ (i * s).choose i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, Nat.add_choose_eq, pow_succ]
    refine (Nat.mul_le_mul_right s ih).trans ?_
    have h := Finset.single_le_sum (f := fun ij : ℕ × ℕ => (i * s).choose ij.1 * s.choose ij.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_antidiagonal.2 (rfl : (i, 1).1 + (i, 1).2 = i + 1))
    simpa using h

/-- **The constant in the bound for the components**: `2 (2 (n - 1) / (2^(1/(n-1)) - 1))^(n-1)`. The
value for `n = 1` is `2`. -/
def componentConst (n : ℕ) : ℝ :=
  2 * (2 * ((n : ℝ) - 1) / ((2 : ℝ) ^ (1 / ((n : ℝ) - 1)) - 1)) ^ (n - 1)

theorem componentConst_one : componentConst 1 = 2 := by simp [componentConst]

/-- The value for the circle is `4`. -/
theorem componentConst_two : componentConst 2 = 4 := by
  norm_num [componentConst]

/-- The choice of the degrees: numbers `r₀, r₁, …` with `r_i^m > 2^i j`, and a number `k` of factors
such that the total degree `m (r₀ + ⋯ + r_{k-1})` is at most `d` and `d^m < C_{m+1} 2^k j`. -/
theorem exists_degrees {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : 0 < j) (d : ℕ) :
    ∃ (k : ℕ) (r : ℕ → ℕ), (∀ i, 2 ^ i * j < r i ^ m) ∧ ∑ i ∈ Finset.range k, m * r i ≤ d ∧
      (d : ℝ) ^ m < componentConst (m + 1) * 2 ^ k * j := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
  let q : ℝ := (2 : ℝ) ^ (1 / (m : ℝ))
  let a : ℝ := (j : ℝ) ^ (1 / (m : ℝ))
  have hq : q ^ m = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hm', Real.rpow_one]
  have ha : a ^ m = j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg j), one_div_mul_cancel hm',
      Real.rpow_one]
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
  have ha1 : 1 ≤ a := Real.one_le_rpow hj1 (by positivity)
  let c : ℝ := 2 * m / (q - 1)
  have hc : 0 < c := div_pos (by positivity) (sub_pos.2 hq1)
  have hC : componentConst (m + 1) = 2 * c ^ m := by
    simp [componentConst, c, q]
  let r (i : ℕ) : ℕ := ⌊a * q ^ i⌋₊ + 1
  let D (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, m * r i
  have hr (i : ℕ) : 2 ^ i * j < r i ^ m := by
    have h1 : a * q ^ i < (r i : ℕ) := by
      simpa [r] using Nat.lt_floor_add_one (a * q ^ i)
    have h2 := pow_lt_pow_left₀ h1 (by positivity) hm.ne'
    rw [mul_pow, ha, ← pow_mul, mul_comm i, pow_mul, hq] at h2
    rw [mul_comm]
    exact_mod_cast h2
  have hD (k : ℕ) : (D k : ℝ) ^ m < c ^ m * 2 ^ k * j := by
    have h1 : (D k : ℝ) ≤ 2 * m * a * ∑ i ∈ Finset.range k, q ^ i := by
      simp only [D, Nat.cast_sum, Nat.cast_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : (1 : ℝ) ≤ a * q ^ i := one_le_mul_of_one_le_of_one_le ha1 (one_le_pow₀ hq1.le)
      have h3 : (r i : ℝ) ≤ 2 * (a * q ^ i) := by
        have := Nat.floor_le (zero_le_one.trans h2)
        simp only [r, Nat.cast_add, Nat.cast_one]
        linarith
      calc (m : ℝ) * r i ≤ m * (2 * (a * q ^ i)) := mul_le_mul_of_nonneg_left h3 hm0.le
        _ = 2 * m * a * q ^ i := by ring
    have h2 : (D k : ℝ) < c * a * q ^ k := by
      refine h1.trans_lt ?_
      rw [geom_sum_eq hq1.ne']
      have h3 : 2 * (m : ℝ) * a * ((q ^ k - 1) / (q - 1)) = c * a * (q ^ k - 1) := by
        simp only [c]
        ring
      rw [h3]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h3 := pow_lt_pow_left₀ h2 (Nat.cast_nonneg _) hm.ne'
    rw [mul_pow, mul_pow, ha, ← pow_mul, mul_comm k, pow_mul, hq] at h3
    linarith
  have hDk (k : ℕ) : k ≤ D k := by
    have h1 := Finset.card_nsmul_le_sum (Finset.range k) (fun i => m * r i) 1
      fun i _ => Nat.mul_pos hm (Nat.succ_pos _)
    simpa using h1
  have hex : ∃ k, d < D (k + 1) := ⟨d, (Nat.lt_succ_self d).trans_le (hDk _)⟩
  classical
  refine ⟨Nat.find hex, r, hr, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]
      simp
    · have h1 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel h] at h1
      exact not_lt.1 h1
  · have h1 := hD (Nat.find hex + 1)
    have h2 : (d : ℝ) ^ m ≤ (D (Nat.find hex + 1) : ℝ) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) (Nat.cast_le.2 (Nat.find_spec hex).le) m
    refine h2.trans_lt (h1.trans_eq ?_)
    rw [hC]
    ring

/-- A continuous function without zeros on a preconnected set has constant sign. -/
theorem exists_sign_of_isPreconnected {Z : Type*} [TopologicalSpace Z] {O : Set Z}
    (hO : IsPreconnected O) {f : Z → ℝ} (hf : Continuous f) (h0 : ∀ z ∈ O, f z ≠ 0) :
    ∃ ε : ℤˣ, ∀ z ∈ O, 0 < ((ε : ℤ) : ℝ) * f z := by
  have hI := (hO.image f hf.continuousOn).ordConnected
  by_cases h : ∃ z ∈ O, f z < 0
  · obtain ⟨z, hz, hz0⟩ := h
    refine ⟨-1, fun w hw => ?_⟩
    have h1 : f w < 0 := by
      by_contra! h2
      obtain ⟨y, hy, hy0⟩ := hI.out (mem_image_of_mem f hz) (mem_image_of_mem f hw) ⟨hz0.le, h2⟩
      exact h0 y hy hy0
    simpa using h1
  · push Not at h
    exact ⟨1, fun w hw => by simpa using lt_of_le_of_ne (h w hw) (h0 w hw).symm⟩

/-! ### The components of the complement of a zero set -/

/-- **Polynomial partitioning on the sphere.** Let `n ≥ 1` and `d ≥ 1`, and let `μ₁, …, μ_j` be
probability measures on the unit sphere of `ℝ^n`. Then there is a nonzero homogeneous polynomial of
degree `d` in `n` variables such that every preconnected subset of the complement of its zero set in
the sphere, in particular every connected component of this complement, has measure less than
`C_n j / d^(n-1)` for each of the measures. Here
`C_n = 2 (2 (n - 1) / (2^(1/(n-1)) - 1))^(n-1)` for `n ≥ 2`, and `C_1 = 2`.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Corollary 9.4. -/
theorem exists_mvPolynomial_component_lt {n d j : ℕ} (hn : 0 < n) (hd : 0 < d)
    (μ : Fin j → Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.IsHomogeneous d ∧
      ∀ O : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), IsPreconnected O →
        (∀ z ∈ O, MvPolynomial.eval (z : EuclideanSpace ℝ (Fin n)) p ≠ 0) →
        ∀ i, (μ i).real O < componentConst n * j / d ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨MvPolynomial.X 0 ^ d, pow_ne_zero _ (MvPolynomial.X_ne_zero 0),
      MvPolynomial.isHomogeneous_X_pow 0 d, fun _ _ _ i => i.elim0⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨MvPolynomial.X 0 ^ d, pow_ne_zero _ (MvPolynomial.X_ne_zero 0),
      MvPolynomial.isHomogeneous_X_pow 0 d, fun O _ _ i => ?_⟩
    have h1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
    have h2 : (μ i).real O ≤ 1 := measureReal_le_one
    have h3 : componentConst (0 + 1) * (j : ℝ) / (d : ℝ) ^ 0 = 2 * j := by
      rw [zero_add, componentConst_one, pow_zero, div_one]
    rw [h3]
    linarith
  obtain ⟨k, r, hr, hrd, hdk⟩ := exists_degrees hm hj d
  have hE : EulerPowNotMem (fun i : Fin k => (m + 1 + m * r i - 1).choose (m * r i)) j := by
    refine eulerPowNotMem_of_two_pow_mul_lt fun i => (hr i).trans_le ?_
    refine (Nat.pow_le_pow_left (Nat.le_succ (r i)) m).trans ((pow_le_choose_mul _ m).trans ?_)
    rw [show m + 1 + m * r i - 1 = m * r i + m by omega, Nat.mul_succ]
    exact (Nat.choose_symm_add).ge
  obtain ⟨p, hp, hμ⟩ := exists_mvPolynomial_measure_le hE μ
  let D := ∑ i : Fin k, m * r i
  have hD : D ≤ d := by
    rw [Finset.sum_range] at hrd
    exact hrd
  refine ⟨(∏ i, p i) * MvPolynomial.X 0 ^ (d - D), mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun i _ => (hp i).1) (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)), ?_,
    fun O hO hO0 i => ?_⟩
  · have h1 := (MvPolynomial.IsHomogeneous.prod Finset.univ p _ fun i _ => (hp i).2).mul
      (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin (m + 1)) (d - D))
    rwa [show ∑ i : Fin k, m * r i + (d - D) = d from Nat.add_sub_cancel' hD] at h1
  · have hsign (l : Fin k) := exists_sign_of_isPreconnected hO
      (f := fun z => MvPolynomial.eval (z : EuclideanSpace ℝ (Fin (m + 1))) (p l))
      ((MvPolynomial.continuous_eval (p l)).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)) fun z hz h => hO0 z hz (by
          rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ l) h, zero_mul])
    choose ε hε using hsign
    have h1 : μ i O ≤ 1 / 2 ^ k := by
      have h2 := hμ i ε
      rw [measure_univ] at h2
      exact (measure_mono (show O ⊆ {z | _} from fun z hz l => hε l z hz)).trans h2
    have h2 : (μ i).real O ≤ 1 / 2 ^ k := by
      refine (ENNReal.toReal_mono (by simp) h1).trans_eq ?_
      simp
    refine h2.trans_lt ?_
    have hd' : (0 : ℝ) < (d : ℝ) ^ m := pow_pos (Nat.cast_pos.2 hd) m
    rw [div_lt_div_iff₀ (by positivity) hd', one_mul]
    linarith

/-- **Polynomial partitioning on the unit sphere of a Euclidean space.** Let `V` be a Euclidean
space of dimension `n ≥ 1`, let `d ≥ 1`, and let `μ₁, …, μ_j` be probability measures on the unit
sphere of `V`. Then there is a nonzero homogeneous polynomial function of degree `d` on `V` such
that every preconnected subset of the complement of its zero set in the sphere, in particular every
connected component of this complement, has measure less than `C_n j / d^(n-1)` for each of the
measures.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Corollary 9.4. -/
theorem exists_homPoly_component_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {d j : ℕ} (hn : 0 < finrank ℝ V)
    (hd : 0 < d) (μ : Fin j → Measure (Metric.sphere (0 : V) 1))
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ v ∈ homPoly V d, v ≠ 0 ∧ ∀ O : Set (Metric.sphere (0 : V) 1), IsPreconnected O →
      (∀ z ∈ O, v z ≠ 0) →
        ∀ i, (μ i).real O < componentConst (finrank ℝ V) * j / d ^ (finrank ℝ V - 1) := by
  let b := stdOrthonormalBasis ℝ V
  let e := b.repr
  have he : Continuous (sphereMap e) :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hμ (i : Fin j) : IsProbabilityMeasure ((μ i).map (sphereMap e)) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  obtain ⟨p, h0, hp, h⟩ := exists_mvPolynomial_component_lt hn hd fun i => (μ i).map (sphereMap e)
  refine ⟨fun x => MvPolynomial.eval (e x) p, eval_repr_mem_homPoly b.toBasis hp, fun hv => h0 ?_,
    fun O hO hO0 i => ?_⟩
  · refine MvPolynomial.funext fun x => ?_
    have h1 := congrFun hv (e.symm (WithLp.toLp 2 x))
    simpa using h1
  · refine lt_of_le_of_lt ?_ (h (sphereMap e '' O) (hO.image _ he.continuousOn) ?_ i)
    · refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      exact (measure_mono (subset_preimage_image _ _)).trans
        (Measure.le_map_apply he.aemeasurable _)
    · rintro _ ⟨z, hz, rfl⟩
      exact hO0 z hz

/-! ### Affine space -/

section Affine

variable {m : ℕ}

/-- The point `(1, x)` of `ℝ^(m+1)`. -/
def liftOne (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 x.ofLp)

theorem continuous_liftOne : Continuous (liftOne (m := m)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_const
  · simp only [Fin.cons_succ]
    fun_prop

theorem liftOne_ne_zero (x : EuclideanSpace ℝ (Fin m)) : liftOne x ≠ 0 := fun h =>
  one_ne_zero (α := ℝ) (congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v 0) h)

/-- The central projection of `ℝ^m`, as an affine hyperplane of `ℝ^(m+1)`, to the unit sphere. -/
def centralProj (x : EuclideanSpace ℝ (Fin m)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨‖liftOne x‖⁻¹ • liftOne x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (liftOne_ne_zero x))]⟩

theorem continuous_centralProj : Continuous (centralProj (m := m)) :=
  ((continuous_liftOne.norm.inv₀ fun x => norm_ne_zero_iff.2 (liftOne_ne_zero x)).smul
    continuous_liftOne).subtype_mk _

/-- The polynomial `p(1, X₁, …, X_m)`. -/
def dehomogenize (p : MvPolynomial (Fin (m + 1)) ℝ) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.aeval (Fin.cons 1 MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin m) ℝ) p

theorem eval_dehomogenize (p : MvPolynomial (Fin (m + 1)) ℝ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (dehomogenize p) =
      MvPolynomial.eval (Fin.cons 1 x : Fin (m + 1) → ℝ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dehomogenize]
  | add p q hp hq =>
    rw [dehomogenize, map_add, map_add, map_add, ← hp, ← hq]
    rfl
  | mul_X p i hp =>
    rw [dehomogenize, map_mul, map_mul, map_mul, ← hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    refine congrArg _ (Fin.cases ?_ (fun i => ?_) i) <;> simp

theorem totalDegree_dehomogenize_le {p : MvPolynomial (Fin (m + 1)) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) : (dehomogenize p).totalDegree ≤ d := by
  rw [dehomogenize, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine MvPolynomial.totalDegree_finsetSum_le fun α hα => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have h1 : ∑ i, α i = d :=
    (Finsupp.degree_eq_sum α).symm.trans (hp.degree_eq_sum_deg_support hα).symm
  rw [← h1]
  refine Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
  refine mul_le_of_le_one_right (Nat.zero_le _) ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- A polynomial that is not zero has a nonzero restriction to the hyperplane `x₀ = 1` if it is
homogeneous. -/
theorem dehomogenize_ne_zero {p : MvPolynomial (Fin (m + 1)) ℝ} {d : ℕ} (hp : p.IsHomogeneous d)
    (h0 : p ≠ 0) : dehomogenize p ≠ 0 := by
  intro h
  refine mul_ne_zero h0 (MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin (m + 1)))
    (MvPolynomial.funext fun y => ?_)
  rw [map_mul, MvPolynomial.eval_X, map_zero]
  by_cases hy : y 0 = 0
  · rw [hy, mul_zero]
  · have h1 : y = y 0 • (Fin.cons 1 fun i => (y 0)⁻¹ * y i.succ : Fin (m + 1) → ℝ) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [hy]
    have h2 : MvPolynomial.eval y p = 0 := by
      rw [h1, hp.eval_smul, ← eval_dehomogenize, h, map_zero, mul_zero]
    rw [h2, zero_mul]

/-- **Polynomial partitioning for several measures on `ℝ^m`.** Let `d ≥ 1`, and let `μ₁, …, μ_j` be
probability measures on `ℝ^m`. Then there is a nonzero polynomial of degree at most `d` such that
every preconnected subset of the complement of its zero set, in particular every connected component
of this complement, has measure less than `C_{m+1} j / d^m` for each of the measures. This is the
statement for the unit sphere of `ℝ^(m+1)`, transferred by the central projection. For one measure
see L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math.
181 (2015), 155–190.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Corollary 9.4, for the unit sphere. -/
theorem exists_mvPolynomial_component_lt_affine {d j : ℕ} (hd : 0 < d)
    (μ : Fin j → Measure (EuclideanSpace ℝ (Fin m))) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ p : MvPolynomial (Fin m) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
      ∀ O : Set (EuclideanSpace ℝ (Fin m)), IsPreconnected O →
        (∀ x ∈ O, MvPolynomial.eval x p ≠ 0) →
        ∀ i, (μ i).real O < componentConst (m + 1) * j / d ^ m := by
  have hc := continuous_centralProj (m := m)
  have hμ (i : Fin j) : IsProbabilityMeasure ((μ i).map centralProj) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  obtain ⟨p, h0, hp, h⟩ :=
    exists_mvPolynomial_component_lt (Nat.succ_pos m) hd fun i => (μ i).map centralProj
  refine ⟨dehomogenize p, dehomogenize_ne_zero hp h0, totalDegree_dehomogenize_le hp,
    fun O hO hO0 i => ?_⟩
  refine lt_of_le_of_lt ?_ (h (centralProj '' O) (hO.image _ hc.continuousOn) ?_ i)
  · refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    exact (measure_mono (subset_preimage_image _ _)).trans (Measure.le_map_apply hc.aemeasurable _)
  · rintro _ ⟨x, hx, rfl⟩ h1
    refine hO0 x hx ?_
    rw [eval_dehomogenize]
    change MvPolynomial.eval (‖liftOne x‖⁻¹ • (Fin.cons 1 x.ofLp : Fin (m + 1) → ℝ)) p = 0 at h1
    rw [hp.eval_smul] at h1
    exact (mul_eq_zero.1 h1).resolve_left
      (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 (liftOne_ne_zero x))))

end Affine

end TopComb.MassAssignments
