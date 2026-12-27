module

public import TopComb.MetricEmbeddings.Distortion
public import TopComb.Probability.SquaredSubGaussianTails
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Data.Sym.Card

/-!
# Random linear maps with independent rows

Vectors `b_1, …, b_k` of a Euclidean space `E` define the linear map
`x ↦ (⟪b_1, x⟫, …, ⟪b_k, x⟫)` from `E` to `ℝ^k`. Let the vectors be random and independent, and
suppose that for every unit vector `u` the variables `⟪b_i, u⟫` have variance `1` and a moment
generating function at most that of a standard normal variable. Then the length of the image of a
fixed vector `x` is close to `√k ‖x‖` with probability exponentially close to `1`, and so all
distances between `n` points are preserved up to the factor `1 + ε` if `k` is at least a constant
times `ε⁻² log n`.

## Main definitions

* `rowMap b`: the linear map with the rows `b_i`.
* `HasNormalizedRows P b`: the condition on the random vectors.

## Main results

* `measureReal_not_forall_dist_le`: the union bound over the pairs of points.
* `HasNormalizedRows.measureReal_not_le`: the length of the image of a unit vector.
* `HasNormalizedRows.measureReal_not_isDEmbeddingOf_le`: for `n` points and `0 < ε ≤ 1` the map
  `rowMap b` is a `(1 + ε)`-embedding with the exception of an event of probability at most
  `n² exp (-99 ε² k / 2000)`.
* `HasNormalizedRows.exists_isDEmbeddingOf`: the existence of an embedding, with the constants
  before simplification.

## References

* W. B. Johnson, J. Lindenstrauss, *Extensions of Lipschitz mappings into a Hilbert space*,
  Contemp. Math. 26 (1984), 189–206.
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace TopComb.MetricEmbeddings

variable {V ι Ω E F : Type*} [Fintype V] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Multiplication with a constant -/

omit [Fintype V] in
/-- Multiplication of the target with a nonzero constant does not change the property of being a
`D`-embedding. -/
theorem IsDEmbeddingOf.const_smul [SeminormedAddCommGroup F] [NormedSpace ℝ F] {D : ℝ}
    {ρ : V → V → ℝ} {f : V → F} (h : IsDEmbeddingOf D ρ f) {c : ℝ} (hc : c ≠ 0) :
    IsDEmbeddingOf D ρ fun v => c • f v := by
  obtain ⟨h1, r, hr, h⟩ := h
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine ⟨h1, ‖c‖ * r, by positivity, fun u v => ?_⟩
  rw [dist_smul₀]
  constructor
  · calc ‖c‖ * r * ρ u v = ‖c‖ * (r * ρ u v) := by ring
      _ ≤ _ := by gcongr; exact (h u v).1
  · calc ‖c‖ * dist (f u) (f v) ≤ ‖c‖ * (D * r * ρ u v) := by gcongr; exact (h u v).2
      _ = _ := by ring

/-! ### The union bound -/

section Union

variable [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [SeminormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The union bound.** Let `T` be a random linear map such that for every unit vector `u` the
inequalities `a ≤ ‖T u‖ ≤ b` hold with the exception of an event of probability at most `β`. Then
for `n` points all distances change by factors between `a` and `b` with the exception of an event of
probability at most `n (n - 1) / 2 · β`. -/
theorem measureReal_not_forall_dist_le {T : Ω → E →ₗ[ℝ] F} {a b β : ℝ} (hβ : 0 ≤ β)
    (hT : ∀ u : E, ‖u‖ = 1 → P.real {ω | ¬(a ≤ ‖T ω u‖ ∧ ‖T ω u‖ ≤ b)} ≤ β) (f : V → E) :
    P.real {ω | ¬∀ u v, a * dist (f u) (f v) ≤ dist (T ω (f u)) (T ω (f v)) ∧
      dist (T ω (f u)) (T ω (f v)) ≤ b * dist (f u) (f v)} ≤ (Fintype.card V).choose 2 * β := by
  classical
  let B : V → V → Set Ω := fun u v => {ω | ¬(a * dist (f u) (f v) ≤ dist (T ω (f u)) (T ω (f v)) ∧
      dist (T ω (f u)) (T ω (f v)) ≤ b * dist (f u) (f v))}
  have hB : ∀ u v, P.real (B u v) ≤ β := fun u v => by
    by_cases h : f u = f v
    · simpa [B, h] using hβ
    have hx : 0 < ‖f u - f v‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    refine (measureReal_mono fun ω hω => ?_).trans
      (hT (‖f u - f v‖⁻¹ • (f u - f v)) (by rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hx.ne']))
    refine fun h' => hω ?_
    rw [map_smul, norm_smul, norm_inv, norm_norm, map_sub, inv_mul_eq_div, le_div_iff₀ hx,
      div_le_iff₀ hx] at h'
    simpa only [dist_eq_norm] using h'
  have hsymm : ∀ u v, B u v = B v u := fun u v => by
    simp only [B, dist_comm (f u), dist_comm (T _ (f u))]
  let B' : Sym2 V → Set Ω := Sym2.lift ⟨B, hsymm⟩
  have hsub : {ω | ¬∀ u v, a * dist (f u) (f v) ≤ dist (T ω (f u)) (T ω (f v)) ∧
      dist (T ω (f u)) (T ω (f v)) ≤ b * dist (f u) (f v)} ⊆
        ⋃ s ∈ (Finset.univ : Finset {s : Sym2 V // ¬s.IsDiag}), B' s := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨u, v, huv⟩ := hω
    have hne : ¬(s(u, v)).IsDiag := fun h => huv (by
      rw [Sym2.mk_isDiag_iff.1 h]
      simp)
    exact Set.mem_iUnion₂.2 ⟨⟨s(u, v), hne⟩, Finset.mem_univ _, huv⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ β fun s _ => ?_).trans (le_of_eq ?_)
  · obtain ⟨s, hs⟩ := s
    induction s with | _ u v
    exact hB u v
  · rw [Finset.card_univ, Sym2.card_subtype_not_diag, nsmul_eq_mul]

end Union

/-! ### Rows -/

/-- The linear map `x ↦ (⟪b i, x⟫)_i` with the rows `b i`. -/
noncomputable def rowMap (b : ι → E) : E →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => innerSL ℝ (b i)

omit [Fintype ι] in
@[simp]
theorem rowMap_apply (b : ι → E) (x : E) (i : ι) : rowMap b x i = ⟪b i, x⟫ := rfl

theorem norm_sq_rowMap (b : ι → E) (x : E) : ‖rowMap b x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

omit [Fintype ι] in
theorem rowMap_smul (c : ℝ) (b : ι → E) (x : E) :
    rowMap (fun i => c • b i) x = c • rowMap b x := by
  ext i
  simp [real_inner_smul_left]

variable [MeasurableSpace Ω]

/-- The random vectors `b i` are **normalized independent rows** if for every unit vector `u` the
variables `⟪b i, u⟫` are independent, have second moment `1`, and satisfy
`E exp (t ⟪b i, u⟫) ≤ exp (t² / 2)` for all `t`. -/
structure HasNormalizedRows (P : Measure Ω) (b : ι → Ω → E) : Prop where
  iIndepFun (u : E) (hu : ‖u‖ = 1) : iIndepFun (fun i ω => ⟪b i ω, u⟫) P
  hasSubgaussianMGF (u : E) (hu : ‖u‖ = 1) (i : ι) :
    HasSubgaussianMGF (fun ω => ⟪b i ω, u⟫) 1 P
  integral_sq (u : E) (hu : ‖u‖ = 1) (i : ι) : ∫ ω, ⟪b i ω, u⟫ ^ 2 ∂P = 1

namespace HasNormalizedRows

variable {P : Measure Ω} {b : ι → Ω → E}

/-- **The length of the image of a unit vector.** For normalized independent rows and `0 ≤ δ ≤ 1`
the length of the image of a unit vector is between `√((1 - δ) k)` and `√((1 + δ) k)` with the
exception of an event of probability at most `2 exp (-k (δ² / 4 - 3 δ³ / 16))`. -/
theorem measureReal_not_le (hb : HasNormalizedRows P b) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {u : E}
    (hu : ‖u‖ = 1) :
    P.real {ω | ¬(√((1 - δ) * Fintype.card ι) ≤ ‖rowMap (b · ω) u‖ ∧
      ‖rowMap (b · ω) u‖ ≤ √((1 + δ) * Fintype.card ι))} ≤
        2 * exp (-(Fintype.card ι * (δ ^ 2 / 4 - 3 * δ ^ 3 / 16))) := by
  have h := measureReal_sum_sq_notMem_Icc_le (hb.iIndepFun u hu) (hb.hasSubgaussianMGF u hu)
    (hb.integral_sq u hu) h0 h1
  refine le_of_eq_of_le (congrArg _ (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  rw [← norm_sq_rowMap, Real.sqrt_le_left (norm_nonneg _),
    Real.le_sqrt (norm_nonneg _) (by positivity)]

/-- For `n` points and `0 ≤ δ < 1` the random map with normalized independent rows is an embedding
of distortion at most `√((1 + δ) / (1 - δ))` with the exception of an event of probability at most
`n² exp (-k (δ² / 4 - 3 δ³ / 16))`. -/
theorem measureReal_not_isDEmbeddingOf_sqrt_le [IsProbabilityMeasure P]
    (hb : HasNormalizedRows P b) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (f : V → E) :
    P.real {ω | ¬IsDEmbeddingOf √((1 + δ) / (1 - δ)) (fun u v => dist (f u) (f v))
      fun v => rowMap (b · ω) (f v)} ≤
        Fintype.card V ^ 2 * exp (-(Fintype.card ι * (δ ^ 2 / 4 - 3 * δ ^ 3 / 16))) := by
  have h3 : 0 < 1 - δ := by linarith
  have hD : 1 ≤ √((1 + δ) / (1 - δ)) := by
    rw [Real.one_le_sqrt, one_le_div h3]
    linarith
  rcases isEmpty_or_nonempty V with hV | hV
  · have : ∀ ω, IsDEmbeddingOf √((1 + δ) / (1 - δ)) (fun u v => dist (f u) (f v))
        fun v => rowMap (b · ω) (f v) := fun ω => ⟨hD, 1, one_pos, fun u => isEmptyElim u⟩
    simp [this]
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine measureReal_le_one.trans ?_
    have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, neg_zero, exp_zero, mul_one]
    nlinarith
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ha : 0 < √((1 - δ) * Fintype.card ι) := Real.sqrt_pos.2 (by positivity)
  have h := measureReal_not_forall_dist_le (P := P) (F := EuclideanSpace ℝ ι)
    (T := fun ω => (rowMap (b · ω) : E →ₗ[ℝ] EuclideanSpace ℝ ι))
    (by positivity) (fun u hu => hb.measureReal_not_le h0 h1.le hu) f
  refine (measureReal_mono fun ω hω => ?_).trans (h.trans ?_)
  · refine fun h' => hω ?_
    have h4 := IsDEmbeddingOf.of_bounds ha (Real.sqrt_le_sqrt (by gcongr; linarith)) h'
    rwa [← Real.sqrt_div (by positivity), mul_div_mul_right _ _ hk.ne'] at h4
  · have h5 : ((Fintype.card V).choose 2 : ℝ) * 2 ≤ Fintype.card V ^ 2 := by
      have := Nat.choose_two_right (Fintype.card V)
      have h6 : (Fintype.card V).choose 2 * 2 ≤ Fintype.card V ^ 2 := by
        rw [this]
        refine (Nat.div_mul_le_self _ _).trans ?_
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast h6
    calc _ = ((Fintype.card V).choose 2 : ℝ) * 2 *
          exp (-(Fintype.card ι * (δ ^ 2 / 4 - 3 * δ ^ 3 / 16))) := by ring
      _ ≤ _ := by gcongr

end HasNormalizedRows

/-- The distortion `1 + ε` in terms of the deviation `δ` of the squared lengths. -/
theorem sqrt_div_le_one_add {ε δ : ℝ} (hε : 0 ≤ ε) (h1 : δ < 1)
    (h : δ * (2 + 2 * ε + ε ^ 2) ≤ 2 * ε + ε ^ 2) : √((1 + δ) / (1 - δ)) ≤ 1 + ε := by
  rw [Real.sqrt_le_left (by linarith), div_le_iff₀ (by linarith)]
  linarith

namespace HasNormalizedRows

variable {P : Measure Ω} {b : ι → Ω → E}

/-- **Random maps preserve distances.** For `n` points and `0 < ε ≤ 1` the random map to `ℝ^k` with
normalized independent rows is a `(1 + ε)`-embedding with the exception of an event of probability
at most `n² exp (-99 ε² k / 2000)`. -/
theorem measureReal_not_isDEmbeddingOf_le [IsProbabilityMeasure P] (hb : HasNormalizedRows P b)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (f : V → E) :
    P.real {ω | ¬IsDEmbeddingOf (1 + ε) (fun u v => dist (f u) (f v))
      fun v => rowMap (b · ω) (f v)} ≤
        Fintype.card V ^ 2 * exp (-(99 / 2000 * ε ^ 2 * Fintype.card ι)) := by
  have h2 : 3 / 5 * ε < 1 := by linarith
  refine (measureReal_mono fun ω hω => ?_).trans
    ((hb.measureReal_not_isDEmbeddingOf_sqrt_le (δ := 3 / 5 * ε) (by positivity) h2 f).trans ?_)
  · exact fun h => hω (h.mono (sqrt_div_le_one_add h0.le h2 (by
      nlinarith [mul_nonneg h0.le (by linarith : 0 ≤ 1 - ε)])) fun _ _ => dist_nonneg)
  · have h3 : 99 / 2000 * ε ^ 2 ≤ (3 / 5 * ε) ^ 2 / 4 - 3 * (3 / 5 * ε) ^ 3 / 16 := by
      nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ 1 - ε)]
    rw [mul_comm _ (Fintype.card ι : ℝ)]
    gcongr

/-- **Existence.** If `2 log n < k (δ² / 4 - 3 δ³ / 16)` with `0 ≤ δ < 1`, then some value of the
random map with normalized independent rows embeds the `n` given points with distortion at most
`√((1 + δ) / (1 - δ))`. -/
theorem exists_isDEmbeddingOf [IsProbabilityMeasure P] (hb : HasNormalizedRows P b) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (f : V → E)
    (hk : 2 * log (Fintype.card V) < Fintype.card ι * (δ ^ 2 / 4 - 3 * δ ^ 3 / 16)) :
    ∃ ω, IsDEmbeddingOf √((1 + δ) / (1 - δ)) (fun u v => dist (f u) (f v))
      fun v => rowMap (b · ω) (f v) := by
  by_contra! h
  have h2 := hb.measureReal_not_isDEmbeddingOf_sqrt_le h0 h1 f
  simp only [h, not_false_eq_true, Set.ofPred_true, probReal_univ] at h2
  refine h2.not_gt ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · simp [hn]
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  calc (Fintype.card V : ℝ) ^ 2 * exp (-(Fintype.card ι * (δ ^ 2 / 4 - 3 * δ ^ 3 / 16))) <
        Fintype.card V ^ 2 * exp (-(2 * log (Fintype.card V))) := by gcongr
    _ = 1 := by
        have h3 : exp (2 * log (Fintype.card V)) = (Fintype.card V : ℝ) ^ 2 := by
          rw [two_mul, exp_add, exp_log hn', sq]
        rw [exp_neg, h3, mul_inv_cancel₀ (by positivity)]

end HasNormalizedRows

end TopComb.MetricEmbeddings
