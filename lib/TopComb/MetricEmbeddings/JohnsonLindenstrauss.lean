module

public import TopComb.MetricEmbeddings.RandomRows
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.SubGaussian
import TopComb.Gaussian.Marginal
import TopComb.Probability.SphereMarginals

/-!
# The Johnson–Lindenstrauss lemma

Every set of `n` points of a Euclidean space has an embedding with distortion at most `1 + ε` into a
Euclidean space of dimension `O(ε⁻² log n)`, and the embedding can be chosen linear. The embedding
is a random linear map with independent rows. Possible rows are Gaussian vectors, vectors with
independent entries `±1`, and uniformly distributed unit vectors.

## Main results

* `hasNormalizedRows_of_stdGaussian`, `hasNormalizedRows_of_entries`,
  `hasNormalizedRows_of_rademacher`, `hasNormalizedRows_of_uniformSphere`: the models of random
  rows.
* `measureReal_not_isDEmbeddingOf_uniformSphere_le`: the statement for rows that are unit vectors.
* `exists_continuousLinearMap_isDEmbeddingOf`: the lemma of Johnson and Lindenstrauss with the
  condition `41 log n ≤ ε² k` for the dimension `k`.
* `exists_continuousLinearMap_isDEmbeddingOf_of_lt`: the same with the condition
  `8 log n < (1 - 2 ε) ε² k`, which is better for small `ε`.

## References

* W. B. Johnson, J. Lindenstrauss, *Extensions of Lipschitz mappings into a Hilbert space*,
  Contemp. Math. 26 (1984), 189–206.
* P. Indyk, R. Motwani, *Approximate nearest neighbors: towards removing the curse of
  dimensionality*, Proc. 30th STOC (1998), 604–613.
* D. Achlioptas, *Database-friendly random projections: Johnson–Lindenstrauss with binary coins*,
  J. Comput. System Sci. 66 (2003), 671–687.
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Theorem 15.2.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Metric Module TauCeti.Probability
open scoped RealInnerProductSpace

namespace TopComb.MetricEmbeddings

variable {V ι κ Ω E : Type*} [Fintype V] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Models of random rows -/

section Models

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [Fintype ι] in
/-- Independent standard Gaussian vectors are normalized rows. -/
theorem hasNormalizedRows_of_stdGaussian {b : ι → Ω → E} (hind : iIndepFun b P)
    (hb : ∀ i, HasLaw (b i) (stdGaussian E) P) : HasNormalizedRows P b := by
  have hlaw : ∀ (u : E), ‖u‖ = 1 → ∀ i, HasLaw (fun ω => ⟪b i ω, u⟫) (gaussianReal 0 1) P :=
    fun u hu i => by
      have h : HasLaw (fun x : E => ⟪x, u⟫) (gaussianReal 0 1) (stdGaussian E) :=
        ⟨by fun_prop, by
          simp only [real_inner_comm u]
          exact Gaussian.stdGaussian_map_inner hu⟩
      exact h.comp (hb i)
  refine ⟨fun u _ => hind.comp (fun _ x => ⟪x, u⟫) fun _ => by fun_prop,
    fun u hu i => (hlaw u hu i).hasSubgaussianMGF, fun u hu i => ?_⟩
  have h1 := (hlaw u hu i).variance_eq
  rwa [variance_id_gaussianReal, variance_of_integral_eq_zero (hlaw u hu i).aemeasurable
    (by rw [(hlaw u hu i).integral_eq, integral_id_gaussianReal])] at h1

omit [Fintype ι] in
/-- Independent random unit vectors, multiplied by the square root of the dimension, are normalized
rows. -/
theorem hasNormalizedRows_of_uniformSphere [Nontrivial E] {θ : ι → Ω → sphere (0 : E) 1}
    (hind : iIndepFun θ P) (hθ : ∀ i, HasLaw (θ i) (uniformSphereMeasure E) P) :
    HasNormalizedRows P fun i ω => √(finrank ℝ E) • (θ i ω : E) := by
  have h1 : ∀ (u : E) i ω, ⟪√(finrank ℝ E) • (θ i ω : E), u⟫ =
      √(finrank ℝ E) * ⟪u, (θ i ω : E)⟫ := fun u i ω => by
    rw [real_inner_smul_left, real_inner_comm]
  refine ⟨fun u _ => ?_, fun u hu i => ?_, fun u hu i => ?_⟩ <;> simp only [h1]
  · exact hind.comp (fun _ x => √(finrank ℝ E) * ⟪u, (x : E)⟫) fun _ => by fun_prop
  · have h := hasSubgaussianMGF_sqrt_mul_inner_uniformSphereMeasure hu
    rw [← (hθ i).map_eq] at h
    exact HasSubgaussianMGF.of_map (Y := θ i) (X := fun x => √(finrank ℝ E) * ⟪u, (x : E)⟫)
      (hθ i).aemeasurable h
  · exact ((hθ i).integral_comp (f := fun x => (√(finrank ℝ E) * ⟪u, (x : E)⟫) ^ 2)
      (by fun_prop : Measurable _).aestronglyMeasurable).trans
        (integral_sq_sqrt_mul_inner_uniformSphereMeasure hu)

end Models

section Entries

variable [Fintype κ]

omit [Fintype ι] [Fintype κ] in
/-- The rows of a matrix with independent entries are independent. -/
private theorem iIndepFun_rows {X : ι × κ → Ω → ℝ}
    (hX : ∀ p, Measurable (X p)) (hind : iIndepFun X P) :
    iIndepFun (fun i ω j => X (i, j) ω) P := by
  have := hind.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  have h1 : (fun ω i j => X (i, j) ω) = MeasurableEquiv.curry ι κ ℝ ∘ fun ω p => X p ω := rfl
  have h2 : ∀ i, P.map (fun ω j => X (i, j) ω) = Measure.infinitePi fun j => P.map (X (i, j)) :=
    fun i => (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1
      (hind.precomp (Prod.mk_right_injective i))
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1 hind,
    Measure.infinitePi_map_curry fun i j => P.map (X (i, j))]
  simp only [h2]

omit [Fintype ι] in
/-- **Independent entries.** Let the entries `X (i, j)` of a random matrix be independent, with
second moment `1` and `E exp (t X (i, j)) ≤ exp (t² / 2)` for all `t`. Then the rows are
normalized. -/
theorem hasNormalizedRows_of_entries {X : ι × κ → Ω → ℝ} (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hsub : ∀ p, HasSubgaussianMGF (X p) 1 P)
    (h2 : ∀ p, ∫ ω, X p ω ^ 2 ∂P = 1) :
    HasNormalizedRows P fun i ω => WithLp.toLp 2 fun j => X (i, j) ω := by
  have := hind.isProbabilityMeasure
  have h1 : ∀ (u : EuclideanSpace ℝ κ) (i : ι) (ω : Ω),
      ⟪WithLp.toLp 2 fun j => X (i, j) ω, u⟫ = ∑ j, u j * X (i, j) ω := fun u i ω => by
    simp [PiLp.inner_apply]
  have hu1 : ∀ u : EuclideanSpace ℝ κ, ‖u‖ = 1 → ∑ j, u j ^ 2 = 1 := fun u hu => by
    simpa [hu] using (EuclideanSpace.real_norm_sq_eq u).symm
  have hrow : ∀ (u : EuclideanSpace ℝ κ) i, iIndepFun (fun j ω => u j * X (i, j) ω) P := fun u i =>
    (hind.precomp (Prod.mk_right_injective i)).comp (fun j x => u j * x) fun _ => by fun_prop
  have hs : ∀ u : EuclideanSpace ℝ κ, ‖u‖ = 1 → ∀ i,
      HasSubgaussianMGF (fun ω => ∑ j, u j * X (i, j) ω) 1 P := fun u hu i => by
    have h := HasSubgaussianMGF.sum_of_iIndepFun (hrow u i) (s := Finset.univ)
      fun j _ => (hsub (i, j)).const_mul (u j)
    convert h using 1
    refine NNReal.eq ?_
    rw [NNReal.coe_one, NNReal.coe_sum]
    exact (hu1 u hu).symm.trans (Finset.sum_congr rfl fun j _ => (mul_one _).symm)
  refine ⟨fun u _ => ?_, fun u hu i => ?_, fun u hu i => ?_⟩ <;> simp only [h1]
  · exact (iIndepFun_rows hX hind).comp (fun _ x => ∑ j, u j * x j) fun _ => by fun_prop
  · exact hs u hu i
  · have h3 : ∀ j, MemLp (fun ω => u j * X (i, j) ω) 2 P := fun j =>
      ((hsub (i, j)).memLp 2).const_mul (u j)
    have h4 := IndepFun.variance_sum (s := Finset.univ) (fun j _ => h3 j)
      fun j _ j' _ hjj' => (hrow u i).indepFun hjj'
    have h5 : ∀ j, Var[fun ω => u j * X (i, j) ω; P] = u j ^ 2 := fun j => by
      rw [variance_const_mul, variance_of_integral_eq_zero (hX _).aemeasurable
        (hsub (i, j)).integral_eq_zero, h2, mul_one]
    have h6 : (∑ j, fun ω => u j * X (i, j) ω) = fun ω => ∑ j, u j * X (i, j) ω := by
      ext ω
      simp
    rw [h6, variance_of_integral_eq_zero (hs u hu i).aemeasurable
      (hs u hu i).integral_eq_zero] at h4
    simpa only [h5, hu1 u hu] using h4

omit [Fintype ι] in
/-- **Independent signs.** The rows of a random matrix with independent entries `±1`, each sign with
probability `1 / 2`, are normalized. -/
theorem hasNormalizedRows_of_rademacher {X : ι × κ → Ω → ℝ}
    (hX : ∀ p, Measurable (X p)) (hind : iIndepFun X P)
    (hlaw : ∀ p, HasLaw (X p) rademacherMeasure P) :
    HasNormalizedRows P fun i ω => WithLp.toLp 2 fun j => X (i, j) ω := by
  refine hasNormalizedRows_of_entries hX hind (fun p => ?_) fun p => ?_
  · refine (HasSubgaussianMGF.id_map_iff (hX p).aemeasurable).1 ?_
    rw [(hlaw p).map_eq]
    refine ⟨integrable_exp_mul_id_rademacherMeasure, fun t => ?_⟩
    rw [mgf_id_rademacherMeasure, NNReal.coe_one, one_mul]
    exact cosh_le_exp_half_sq t
  · have h := (hlaw p).integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    refine h.trans ?_
    rw [integral_rademacherMeasure]
    norm_num

end Entries

/-! ### Rows that are unit vectors -/

/-- **Independent random unit vectors as rows.** Let `θ_1, …, θ_k` be independent uniformly
distributed unit vectors of a Euclidean space `E`, and let `0 < ε ≤ 1`. The map
`x ↦ (⟪θ_1, x⟫, …, ⟪θ_k, x⟫)` is a `(1 + ε)`-embedding of `n` given points with the exception of an
event of probability at most `n² exp (-99 ε² k / 2000)`. -/
theorem measureReal_not_isDEmbeddingOf_uniformSphere_le [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] [IsProbabilityMeasure P] {θ : ι → Ω → sphere (0 : E) 1}
    (hind : iIndepFun θ P) (hθ : ∀ i, HasLaw (θ i) (uniformSphereMeasure E) P)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (f : V → E) :
    P.real {ω | ¬IsDEmbeddingOf (1 + ε) (fun u v => dist (f u) (f v))
      fun v => rowMap (fun i => (θ i ω : E)) (f v)} ≤
        Fintype.card V ^ 2 * exp (-(99 / 2000 * ε ^ 2 * Fintype.card ι)) := by
  refine (measureReal_mono fun ω hω => ?_).trans
    ((hasNormalizedRows_of_uniformSphere hind hθ).measureReal_not_isDEmbeddingOf_le h0 h1 f)
  have hn : √(finrank ℝ E) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast finrank_pos (R := ℝ) (M := E))).ne'
  refine fun h => hω ?_
  convert h.const_smul (inv_ne_zero hn) using 2 with v
  rw [rowMap_smul, inv_smul_smul₀ hn]

/-! ### The Johnson–Lindenstrauss lemma -/

/-- The existence of an embedding in terms of the deviation `δ` of the squared lengths. -/
private theorem exists_continuousLinearMap_aux (f : V → E) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hk : 2 * log (Fintype.card V) < Fintype.card ι * (δ ^ 2 / 4 - 3 * δ ^ 3 / 16)) :
    ∃ T : E →L[ℝ] EuclideanSpace ℝ ι, IsDEmbeddingOf √((1 + δ) / (1 - δ))
      (fun u v => dist (f u) (f v)) fun v => T (f v) := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  let g : V → S := fun v => ⟨f v, Submodule.subset_span ⟨v, rfl⟩⟩
  let Q : Measure (ι → S) := Measure.pi fun _ => stdGaussian S
  have hrows : HasNormalizedRows Q fun (i : ι) ω => ω i :=
    hasNormalizedRows_of_stdGaussian (iIndepFun_pi (X := fun _ x => x) fun _ => by fun_prop)
      fun i => ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : ι => stdGaussian S) i).map_eq⟩
  obtain ⟨ω, hω⟩ := hrows.exists_isDEmbeddingOf h0 h1 g hk
  refine ⟨rowMap ω ∘L S.orthogonalProjectionOnto, ?_⟩
  convert hω using 2 with v
  exact congrArg (rowMap ω) (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (g v))

omit [MeasurableSpace Ω]

/-- **The Johnson–Lindenstrauss lemma.** Let `f` be a family of `n` points in a real inner product
space and let `0 < ε ≤ 1`. If `41 log n ≤ ε² k`, then there is a linear map `T` to the Euclidean
space of dimension `k` whose restriction to the points is a `(1 + ε)`-embedding.
(Johnson, Lindenstrauss 1984; J. Matoušek, *Lectures on Discrete Geometry*, Theorem 15.2.1.) -/
theorem exists_continuousLinearMap_isDEmbeddingOf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hk : 41 * log (Fintype.card V) ≤ ε ^ 2 * Fintype.card ι) :
    ∃ T : E →L[ℝ] EuclideanSpace ℝ ι, IsDEmbeddingOf (1 + ε)
      (fun u v => dist (f u) (f v)) fun v => T (f v) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, by linarith, 1, one_pos, fun u v => by simp [Subsingleton.elim u v]⟩
  have hlog : 0 < log (Fintype.card V) := Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  have h2 : 3 / 5 * ε < 1 := by linarith
  have h3 : 99 / 2000 * ε ^ 2 ≤ (3 / 5 * ε) ^ 2 / 4 - 3 * (3 / 5 * ε) ^ 3 / 16 := by
    nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ 1 - ε)]
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_aux (ι := ι) f (δ := 3 / 5 * ε)
    (by positivity) h2 (by
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith)
  exact ⟨T, hT.mono (sqrt_div_le_one_add h0.le h2 (by
    nlinarith [mul_nonneg h0.le (by linarith : 0 ≤ 1 - ε)])) fun _ _ => dist_nonneg⟩

/-- **The Johnson–Lindenstrauss lemma, small `ε`.** Under the condition `8 log n < (1 - 2 ε) ε² k`
there is a linear `(1 + ε)`-embedding of `n` given points of a real inner product space into the
Euclidean space of dimension `k`. So the dimension `8 (1 + o(1)) ε⁻² log n`, `ε → 0`, is enough. -/
theorem exists_continuousLinearMap_isDEmbeddingOf_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E) {ε : ℝ} (h0 : 0 < ε)
    (hk : 8 * log (Fintype.card V) < (1 - 2 * ε) * ε ^ 2 * Fintype.card ι) :
    ∃ T : E →L[ℝ] EuclideanSpace ℝ ι, IsDEmbeddingOf (1 + ε)
      (fun u v => dist (f u) (f v)) fun v => T (f v) := by
  have hε : ε < 1 / 2 := by
    by_contra! h
    have h2 : 0 ≤ log (Fintype.card V : ℝ) := Real.log_natCast_nonneg _
    have h3 : (1 - 2 * ε) * ε ^ 2 * Fintype.card ι ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        (Nat.cast_nonneg _)
    linarith
  set δ := ε - ε ^ 2 / 2 with hδ
  have hδ0 : 0 ≤ δ := by nlinarith
  have hδ1 : δ < 1 := by nlinarith
  have h3 : (1 - 2 * ε) * ε ^ 2 / 4 ≤ δ ^ 2 / 4 - 3 * δ ^ 3 / 16 := by
    have h4 : (1 - ε) * ε ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg (ε ^ 2)]
    have h5 : δ ≤ ε := by nlinarith
    have h6 : δ ^ 2 * (3 * ε / 4) ≤ ε ^ 2 * (3 * ε / 4) := by gcongr
    have h7 : δ ^ 2 * δ ≤ δ ^ 2 * ε := by gcongr
    nlinarith [pow_pos h0 3]
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_aux (ι := ι) f (δ := δ) hδ0 hδ1 (by
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith)
  exact ⟨T, hT.mono (sqrt_div_le_one_add h0.le hδ1 (by
    rw [hδ]
    nlinarith [sq_nonneg (ε ^ 2)])) fun _ _ => dist_nonneg⟩

end TopComb.MetricEmbeddings
