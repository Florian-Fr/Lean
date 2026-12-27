module

public import TopComb.MetricEmbeddings.ProjectionLengths
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Quantile.Median

/-!
# Random subspaces and the Johnson–Lindenstrauss lemma

Let `g` be a random orthogonal matrix of order `n`, distributed by the invariant probability
measure, and let `L` be a fixed subspace of dimension `k`. Then `g L` is a random subspace of
dimension `k`. The projection of a fixed unit vector on `g L` has the same length as the projection
of the vector `g⁻¹ x` on `L`, and `g⁻¹ x` is uniformly distributed on the sphere. So the results on
the length of the projection of a random unit vector on a fixed subspace give embeddings by
projections on random subspaces.

## Main results

* `map_symm_apply_eq_uniformSphereMeasure`: `g⁻¹ x` is uniformly distributed on the sphere.
* `hasLaw_norm_starProjection_map`: a fixed vector and a random subspace give the same law as a
  random vector and a fixed subspace.
* `measureReal_not_isDEmbeddingOf_starProjection_le`: the projection on a random subspace is a
  `(1 + ε)`-embedding of `N` points with high probability.
* `exists_submodule_isDEmbeddingOf`: a subspace of dimension `k` with this property, for
  `432 log N < ε² k`.

## References

* W. B. Johnson, J. Lindenstrauss, *Extensions of Lipschitz mappings into a Hilbert space*,
  Contemp. Math. 26 (1984), 189–206.
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.2.
-/

public section

open MeasureTheory ProbabilityTheory Real Metric Module TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace TopComb.MetricEmbeddings

variable {n : ℕ}

/-- The image of a point of the sphere under the inverse of an orthogonal matrix. -/
private noncomputable def rot (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨(Matrix.UnitaryGroup.toLinearIsometryEquiv g).symm x, by simp⟩

private theorem measurable_rot : Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => rot p.1 p.2 := by
  refine Measurable.subtype_mk ?_
  have h1 : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1).symm (p.2 : EuclideanSpace ℝ (Fin n))) =
      fun p => WithLp.toLp 2 fun i => ∑ j, (p.1 : Matrix (Fin n) (Fin n) ℝ) j i *
        (p.2 : EuclideanSpace ℝ (Fin n)) j := by
    ext p i
    rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl
  rw [h1]
  refine (WithLp.measurable_toLp 2 _).comp (.of_eval fun i =>
    Finset.measurable_sum _ fun j _ => ?_)
  have h2 : Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => (p.1 : Matrix (Fin n) (Fin n) ℝ) j i :=
    Matrix.measurable_apply.comp (measurable_subtype_coe.comp measurable_fst)
  exact h2.mul (by fun_prop)

private theorem exists_rot_eq (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ h : Matrix.orthogonalGroup (Fin n) ℝ,
      Matrix.UnitaryGroup.toLinearIsometryEquiv h (x : EuclideanSpace ℝ (Fin n)) = y := by
  obtain ⟨h, hh⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective
    ((ℝ ∙ ((x : EuclideanSpace ℝ (Fin n)) - y))ᗮ.reflection)
  exact ⟨h, by rw [hh]; exact Submodule.reflection_sub (by simp)⟩

variable (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- **The image of a fixed vector under a random rotation is a random vector.** Let `g` be a random
orthogonal matrix with a left invariant law, and let `x` be a unit vector. Then `g⁻¹ x` is uniformly
distributed on the sphere. -/
theorem map_symm_apply_eq_uniformSphereMeasure (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    μ.map (fun g => (⟨(Matrix.UnitaryGroup.toLinearIsometryEquiv g).symm x, by simp⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  change μ.map (fun g => rot g x) = _
  have hne : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨x, 0, ne_zero_of_mem_unit_sphere x⟩
  have hm : ∀ y, Measurable fun g : Matrix.orthogonalGroup (Fin n) ℝ => rot g y := fun y =>
    measurable_rot.comp (measurable_id.prodMk measurable_const)
  -- the law does not depend on the point
  have hinv : ∀ y, μ.map (fun g => rot g y) = μ.map (fun g => rot g x) := fun y => by
    obtain ⟨h, hh⟩ := exists_rot_eq x y
    have h1 : (fun g => rot g y) = (fun g => rot g x) ∘ fun g => h⁻¹ * g := by
      funext g
      refine Subtype.ext ?_
      simp only [rot, Function.comp_apply, ← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply]
      rw [mul_inv_rev, inv_inv, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hh]
    rw [h1, ← Measure.map_map (hm x) (measurable_const_mul _), map_mul_left_eq_self]
  -- the mean over all points
  refine Measure.ext fun A hA => ?_
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hS : MeasurableSet ((fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => rot p.1 p.2) ⁻¹' A) := measurable_rot hA
  have h2 := Measure.prod_apply (μ := μ) (ν := σ) hS
  rw [Measure.prod_apply_symm hS] at h2
  have h3 : ∀ y, μ ((fun g => (g, y)) ⁻¹' ((fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => rot p.1 p.2) ⁻¹' A)) =
        μ.map (fun g => rot g x) A := fun y => by
    rw [← hinv y, Measure.map_apply (hm y) hA]
    rfl
  have h4 : ∀ g, σ (Prod.mk g ⁻¹' ((fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => rot p.1 p.2) ⁻¹' A)) = σ A := fun g => by
    have h5 := (Matrix.UnitaryGroup.toLinearIsometryEquiv g).symm.map_uniformSphereMeasure
    have h6 : Measurable (rot g) := measurable_rot.comp (measurable_const.prodMk measurable_id)
    change σ (rot g ⁻¹' A) = σ A
    rw [← Measure.map_apply h6 hA]
    exact congrArg (fun ν : Measure _ => ν A) h5
  simp only [h3, h4, lintegral_const, measure_univ, mul_one] at h2
  exact h2

/-! ### The length of the projection -/

/-- The length of the projection on a subspace in terms of an orthonormal basis. -/
theorem norm_rowMap_eq_norm_starProjection {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℝ E} [L.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℝ L) (x : E) :
    ‖rowMap (fun i => (b i : E)) x‖ = ‖L.starProjection x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_rowMap,
    L.starProjection_apply, Submodule.norm_coe, ← b.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Real.norm_eq_abs, sq_abs]

/-- **A random subspace and a random vector.** Let `L` be a subspace of `ℝⁿ`, `g` a random
orthogonal matrix, and `x` a unit vector. The length of the projection of `x` on the random subspace
`g L` has the same law as the length of the projection of a random unit vector on `L`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.2, p. 359.) -/
theorem hasLaw_norm_starProjection_map (L : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    HasLaw (fun g : Matrix.orthogonalGroup (Fin n) ℝ =>
      ‖(L.map ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).starProjection x‖)
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          ‖L.starProjection (y : EuclideanSpace ℝ (Fin n))‖) μ := by
  let x' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
  have hm : Measurable fun g : Matrix.orthogonalGroup (Fin n) ℝ => rot g x' :=
    measurable_rot.comp (measurable_id.prodMk measurable_const)
  have h1 : (fun g : Matrix.orthogonalGroup (Fin n) ℝ =>
      ‖(L.map ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).starProjection x‖) =
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        ‖L.starProjection (y : EuclideanSpace ℝ (Fin n))‖) ∘ fun g => rot g x' := by
    funext g
    rw [Submodule.starProjection_map_apply, LinearIsometryEquiv.norm_map]
    rfl
  have hm2 : Measurable fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ‖L.starProjection (y : EuclideanSpace ℝ (Fin n))‖ := by fun_prop
  rw [h1, ← map_symm_apply_eq_uniformSphereMeasure μ x']
  exact ⟨(hm2.comp hm).aemeasurable, (Measure.map_map hm2 hm).symm⟩

/-! ### The Johnson–Lindenstrauss lemma by projections -/

/-- Every measurable function has a median. -/
private theorem exists_median {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    ∃ m, 1 / 2 ≤ P.real {x | f x ≤ m} ∧ 1 / 2 ≤ P.real {x | m ≤ f x} := by
  have : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map_iff hf.aemeasurable |>.2
    inferInstance
  have h := Measure.isMedian_iff.1 (Measure.isMedian_upperQuantile_half (P.map f))
  rw [map_measureReal_apply hf measurableSet_Iic, map_measureReal_apply hf measurableSet_Ici,
    ← one_div] at h
  exact ⟨_, h⟩

variable {V : Type*} [Fintype V]

/-- **Projections on random subspaces preserve distances.** Let `L` be a subspace of dimension `k`
of `ℝⁿ`, `n ≥ 3`, `k ≥ 20 log n`, let `g` be a random orthogonal matrix, and let `0 < ε ≤ 1`. For
`N` points the projection on the random subspace `g L` is a `(1 + ε)`-embedding with the exception
of an event of probability at most `2 N² exp (-ε² k / 144)`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.2, p. 359.) -/
theorem measureReal_not_isDEmbeddingOf_starProjection_le
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hn : 3 ≤ n) (hk : 20 * log n ≤ finrank ℝ L)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (f : V → EuclideanSpace ℝ (Fin n)) :
    μ.real {g | ¬IsDEmbeddingOf (1 + ε) (fun u v => dist (f u) (f v)) fun v =>
      (L.map ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).starProjection (f v)} ≤
          2 * Fintype.card V ^ 2 * exp (-(ε ^ 2 * finrank ℝ L / 144)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let e := stdOrthonormalBasis ℝ L
  let b : Fin (finrank ℝ L) → EuclideanSpace ℝ (Fin n) := fun i => (e i : EuclideanSpace ℝ (Fin n))
  have hb : Orthonormal ℝ b := e.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  have hbL : ∀ x, ‖rowMap b x‖ = ‖L.starProjection x‖ := norm_rowMap_eq_norm_starProjection e
  obtain ⟨m, hm, hm'⟩ := exists_median σ
    (f := fun x => ‖rowMap b (x : EuclideanSpace ℝ (Fin n))‖) (by fun_prop)
  -- the size of the median
  have hk0 : (0 : ℝ) < finrank ℝ L := by
    refine lt_of_lt_of_le ?_ hk
    have := Real.log_pos (x := n) (by exact_mod_cast (by omega : 1 < n))
    positivity
  have hs := sqrt_div_le_two_mul_of_log_le hb (by simpa using hn) (by simpa using hk) hm
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hs
  have hs0 : 0 < √((finrank ℝ L : ℝ) / n) := Real.sqrt_pos.2 (by positivity)
  have hm0 : 0 < m := by linarith
  have hm2 : (finrank ℝ L : ℝ) / n ≤ 4 * m ^ 2 := by
    have := pow_le_pow_left₀ hs0.le hs 2
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  -- the tails for one vector
  have hexp : exp (-(ε / 3 * m) ^ 2 * n / 4) ≤ exp (-(ε ^ 2 * finrank ℝ L / 144)) := by
    gcongr
    rw [div_le_iff₀ hn0] at hm2
    have := mul_le_mul_of_nonneg_left hm2 (sq_nonneg ε)
    nlinarith
  have hT := measureReal_not_forall_dist_le (P := μ) (β := 4 * exp (-(ε ^ 2 * finrank ℝ L / 144)))
    (T := fun g => ((L.map ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).starProjection :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (a := (1 - ε / 3) * m) (b := (1 + ε / 3) * m) (by positivity) (fun u hu => ?_) f
  · refine (measureReal_mono fun g hg => ?_).trans (hT.trans ?_)
    · refine fun h => hg ?_
      have h2 : 0 < 1 - ε / 3 := by linarith
      have h3 := IsDEmbeddingOf.of_bounds (by positivity)
        (by gcongr; linarith : (1 - ε / 3) * m ≤ (1 + ε / 3) * m) h
      refine h3.mono ?_ fun _ _ => dist_nonneg
      rw [mul_div_mul_right _ _ hm0.ne', div_le_iff₀ h2]
      nlinarith
    · have h5 : ((Fintype.card V).choose 2 : ℝ) * 2 ≤ Fintype.card V ^ 2 := by
        have h6 : (Fintype.card V).choose 2 * 2 ≤ Fintype.card V ^ 2 := by
          rw [Nat.choose_two_right]
          refine (Nat.div_mul_le_self _ _).trans ?_
          rw [sq]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        exact_mod_cast h6
      calc _ = 2 * (((Fintype.card V).choose 2 : ℝ) * 2) *
            exp (-(ε ^ 2 * finrank ℝ L / 144)) := by ring
        _ ≤ _ := by gcongr
  · have hlaw := hasLaw_norm_starProjection_map μ L hu
    have hA : MeasurableSet {r : ℝ | ¬((1 - ε / 3) * m ≤ r ∧ r ≤ (1 + ε / 3) * m)} :=
      (measurableSet_Icc (a := (1 - ε / 3) * m) (b := (1 + ε / 3) * m)).compl
    refine (hlaw.measureReal_eq hA).trans_le ?_
    rw [map_measureReal_apply (by fun_prop) hA]
    have h2 := uniformSphereMeasure_add_le_norm_rowMap hb hm (t := ε / 3 * m) (by positivity)
    have h3 := uniformSphereMeasure_norm_rowMap_le_sub hb hm' (t := ε / 3 * m) (by positivity)
    simp only [hbL, finrank_euclideanSpace_fin] at h2 h3
    refine (measureReal_mono (s₂ := {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      m + ε / 3 * m ≤ ‖L.starProjection (x : EuclideanSpace ℝ (Fin n))‖} ∪
        {x | ‖L.starProjection (x : EuclideanSpace ℝ (Fin n))‖ ≤ m - ε / 3 * m})
      fun x hx => ?_).trans ((measureReal_union_le _ _).trans (by linarith))
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
    exact hx ⟨by linarith [h.2], by linarith [h.1]⟩

/-- A subspace of given dimension exists. -/
private theorem exists_submodule_finrank_eq {k : ℕ} (hk : k ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine ⟨Submodule.span ℝ (Set.range (b ∘ Fin.castLE hk)), ?_⟩
  rw [finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective hk)),
    Fintype.card_fin]

/-- **The Johnson–Lindenstrauss lemma by projections.** Let `N` points of `ℝⁿ` be given, `n ≤ N`,
and let `0 < ε ≤ 1`. If `k ≤ n` and `432 log N < ε² k`, then for some subspace of dimension `k` the
orthogonal projection on it is a `(1 + ε)`-embedding of the points.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.2, p. 359.) -/
theorem exists_submodule_isDEmbeddingOf (f : V → EuclideanSpace ℝ (Fin n))
    (hV : n ≤ Fintype.card V) {k : ℕ} (hkn : k ≤ n) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hk : 432 * log (Fintype.card V) < ε ^ 2 * k) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧
      IsDEmbeddingOf (1 + ε) (fun u v => dist (f u) (f v)) fun v => L.starProjection (f v) := by
  obtain ⟨L, hL⟩ := exists_submodule_finrank_eq hkn
  rcases subsingleton_or_nontrivial V with hV1 | hV1
  · exact ⟨L, hL, by linarith, 1, one_pos, fun u v => by simp [Subsingleton.elim u v]⟩
  have hN : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  have hlog2 : 1 / 2 < log (Fintype.card V) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos hN)
  have hk1 : ε ^ 2 * k ≤ k := mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ h0.le h1)
  have hk3 : 3 ≤ k := by
    have : (3 : ℝ) < k := by linarith
    exact_mod_cast this.le
  have hnV : log (n : ℝ) ≤ log (Fintype.card V) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hV)
  have h := measureReal_not_isDEmbeddingOf_starProjection_le
    (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)) L (by omega) (by rw [hL]; linarith) h0 h1 f
  by_contra! hno
  have hall : ∀ g : Matrix.orthogonalGroup (Fin n) ℝ, ¬IsDEmbeddingOf (1 + ε)
      (fun u v => dist (f u) (f v)) fun v =>
        (L.map ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearEquiv :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).starProjection (f v) :=
    fun g => hno _ (by rw [LinearEquiv.finrank_map_eq, hL])
  simp only [hall, not_false_eq_true, Set.ofPred_true, probReal_univ, hL] at h
  refine h.not_gt ?_
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  have h2 : exp (-(ε ^ 2 * k / 144)) < exp (-(3 * log (Fintype.card V))) := by
    gcongr
    linarith
  have h3 : exp (3 * log (Fintype.card V)) = (Fintype.card V : ℝ) ^ 3 := by
    rw [mul_comm, exp_mul, exp_log hN0]
    norm_cast
  rw [exp_neg (3 * _), h3] at h2
  calc 2 * (Fintype.card V : ℝ) ^ 2 * exp (-(ε ^ 2 * k / 144)) <
        2 * (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) ^ 3)⁻¹ := by gcongr
    _ = 2 / (Fintype.card V : ℝ) := by field_simp
    _ ≤ 1 := by rw [div_le_one hN0]; exact hN

end TopComb.MetricEmbeddings
