module

public import TopComb.ConvexSurfaceArea.RegularSimplex
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.MeanInequalities
import Mathlib.Geometry.Euclidean.Circumcenter
import TopComb.Convex.Ellipsoids
import TopComb.Convex.SymmetricBodies
import TopComb.ConvexSurfaceArea.GaugeFormula

/-!
# The regular simplex and the cube have minimal surface area among their affine images

An affine map that preserves the volume does not decrease the surface area of a cube or of a
regular simplex. Hence the bounds of the reverse isoperimetric inequality in
`TopComb.ConvexSurfaceArea.ReverseIsoperimetric` are attained: they are best possible for convex
bodies and for symmetric convex bodies.

The proof covers all polytopes `P = {x | ⟪uᵢ, x⟫ ≤ 1 for all i}` with distinct unit vectors `uᵢ`
such that `∑ ⟪uᵢ, x⟫² = c ‖x‖²` and such that the linear isometries that permute the vectors `uᵢ`
act transitively on them. The gradient of the gauge function `g` of `P` takes only the values
`uᵢ`, each of them on a set of volume `V(P) / m`, where `m` is the number of the vectors. For a
linear map `A` with `|det A| = 1` the gradient of the gauge function of `A P` at `A x` is
`(A⁻¹)† ∇g(x)`. With the formula `S = n ∫ ‖∇g‖` it is therefore enough to show that
`∑ ‖(A⁻¹)† uᵢ‖ ≥ m`. Here `(A⁻¹)†` may be replaced by a positive semidefinite map `D` of
determinant one, and `∑ ‖D uᵢ‖ ≥ ∑ ⟪uᵢ, D uᵢ⟫ = c · trace D ≥ c n = m` by the inequality between
the arithmetic and the geometric mean.

## Main results

* `TopComb.ConvexSurfaceArea.surfaceArea_le_surfaceArea_image`: the polytopes described above.
* `TopComb.ConvexSurfaceArea.surfaceArea_closedInterior_le_image_of_equilateral`: regular
  simplices.
* `TopComb.ConvexSurfaceArea.surfaceArea_unitCube_le_image`: the cube.

## References

* C. M. Petty, *Surface area of a convex body under affine transformations*, Proc. Amer. Math. Soc.
  12 (1961), 824–828
* J. Matoušek, *Lectures on Discrete Geometry*, p. 337
-/

@[expose] public section

open Affine Bornology Filter Metric Module MeasureTheory Set Topology
open scoped ENNReal InnerProduct NNReal Pointwise RealInnerProductSpace

namespace TopComb.ConvexSurfaceArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {u : ι → E}

/-- For a tight frame of unit vectors `uᵢ` and `|det B| = 1` the sum of the norms of the functionals
`⟪uᵢ, B ·⟫` is at least the number of the vectors. -/
private theorem card_le_sum_norm_comp (hu : ∀ i, ‖u i‖ = 1) {c : ℝ}
    (hc : ∀ x, ∑ i, ⟪u i, x⟫ ^ 2 = c * ‖x‖ ^ 2) (B : E →L[ℝ] E) (hB : |B.det| = 1) :
    (Fintype.card ι : ℝ) ≤ ∑ i, ‖(innerSL ℝ (u i)).comp B‖ := by
  obtain ⟨b, a, ha, -, h1, h2⟩ := exists_affineEllipsoid_eq_diagonalMap (0 : E) B
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn | hn
  · have : Subsingleton E := finrank_zero_iff.1 hn
    have : IsEmpty ι := ⟨fun i ↦ by simpa [Subsingleton.elim (u i) 0] using hu i⟩
    simp
  have hn0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  have h3 (v : E) : ‖(B†) v‖ = ‖diagonalMap b a v‖ := by
    rw [← adjoint_diagonalMap b a]
    refine le_antisymm ?_ ?_
    · have := (affineEllipsoid_subset_halfSpace_iff (c := (0 : E)) (T := B) (u := v)
        (a := ‖((diagonalMap b a)†) v‖)).1 (h1 ▸ affineEllipsoid_subset_halfSpace_iff.2 (by simp))
      simpa using this
    · have := (affineEllipsoid_subset_halfSpace_iff (c := (0 : E)) (T := diagonalMap b a) (u := v)
        (a := ‖(B†) v‖)).1 (h1 ▸ affineEllipsoid_subset_halfSpace_iff.2 (by simp))
      simpa using this
  have h4 (i) : (innerSL ℝ (u i)).comp B = innerSL ℝ ((B†) (u i)) := by
    ext x
    simp [ContinuousLinearMap.adjoint_inner_left]
  have h5 (i) : ∑ j, a j * ⟪u i, b j⟫ ^ 2 ≤ ‖(innerSL ℝ (u i)).comp B‖ := by
    rw [h4, innerSL_apply_norm, h3]
    have h6 := real_inner_le_norm (u i) (diagonalMap b a (u i))
    rw [hu, one_mul, inner_diagonalMap_self] at h6
    simpa only [real_inner_comm] using h6
  have hcard : c * finrank ℝ E = Fintype.card ι := by
    have h6 (i) : ∑ j, ⟪u i, b j⟫ ^ 2 = 1 := by
      simpa [hu, sq_abs] using b.sum_sq_norm_inner_left (u i)
    calc c * finrank ℝ E = ∑ j, ∑ i, ⟪u i, b j⟫ ^ 2 := by simp [hc, mul_comm]
      _ = ∑ i, ∑ j, ⟪u i, b j⟫ ^ 2 := Finset.sum_comm
      _ = Fintype.card ι := by simp [h6]
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left (hcard ▸ Nat.cast_nonneg _) hn0
  have h6 : (finrank ℝ E : ℝ) ≤ ∑ j, a j := by
    have h7 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 / finrank ℝ E : ℝ)) a
      (fun _ _ ↦ by positivity) (by simp [hn.ne']) fun j _ ↦ ha j
    rw [Real.finsetProd_rpow _ _ fun j _ ↦ ha j, h2, hB, Real.one_rpow, ← Finset.mul_sum,
      one_div, le_inv_mul_iff₀ hn0, mul_one] at h7
    exact h7
  calc (Fintype.card ι : ℝ) ≤ c * ∑ j, a j := hcard ▸ mul_le_mul_of_nonneg_left h6 hc0
    _ = ∑ i, ∑ j, a j * ⟪u i, b j⟫ ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, hc, b.norm_eq_one, one_pow, mul_one, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ h5 i

variable [MeasurableSpace E] [BorelSpace E]

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem convex_setOf_inner_le (r : ℝ) : Convex ℝ {x | ∀ i, ⟪u i, x⟫ ≤ r} := by
  simp only [ofPred_forall]
  exact convex_iInter fun i ↦ convex_halfSpace_le (innerₗ E (u i)).isLinear r

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem setOf_inner_le_mem_nhds (hu : ∀ i, ‖u i‖ = 1) :
    {x | ∀ i, ⟪u i, x⟫ ≤ 1} ∈ 𝓝 (0 : E) := by
  refine mem_of_superset (closedBall_mem_nhds 0 one_pos) fun x hx i ↦ ?_
  have := real_inner_le_norm (u i) x
  rw [hu, one_mul] at this
  exact this.trans (mem_closedBall_zero_iff.1 hx)

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of the gauge function under a linear isometry that permutes the vectors `uᵢ`. -/
private theorem fderiv_gauge_apply_isometry (R : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm ι)
    (hR : ∀ i, R (u i) = u (σ i)) {i : ι} {x : E}
    (hx : x ∈ {x | ∀ i, ⟪u i, x⟫ ≤ 1} ∧
      fderiv ℝ (gauge {x | ∀ i, ⟪u i, x⟫ ≤ 1}) x = innerSL ℝ (u i)) :
    R x ∈ {x | ∀ i, ⟪u i, x⟫ ≤ 1} ∧
      fderiv ℝ (gauge {x | ∀ i, ⟪u i, x⟫ ≤ 1}) (R x) = innerSL ℝ (u (σ i)) := by
  set K := {x | ∀ i, ⟪u i, x⟫ ≤ 1}
  have h1 (y : E) : R y ∈ K ↔ y ∈ K := by
    change (∀ i, ⟪u i, R y⟫ ≤ 1) ↔ ∀ i, ⟪u i, y⟫ ≤ 1
    rw [← σ.forall_congr_right]
    simp only [← hR, R.inner_map_map]
  have h2 : gauge K ∘ R.toContinuousLinearEquiv = gauge K := by
    have h3 : R.toContinuousLinearEquiv '' K = K := by
      ext y
      obtain ⟨z, rfl⟩ := R.surjective y
      exact (R.injective.mem_set_image).trans (h1 z).symm
    ext y
    conv_lhs => rw [← h3]
    exact gauge_image_apply K R.toContinuousLinearEquiv y
  refine ⟨(h1 x).2 hx.1, ?_⟩
  have h3 := R.toContinuousLinearEquiv.comp_right_fderiv (f := gauge K) (x := x)
  rw [h2, hx.2] at h3
  ext y
  obtain ⟨z, rfl⟩ := R.surjective y
  have h4 := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ z) h3
  rw [← hR]
  simpa using h4.symm

/-- **Polytopes of minimal surface area.** Let `uᵢ` be distinct unit vectors with
`∑ ⟪uᵢ, x⟫² = c ‖x‖²` such that the linear isometries that permute them act transitively on them,
and let the polytope `P` of the points `x` with `⟪uᵢ, x⟫ ≤ 1` be bounded. Then
`S(P) ≤ S(A P)` for every linear map `A` with `|det A| = 1`. -/
theorem surfaceArea_le_surfaceArea_image (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u) {c : ℝ}
    (hc : ∀ x, ∑ i, ⟪u i, x⟫ ^ 2 = c * ‖x‖ ^ 2)
    (hsymm : ∀ i j, ∃ (R : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm ι), (∀ k, R (u k) = u (σ k)) ∧ σ i = j)
    (hb : IsBounded {x | ∀ i, ⟪u i, x⟫ ≤ 1}) (A : E ≃L[ℝ] E) (hA : |(A : E →L[ℝ] E).det| = 1) :
    surfaceArea {x | ∀ i, ⟪u i, x⟫ ≤ 1} ≤ surfaceArea (A '' {x | ∀ i, ⟪u i, x⟫ ≤ 1}) := by
  have hS : surfaceArea {x | ∀ i, ⟪u i, x⟫ ≤ 1} =
      finrank ℝ E * volume {x | ∀ i, ⟪u i, x⟫ ≤ 1} := by
    have h1 := ofReal_mul_surfaceArea_eq_finrank_mul_volume (c := (0 : E)) one_pos hu
      (by simpa using hb)
    simpa using h1
  have hK0 := setOf_inner_le_mem_nhds hu
  have hgrad {x : E} (hx : x ≠ 0)
      (hd : DifferentiableAt ℝ (gauge {x | ∀ i, ⟪u i, x⟫ ≤ 1}) x) :
      ∃ i, fderiv ℝ (gauge {x | ∀ i, ⟪u i, x⟫ ≤ 1}) x = innerSL ℝ (u i) := by
    obtain ⟨i, -, hi⟩ := exists_fderiv_gauge_setOf_inner_le one_pos hb hx hd
    exact ⟨i, by simpa using hi⟩
  have hiso (R : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm ι) (hR : ∀ i, R (u i) = u (σ i)) (i : ι) (x : E) :=
    fderiv_gauge_apply_isometry R σ hR (i := i) (x := x)
  have hK : Convex ℝ {x | ∀ i, ⟪u i, x⟫ ≤ 1} := convex_setOf_inner_le 1
  set K := {x | ∀ i, ⟪u i, x⟫ ≤ 1}
  rw [hS]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton]
  have hKm : MeasurableSet K := by
    simp only [K, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  -- the sets on which the gradient is constant
  let C (i : ι) : Set E := {x | x ∈ K ∧ fderiv ℝ (gauge K) x = innerSL ℝ (u i)}
  have hCm (i) : MeasurableSet (C i) := hKm.inter
    (measurable_fderiv ℝ (gauge K) (measurableSet_singleton (innerSL ℝ (u i))))
  have hdisj : Pairwise (Function.onFun Disjoint C) := fun i j hij ↦
    disjoint_left.2 fun x hx hx' ↦ hij (hinj (ext_inner_right ℝ fun y ↦
      DFunLike.congr_fun (hx.2.symm.trans hx'.2) y))
  have hle (i j) : volume (C i) ≤ volume (C j) := by
    obtain ⟨R, σ, hR, rfl⟩ := hsymm i j
    rw [← R.measurePreserving.measure_preimage (hCm (σ i)).nullMeasurableSet]
    exact measure_mono fun x hx ↦ hiso R σ hR i x hx
  obtain ⟨L, hL⟩ := hK.lipschitz_gauge hK0
  have hcover : (⋃ i, C i : Set E) =ᵐ[volume] K := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hL.ae_differentiableAt (μ := volume),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : E))] with x hx hx0
    refine ⟨fun h ↦ (mem_iUnion.1 h).elim fun i hi ↦ hi.1, fun hxK ↦ ?_⟩
    obtain ⟨i, hi⟩ := hgrad hx0 hx
    exact mem_iUnion.2 ⟨i, hxK, hi⟩
  have hvol : volume K = ∑ i, volume (C i) := by
    rw [← measure_congr hcover, measure_iUnion hdisj hCm, tsum_fintype]
  -- the surface area of the image
  have hK0' : A '' K ∈ 𝓝 0 := by
    have := A.toHomeomorph.isOpenMap.image_mem_nhds hK0
    simpa using this
  have hmp : MeasurePreserving A volume volume := by
    refine ⟨A.continuous.measurable, ?_⟩
    have h1 : LinearMap.det (A : E →L[ℝ] E).toLinearMap ≠ 0 := fun h ↦ by
      rw [ContinuousLinearMap.det, h, abs_zero] at hA
      exact zero_ne_one hA
    have h2 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) h1
    rw [abs_inv] at h2
    change Measure.map A volume = ENNReal.ofReal |(A : E →L[ℝ] E).det|⁻¹ • volume at h2
    rwa [hA, inv_one, ENNReal.ofReal_one, one_smul] at h2
  have hSA : surfaceArea (A '' K) = finrank ℝ E *
      ∫⁻ x in K, ‖(fderiv ℝ (gauge K) x).comp (A.symm : E →L[ℝ] E)‖ₑ := by
    have hKA : Convex ℝ (A '' K) := hK.linear_image A.toLinearEquiv.toLinearMap
    rw [surfaceArea_eq_lintegral_fderiv_gauge hKA hK0']
    congr 1
    refine (hmp.setLIntegral_comp_emb A.toHomeomorph.measurableEmbedding _ _).symm.trans ?_
    refine lintegral_congr fun x ↦ ?_
    have h1 : gauge (A '' K) = gauge K ∘ A.symm := by
      ext y
      simpa using gauge_image_apply K A (A.symm y)
    rw [h1, A.symm.comp_right_fderiv, A.symm_apply_apply]
  rw [hSA]
  gcongr
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [hvol]
    simp
  have hvolC (i) : volume (C i) = volume (C i₀) := (hle i i₀).antisymm (hle i₀ i)
  have hB : |(A.symm : E →L[ℝ] E).det| = 1 := by
    have h1 : (A : E →L[ℝ] E).det * (A.symm : E →L[ℝ] E).det = 1 := by
      have := LinearEquiv.det_mul_det_symm A.toLinearEquiv
      exact this
    have h2 := congrArg abs h1
    rwa [abs_mul, hA, one_mul, abs_one] at h2
  calc volume K = ENNReal.ofReal (Fintype.card ι) * volume (C i₀) := by
        simp [hvol, hvolC]
    _ ≤ ENNReal.ofReal (∑ i, ‖(innerSL ℝ (u i)).comp (A.symm : E →L[ℝ] E)‖) * volume (C i₀) := by
        gcongr
        exact card_le_sum_norm_comp hu hc _ hB
    _ = ∑ i, ∫⁻ x in C i, ‖(fderiv ℝ (gauge K) x).comp (A.symm : E →L[ℝ] E)‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ norm_nonneg _, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [setLIntegral_congr_fun (hCm i) fun x hx ↦ by rw [hx.2], setLIntegral_const, ← hvolC i,
          ofReal_norm]
    _ = ∫⁻ x in ⋃ i, C i, ‖(fderiv ℝ (gauge K) x).comp (A.symm : E →L[ℝ] E)‖ₑ := by
        rw [lintegral_iUnion hCm hdisj, tsum_fintype]
    _ ≤ _ := lintegral_mono_set (iUnion_subset fun i x hx ↦ hx.1)

/-- The statement of `surfaceArea_le_surfaceArea_image` for the polytopes `⟪uᵢ, x - c⟫ ≤ r` and
affine maps that preserve their volume. -/
theorem surfaceArea_le_surfaceArea_affine_image (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {a : ℝ} (ha : ∀ x, ∑ i, ⟪u i, x⟫ ^ 2 = a * ‖x‖ ^ 2)
    (hsymm : ∀ i j, ∃ (R : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm ι), (∀ k, R (u k) = u (σ k)) ∧ σ i = j)
    {c : E} {r : ℝ} (hr : 0 < r) (hb : IsBounded {x | ∀ i, ⟪u i, x - c⟫ ≤ r}) (f : E ≃ᵃ[ℝ] E)
    (hf : volume (f '' {x | ∀ i, ⟪u i, x - c⟫ ≤ r}) = volume {x | ∀ i, ⟪u i, x - c⟫ ≤ r}) :
    surfaceArea {x | ∀ i, ⟪u i, x - c⟫ ≤ r} ≤
      surfaceArea (f '' {x | ∀ i, ⟪u i, x - c⟫ ≤ r}) := by
  have hK0 := setOf_inner_le_mem_nhds hu
  have key := surfaceArea_le_surfaceArea_image hu hinj ha hsymm
  set K := {x | ∀ i, ⟪u i, x⟫ ≤ 1}
  have h1 : {x | ∀ i, ⟪u i, x - c⟫ ≤ r} = c +ᵥ r • K := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
      mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    refine forall_congr' fun i ↦ ?_
    rw [real_inner_smul_right, inv_mul_le_iff₀ hr, mul_one]
  rw [h1] at hb hf ⊢
  have hb' : IsBounded K := by
    have h2 := (hb.vadd (-c)).smul₀ r⁻¹
    rwa [neg_vadd_vadd, inv_smul_smul₀ hr.ne'] at h2
  let A : E ≃L[ℝ] E := f.linear.toContinuousLinearEquiv
  have h2 : f '' (c +ᵥ r • K) = f c +ᵥ r • (A '' K) := by
    rw [← image_smul, ← image_smul, ← image_vadd, ← image_vadd]
    simp only [image_image]
    refine image_congr fun x _ ↦ ?_
    change f (c + r • x) = f c + r • f.linear x
    rw [add_comm c, ← vadd_eq_add, f.map_vadd, map_smul, vadd_eq_add, add_comm]
  rw [h2] at hf ⊢
  have hrn : ENNReal.ofReal |r ^ finrank ℝ E| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h3 : volume (A '' K) = volume K := by
    rw [measure_vadd, measure_vadd, Measure.addHaar_smul, Measure.addHaar_smul] at hf
    exact (ENNReal.mul_right_inj hrn ENNReal.ofReal_ne_top).1 hf
  have h4 : |(A : E →L[ℝ] E).det| = 1 := by
    have h5 := Measure.addHaar_image_continuousLinearMap (volume : Measure E) (A : E →L[ℝ] E) K
    rw [ContinuousLinearEquiv.coe_coe, h3] at h5
    have h6 : volume K ≠ 0 := (Measure.measure_pos_of_mem_nhds volume hK0).ne'
    have h7 : volume K ≠ ∞ := hb'.measure_lt_top.ne
    have h8 := (ENNReal.mul_eq_right h6 h7).1 h5.symm
    rwa [ENNReal.ofReal_eq_one] at h8
  rw [surfaceArea_vadd, surfaceArea_vadd, surfaceArea_smul hr.ne', surfaceArea_smul hr.ne']
  gcongr
  exact key hb' A h4

/-- **The regular simplex has minimal surface area among its affine images of the same volume.**
In particular every `n`-dimensional simplex of volume one has at least the surface area of the
regular simplex of volume one, and the bound in `exists_affineEquiv_surfaceArea_le` is attained. -/
theorem surfaceArea_closedInterior_le_image_of_equilateral {n : ℕ} (hn : n ≠ 0)
    (hE : finrank ℝ E = n) (s : Simplex ℝ E n) (hs : s.Equilateral) (f : E ≃ᵃ[ℝ] E)
    (hf : volume (f '' s.closedInterior) = volume s.closedInterior) :
    surfaceArea s.closedInterior ≤ surfaceArea (f '' s.closedInterior) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h (i) : ‖s.points i - s.circumcenter‖ = s.circumradius := by
    rw [← dist_eq_norm, s.dist_circumcenter_eq_circumradius]
  have hR : 0 < s.circumradius := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact s.circumradius_pos
  set R := s.circumradius
  set c := s.circumcenter
  have h1 := closedInterior_eq_setOf_inner_le hn hE s hR h hs
  have hb : IsBounded s.closedInterior := s.isCompact_closedInterior.isBounded
  have h' := (forall_inner_vertex_iff_equilateral hn hE s hR.le).2 ⟨h, hs⟩
  let u (j : Fin (n + 1)) : E := -(R⁻¹ • (s.points j - c))
  have hu (j) : ‖u j‖ = 1 := norm_neg_inv_smul_sub hR h j
  have hinj : Function.Injective u := fun i j hij ↦ by
    have h2 := smul_right_injective E (inv_ne_zero hR.ne') (neg_injective hij)
    exact s.independent.injective (sub_left_injective h2)
  have huu {i j k : Fin (n + 1)} (hi : k ≠ i) (hj : k ≠ j) : ⟪u i - u j, u k⟫ = 0 := by
    simp only [u, inner_sub_left, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, h', ite_eq_right hi.symm, ite_eq_right hj.symm, sub_self, neg_zero]
  have ha (x : E) : ∑ i, ⟪u i, x⟫ ^ 2 = (n + 1) / n * ‖x‖ ^ 2 := by
    obtain ⟨t, ht1, ht2, ht3, -⟩ := exists_coord_of_equilateral hn hE s hR.le h hs (c + x)
    simp only [add_sub_cancel_left] at ht2 ht3
    have h2 (j) : ⟪u j, x⟫ = -(R / n * ((n + 1) * t j - 1)) := by
      simp only [u, inner_neg_left, real_inner_smul_left, ht3]
      field_simp
    have h3 : ‖x‖ ^ 2 = ∑ j, t j * (R ^ 2 / n * ((n + 1) * t j - 1)) := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [ht2]
      rw [sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, ← ht3, ← ht2]
    have h4 : ∑ j, ((n + 1) * t j - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ht1]
      simp
    have h5 (j) : ⟪u j, x⟫ ^ 2 = (n + 1) / n * (t j * (R ^ 2 / n * ((n + 1) * t j - 1))) -
        (R / n) ^ 2 * ((n + 1) * t j - 1) := by
      rw [h2]
      field_simp
    simp only [h5]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h3, h4, mul_zero, sub_zero]
  have hsymm (i j : Fin (n + 1)) : ∃ (R : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm (Fin (n + 1))),
      (∀ k, R (u k) = u (σ k)) ∧ σ i = j := by
    refine ⟨(ℝ ∙ (u i - u j))ᗮ.reflection, Equiv.swap i j, fun k ↦ ?_, Equiv.swap_apply_left i j⟩
    have h2 : (ℝ ∙ (u i - u j))ᗮ.reflection (u i) = u j :=
      Submodule.reflection_sub ((hu i).trans (hu j).symm)
    rcases eq_or_ne k i with rfl | hki
    · rw [h2, Equiv.swap_apply_left]
    rcases eq_or_ne k j with rfl | hkj
    · rw [Equiv.swap_apply_right]
      exact (congrArg _ h2.symm).trans (Submodule.reflection_reflection _ _)
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      exact Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (huu hki hkj))
  rw [h1] at hb hf ⊢
  exact surfaceArea_le_surfaceArea_affine_image hu hinj ha hsymm (div_pos hR hn0) hb f hf

/-- **The cube has minimal surface area among its affine images of the same volume.** In particular
every `n`-dimensional parallelotope of volume one has surface area at least `2 n`, and the bound in
`exists_linearEquiv_surfaceArea_le` is attained. -/
theorem surfaceArea_unitCube_le_image (ι : Type*) [Fintype ι]
    (f : EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ ι)
    (hf : volume (f '' {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Icc (0 : ℝ) 1}) = 1) :
    2 * (Fintype.card ι : ℝ≥0∞) ≤
      surfaceArea (f '' {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Icc (0 : ℝ) 1}) := by
  classical
  rw [← surfaceArea_unitCube]
  let u (p : ι × Bool) : EuclideanSpace ℝ ι := EuclideanSpace.single p.1 (if p.2 then 1 else -1)
  have h1 := unitCube_eq_setOf_inner_le ι
  have hv := volume_unitCube ι
  have hb := isBounded_unitCube ι
  have hinj : Function.Injective u := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h2 := congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) h
    simp only [u, PiLp.single_apply, ite_true] at h2
    by_cases hij : i = j
    · subst hij
      cases a <;> cases b <;> simp at h2 ⊢ <;> norm_num at h2
    · rw [ite_eq_right hij] at h2
      cases a <;> simp at h2
  have ha (x : EuclideanSpace ℝ ι) : ∑ p, ⟪u p, x⟫ ^ 2 = 2 * ‖x‖ ^ 2 := by
    rw [Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u, EuclideanSpace.inner_single_left, two_mul]
  have hsymm (p q : ι × Bool) : ∃ (R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
      (σ : Equiv.Perm (ι × Bool)), (∀ k, R (u k) = u (σ k)) ∧ σ p = q := by
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    let P := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have hP (k : ι) (t : ℝ) : P (EuclideanSpace.single k t) =
        EuclideanSpace.single (Equiv.swap i j k) t :=
      LinearIsometryEquiv.piLpCongrLeft_single _ _ _
    by_cases hab : a = b
    · refine ⟨P, (Equiv.swap i j).prodCongr (Equiv.refl _), fun k ↦ hP _ _, ?_⟩
      simp [hab]
    · refine ⟨P.trans (LinearIsometryEquiv.neg ℝ),
        (Equiv.swap i j).prodCongr ⟨not, not, Bool.not_not, Bool.not_not⟩,
        fun ⟨k, d⟩ ↦ ?_, ?_⟩
      · change -P (EuclideanSpace.single k _) = EuclideanSpace.single (Equiv.swap i j k) _
        rw [hP, ← PiLp.single_neg]
        cases d <;> simp
      · refine Prod.ext (Equiv.swap_apply_left i j) ?_
        change (!a) = b
        cases a <;> cases b <;> simp at hab ⊢
  rw [h1] at hb hv hf ⊢
  exact surfaceArea_le_surfaceArea_affine_image norm_single_ite hinj ha hsymm one_half_pos hb f
    (hf.trans hv.symm)

end TopComb.ConvexSurfaceArea
