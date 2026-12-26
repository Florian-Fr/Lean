module

public import TopComb.MetricCones.Overview

/-!
# Chapter 3, Section 6: direct products

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.6.1, pp. 87–90.

The direct product of the metric spaces `X` and `Y` is `WithLp 2 (X × Y)`. The product with respect
to a norm `N` of the plane is `TopComb.MetricCones.NormProd N X Y`; here `N` is monotone on the
nonnegative vectors, in each variable. Strictly intrinsic metrics with finite distances are the
geodesic spaces (`IsGeodesicSpace`), and `IsGeodesicSegment` are the shortest paths on `[0, 1]` with
constant speed.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
open scoped ENNReal Topology

namespace MetricGeometry

variable {X Y : Type*}

/-- **The product metric** (p. 88): `d² = d_X² + d_Y²`. -/
theorem product_metric [PseudoMetricSpace X] [PseudoMetricSpace Y] (z₁ z₂ : WithLp 2 (X × Y)) :
    dist z₁ z₂ = √(dist z₁.fst z₂.fst ^ 2 + dist z₁.snd z₂.snd ^ 2) := by
  rw [← TopComb.SplittingTheorem.prod_dist_sq, Real.sqrt_sq dist_nonneg]

/-- **Proposition 3.6.1** (p. 88): the direct product of two strictly intrinsic metrics is strictly
intrinsic, and the direct product of two length spaces is a length space. -/
theorem proposition_3_6_1 [MetricSpace X] [MetricSpace Y] :
    (IsGeodesicSpace X → IsGeodesicSpace Y → IsGeodesicSpace (WithLp 2 (X × Y))) ∧
      (IsLengthSpace X → IsLengthSpace Y → IsLengthSpace (WithLp 2 (X × Y))) :=
  ⟨fun _ _ => TopComb.SplittingTheorem.isGeodesicSpace_prod, fun _ _ => inferInstance⟩

/-- **After Exercise 3.6.2** (p. 88): the fibres of the direct product are isometric to the
factors. -/
theorem product_fibres [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    (∀ y : Y, Isometry fun x : X => WithLp.toLp 2 (x, y)) ∧
      ∀ x : X, Isometry fun y : Y => WithLp.toLp 2 (x, y) :=
  ⟨TopComb.SplittingTheorem.isometry_toLp_mk_right, TopComb.SplittingTheorem.isometry_toLp_mk_left⟩

/-- **After Exercise 3.6.2** (pp. 88–89): the maps `(x, y) ↦ (I_X x, I_Y y)` for isometries `I_X`,
`I_Y` embed the product of the isometry groups in the isometry group of the direct product. -/
theorem product_isometries [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [Nonempty X] [Nonempty Y] :
    ∃ F : (X ≃ᵢ X) × (Y ≃ᵢ Y) →* (WithLp 2 (X × Y) ≃ᵢ WithLp 2 (X × Y)), Function.Injective F ∧
      ∀ e x y, F e (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (e.1 x, e.2 y) :=
  ⟨prodIsometryHom X Y, prodIsometryHom_injective, prodIsometryHom_apply⟩

/-- **Remark 3.6.3** (p. 89), the sum of the metrics: it is a metric on the product, the fibres are
isometric to the factors, products of isometries are isometries, and products of length spaces and
of strictly intrinsic spaces are of the same kind. -/
theorem remark_3_6_3_sum [MetricSpace X] [MetricSpace Y] :
    (∀ p q : NormProd .sum X Y, dist p q = dist p.fst q.fst + dist p.snd q.snd) ∧
      (∀ y : Y, Isometry fun x : X => NormProd.mk .sum x y) ∧
      (∀ x : X, Isometry fun y : Y => NormProd.mk .sum x y) ∧
      (∀ (e : X ≃ᵢ X) (e' : Y ≃ᵢ Y), ∃ F : NormProd .sum X Y ≃ᵢ NormProd .sum X Y,
        ∀ x y, F (.mk _ x y) = .mk _ (e x) (e' y)) ∧
      (IsGeodesicSpace X → IsGeodesicSpace Y → IsGeodesicSpace (NormProd .sum X Y)) ∧
      (IsLengthSpace X → IsLengthSpace Y → IsLengthSpace (NormProd .sum X Y)) :=
  ⟨NormProd.dist_sum,
    NormProd.isometry_mk_left (by rw [MonotoneNorm.sum_nrm zero_le_one le_rfl, add_zero]),
    NormProd.isometry_mk_right (by rw [MonotoneNorm.sum_nrm le_rfl zero_le_one, zero_add]),
    fun e e' => ⟨NormProd.isometryEquiv _ e e', NormProd.isometryEquiv_mk e e'⟩,
    fun _ _ => inferInstance, fun _ _ => inferInstance⟩

/-- **Remark 3.6.3** (p. 89), a general monotone norm `N`: the distance `N (d_X, d_Y)` is a metric
that induces the product topology, products of isometries are isometries, and products of length
spaces and of strictly intrinsic spaces are of the same kind. -/
theorem remark_3_6_3_norm (N : MonotoneNorm) [MetricSpace X] [MetricSpace Y] :
    (∀ p q : NormProd N X Y, dist p q = N.nrm (dist p.fst q.fst) (dist p.snd q.snd)) ∧
      (∃ h : NormProd N X Y ≃ₜ X × Y, ∀ p, h p = (p.fst, p.snd)) ∧
      (∀ (e : X ≃ᵢ X) (e' : Y ≃ᵢ Y), ∃ F : NormProd N X Y ≃ᵢ NormProd N X Y,
        ∀ x y, F (.mk _ x y) = .mk _ (e x) (e' y)) ∧
      (IsGeodesicSpace X → IsGeodesicSpace Y → IsGeodesicSpace (NormProd N X Y)) ∧
      (IsLengthSpace X → IsLengthSpace Y → IsLengthSpace (NormProd N X Y)) :=
  ⟨NormProd.dist_def, ⟨NormProd.homeomorph N X Y, fun _ => rfl⟩,
    fun e e' => ⟨NormProd.isometryEquiv _ e e', NormProd.isometryEquiv_mk e e'⟩,
    fun _ _ => inferInstance, fun _ _ => inferInstance⟩

/-- **Remark 3.6.3** (p. 89): monotony of the norm is necessary. If `N (d_X, d_Y)` satisfies the
triangle inequality for the product of two planes, then `N` is monotone on the nonnegative
vectors. -/
theorem remark_3_6_3_necessary (N : Seminorm ℝ (ℝ × ℝ))
    (h : ∀ x x' x'' y y' y'' : ℂ, N (dist x x'', dist y y'') ≤
      N (dist x x', dist y y') + N (dist x' x'', dist y' y'')) {a a' b b' : ℝ} (ha : 0 ≤ a)
    (haa' : a ≤ a') (hb : 0 ≤ b) (hbb' : b ≤ b') : N (a, b) ≤ N (a', b') :=
  isMonotone_of_triangle N h ha haa' hb hbb'

/-- **Lemma 3.6.4** (p. 89) for shortest paths: a path on an interval is a shortest path with
constant speed if and only if both components are shortest paths with constant speeds. -/
theorem lemma_3_6_4_shortest [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {γ : ℝ → WithLp 2 (X × Y)} {I : Set ℝ} (hI : I.OrdConnected) :
    (∃ v, IsShortestWithSpeed v γ I) ↔ (∃ v₁, IsShortestWithSpeed v₁ (fun t => (γ t).fst) I) ∧
      ∃ v₂, IsShortestWithSpeed v₂ (fun t => (γ t).snd) I :=
  exists_isShortestWithSpeed_prod_iff hI

/-- **Lemma 3.6.4** (p. 89) for geodesics: a path on an interval is a geodesic with constant speed
if and only if both components are geodesics with constant speeds. -/
theorem lemma_3_6_4_geodesic [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {γ : ℝ → WithLp 2 (X × Y)} {I : Set ℝ} (hI : I.OrdConnected) :
    (∃ v, IsGeodesicWithSpeed v γ I) ↔ (∃ v₁, IsGeodesicWithSpeed v₁ (fun t => (γ t).fst) I) ∧
      ∃ v₂, IsGeodesicWithSpeed v₂ (fun t => (γ t).snd) I :=
  exists_isGeodesicWithSpeed_prod_iff hI

/-- **After Lemma 3.6.4** (p. 89): the components of a shortest curve are shortest curves, for every
parametrization. -/
theorem lemma_3_6_4_projections [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {γ : ℝ → WithLp 2 (X × Y)} {a b : ℝ} (hab : a ≤ b)
    (h : eVariationOn γ (Icc a b) = edist (γ a) (γ b)) :
    eVariationOn (fun t => (γ t).fst) (Icc a b) = edist (γ a).fst (γ b).fst ∧
      eVariationOn (fun t => (γ t).snd) (Icc a b) = edist (γ a).snd (γ b).snd :=
  ⟨eVariationOn_fst_of_shortest hab h, eVariationOn_snd_of_shortest hab h⟩

/-- **Definition 3.6.5** (p. 89): a set is convex if the restricted metric is strictly intrinsic and
finite. -/
theorem definition_3_6_5 [PseudoEMetricSpace X] (A : Set X) :
    IsMetricallyConvex A ↔ IsStrictlyIntrinsic A ∧ ∀ x ∈ A, ∀ y ∈ A, edist x y ≠ ∞ := Iff.rfl

/-- **After Definition 3.6.5** (p. 90): a set is convex if and only if each two of its points are
joined by a shortest path that lies in the set. -/
theorem definition_3_6_5_iff [PseudoEMetricSpace X] (A : Set X) :
    IsMetricallyConvex A ↔ ∀ x ∈ A, ∀ y ∈ A, edist x y ≠ ∞ ∧
      ∃ γ : ℝ → X, IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) A ∧
        eVariationOn γ (Icc 0 1) = edist x y :=
  isMetricallyConvex_iff

/-- **Definition 3.6.6** and **Exercise 3.6.7** (p. 90): a set is locally convex if every point has
a neighbourhood in the set whose points are joined by curves in the set with length equal to the
distance. -/
theorem definition_3_6_6 [PseudoEMetricSpace X] (A : Set X) :
    IsLocallyMetricallyConvex A ↔ ∀ x ∈ A, ∃ U ∈ 𝓝[A] x, ∀ y ∈ U ∩ A, ∀ z ∈ U ∩ A,
      ∃ γ : ℝ → X, IsCurveJoining γ y z ∧ MapsTo γ (Icc 0 1) A ∧
        eVariationOn γ (Icc 0 1) = edist y z := Iff.rfl

/-- **Exercise 3.6.7** (p. 90): in every metric space convex sets are locally convex; in a strictly
intrinsic space open sets are locally convex. -/
theorem exercise_3_6_7 [PseudoEMetricSpace X] {A : Set X} :
    (IsMetricallyConvex A → IsLocallyMetricallyConvex A) ∧
      (IsStrictlyIntrinsic X → IsOpen A → IsLocallyMetricallyConvex A) :=
  ⟨fun h => h.isLocallyMetricallyConvex, fun _ h => isLocallyMetricallyConvex_of_isOpen h⟩

/-- **Lemma 3.6.9** and **Exercise 3.6.10** (p. 90): the image of a strictly intrinsic space with
finite distances under a distance preserving map is convex. -/
theorem lemma_3_6_9 [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [IsStrictlyIntrinsic X]
    (hX : ∀ x x' : X, edist x x' ≠ ∞) {F : X → Y} (hF : Isometry F) :
    IsMetricallyConvex (range F) :=
  isMetricallyConvex_range hX hF

/-- **Proposition 3.6.11** (p. 90): the product of the images of two shortest paths, parametrized by
arc length, is convex and isometric to a Euclidean rectangle. -/
theorem proposition_3_6_11 [MetricSpace X] [MetricSpace Y] {a b c d : ℝ} {α : ℝ → X} {β : ℝ → Y}
    (hα : IsShortestOn α (Icc a b)) (hβ : IsShortestOn β (Icc c d)) :
    IsMetricallyConvex {z : WithLp 2 (X × Y) | z.fst ∈ α '' Icc a b ∧ z.snd ∈ β '' Icc c d} ∧
      Nonempty (rectangle a b c d ≃ᵢ
        {z : WithLp 2 (X × Y) | z.fst ∈ α '' Icc a b ∧ z.snd ∈ β '' Icc c d}) :=
  ⟨isMetricallyConvex_prod_paths hα hβ, let ⟨e, _⟩ := exists_rectangle_equiv hα hβ; ⟨e⟩⟩

end MetricGeometry
