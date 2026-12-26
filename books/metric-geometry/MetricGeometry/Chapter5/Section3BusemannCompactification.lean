module

public import TopComb.IdealBoundary.DiscModel
public import TopComb.IdealBoundary.EuclideanSpaces
public import TopComb.IdealBoundary.FreeGroups
public import TopComb.IdealBoundary.Strip
import Mathlib.Tactic.Linarith
import TopComb.LengthSpaces.HopfRinow

/-!
# Chapter 5, Section 3: the Busemann compactification

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.3.3, pp. 171, 172. The
function `normalizedDist y x` is `z ↦ d(x, z) - d(x, y)`. The **Busemann compactification**
`busemannCompactification y` is the closure of the set of these functions in the space `C(X, ℝ)`
with the topology of uniform convergence on compact sets, and the **Busemann boundary**
`busemannBoundary y` consists of the functions in the closure that are not of this form.
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.HadamardSpaces TopComb.HyperbolicPlane TopComb.IdealBoundary
  TopComb.LengthSpaces TopComb.MetricConvergence Topology
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace MetricGeometry

/-! ### The general construction -/

/-- The map `x ↦ d(x, ·)` is an isometry for the supremum distance of functions (p. 171). -/
theorem statement_isometric_embedding {X : Type*} [PseudoMetricSpace X] (x x' : X) :
    IsGreatest (range fun z ↦ |dist x z - dist x' z|) (dist x x') := by
  refine ⟨⟨x', by simp⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact abs_dist_sub_le x x' z

/-- **Normalized distance functions** (p. 171): `d_x(z) = d(x, z) - d(x, y)` is a Lipschitz function
with the constant `1` that vanishes at `y`, and the supremum distance of `d_x` and `d_x'` lies
between `d(x, x')` and `2 d(x, x')`. -/
theorem statement_normalizedDist {X : Type*} [PseudoMetricSpace X] (y x x' : X) :
    LipschitzWith 1 (normalizedDist y x) ∧ normalizedDist y x y = 0 ∧
      (∃ z, dist x x' ≤ |normalizedDist y x z - normalizedDist y x' z|) ∧
      ∀ z, |normalizedDist y x z - normalizedDist y x' z| ≤ 2 * dist x x' := by
  refine ⟨lipschitzWith_normalizedDist y x, sub_self _, ?_, fun z ↦ ?_⟩
  · simp only [normalizedDist_apply]
    rcases le_total (dist x y) (dist x' y) with h | h
    · refine ⟨x', ?_⟩
      rw [dist_self]
      exact le_trans (by linarith) (le_abs_self _)
    · refine ⟨x, ?_⟩
      rw [dist_self, abs_sub_comm, dist_comm x' x]
      exact le_trans (by linarith) (le_abs_self _)
  · simp only [normalizedDist_apply]
    have h1 := abs_le.1 (abs_dist_sub_le x x' z)
    have h2 := abs_le.1 (abs_dist_sub_le x x' y)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- In a complete space a limit of normalized distance functions that is uniform on the whole space
is again a normalized distance function. So the closure for the supremum distance adds no points,
and the compactification uses the uniform convergence on compact sets. -/
theorem statement_uniform_limit {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] {y : X}
    {x : ℕ → X} {f : X → ℝ} (h : TendstoUniformly (fun n ↦ ⇑(normalizedDist y (x n))) f atTop) :
    ∃ a, f = normalizedDist y a := by
  have hc : CauchySeq x := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 h (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨z, hz⟩ := (statement_normalizedDist y (x n) (x N)).2.2.1
    have h1 := hN n hn z
    have h2 := hN N le_rfl z
    rw [← Real.dist_eq] at hz
    linarith [dist_triangle_left (normalizedDist y (x n) z) (normalizedDist y (x N) z) (f z)]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, funext fun z ↦ tendsto_nhds_unique (h.tendsto_at z) ?_⟩
  exact (ha.dist tendsto_const_nhds).sub (ha.dist tendsto_const_nhds)

/-- **The Busemann compactification** (pp. 171, 172) of a complete locally compact length space `X`
with a reference point `y` is a compact space. It contains `X` as an open dense subset. The
functions of the Busemann boundary, the *Busemann functions*, are the limits, uniform on compact
sets, of the normalized distance functions of sequences that tend to infinity. -/
theorem statement_busemann_compactification {X : Type*} [MetricSpace X] [IsLengthSpace X]
    [CompleteSpace X] [LocallyCompactSpace X] (y : X) :
    CompactSpace (busemannCompactification y) ∧ IsOpenEmbedding (toCompactification y) ∧
      DenseRange (toCompactification y) ∧
      ∀ f : C(X, ℝ), f ∈ busemannBoundary y ↔ ∃ x : ℕ → X,
        Tendsto (fun n ↦ dist y (x n)) atTop atTop ∧
        ∀ K, IsCompact K → TendstoUniformlyOn (fun n ↦ ⇑(normalizedDist y (x n))) f atTop K := by
  have : ProperSpace X := properSpace_of_completeSpace
  have : IsGeodesicSpace X := isGeodesicSpace_of_completeSpace
  refine ⟨inferInstance, isOpenEmbedding_toCompactification y, denseRange_toCompactification y,
    fun f ↦ ?_⟩
  simp only [mem_busemannBoundary_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]

/-! ### Exercise 5.3.31 -/

/-- **Exercise 5.3.31, part 1** (p. 172), for the Euclidean plane, and in general for a Euclidean
space `E` of finite dimension: the Busemann boundary is homeomorphic to the unit sphere of `E`, in
the case of the plane to a circle. The unit vector `v` corresponds to the linear function
`p ↦ -⟪p - y, v⟫`. -/
theorem exercise_5_3_31_1_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (y : E) : ∃ φ : sphere (0 : E) 1 ≃ₜ busemannBoundary y,
      ∀ (v : sphere (0 : E) 1) (p : E), (φ v : C(E, ℝ)) p = -⟪p - y, (v : E)⟫ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine ⟨(sphereHomeomorphIdealBoundary E).trans (idealBoundaryHomeomorph y), fun v p ↦ ?_⟩
  have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  rw [Homeomorph.trans_apply, coe_idealBoundaryHomeomorph, sphereHomeomorphIdealBoundary_apply y v,
    Bordification.horofunction_rayEnd, busemannMap_apply, busemann_add_smul y hv,
    busemann_add_smul y hv, sub_self, inner_zero_left, neg_zero, sub_zero]

/-- **Exercise 5.3.31, part 1** (p. 172), for a free group with finitely many generators and the
word metric of these generators: the Busemann boundary is homeomorphic to the space of infinite
reduced words `w` in the generators and their inverses. The function of `w` has at the element `g`
the value `d(wₙ, g) - n`, where `wₙ` is the prefix with `n` letters, for every `n` that is at least
the length of `g`. -/
theorem exercise_5_3_31_1_freeGroup (α : Type*) [Finite α] [DecidableEq α] :
    ∃ φ : InfiniteWord α ≃ₜ busemannBoundary (.ofGroup 1 : FreeGroupSpace α),
      ∀ (w : InfiniteWord α) (g : FreeGroupSpace α) (n : ℕ), g.length ≤ n →
        (φ w : C(FreeGroupSpace α, ℝ)) g = dist (FreeGroupSpace.ofWord (w.take n)) g - n :=
  ⟨FreeGroupSpace.infiniteWordHomeomorph α,
    fun w _ _ hn ↦ FreeGroupSpace.wordHorofunction_eq w hn⟩

/-- **Exercise 5.3.31, part 2** (p. 172): the Busemann function of a ray, normalized to vanish at
`y`, belongs to the Busemann boundary; it is the limit of the normalized distance functions of the
points of the ray. This holds in all complete locally compact length spaces, in particular in the
hyperbolic plane. -/
theorem exercise_5_3_31_2 {X : Type*} [MetricSpace X] [IsLengthSpace X] [CompleteSpace X]
    [LocallyCompactSpace X] {γ : ℝ≥0 → X} (hγ : Isometry γ) (y : X) :
    ∃ f ∈ busemannBoundary y, (∀ p, f p = busemann γ p - busemann γ y) ∧
      ∀ K, IsCompact K →
        TendstoUniformlyOn (fun t ↦ ⇑(normalizedDist y (γ t))) f atTop K := by
  have : ProperSpace X := properSpace_of_completeSpace
  have : IsGeodesicSpace X := isGeodesicSpace_of_completeSpace
  exact ⟨busemannMap hγ y, busemannMap_mem_busemannBoundary hγ y, fun _ ↦ rfl,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      (tendsto_normalizedDist_ray hγ y)⟩

/-- **Exercise 5.3.31, part 3** (p. 172): the Busemann compactification of the hyperbolic plane is
its compactification by the unit circle. The homeomorphism onto the closed unit disc is the
inclusion on the points of the plane, and it maps the Busemann function of a ray to the end point of
this ray in the unit circle. -/
theorem exercise_5_3_31_3 (y : ScaledSpace 2 PoincareDisc) :
    ∃ φ : busemannCompactification y ≃ₜ closedBall (0 : ℂ) 1,
      (∀ x, (φ (toCompactification y x) : ℂ) = discCoe x) ∧
      ∀ (γ : ℝ≥0 → ScaledSpace 2 PoincareDisc) (_ : Isometry γ) (f : busemannCompactification y),
        (∀ p, (f : C(ScaledSpace 2 PoincareDisc, ℝ)) p = busemann γ p - busemann γ y) →
          Tendsto (fun t ↦ discCoe (γ t)) atTop (𝓝 (φ f : ℂ)) := by
  refine ⟨(Bordification.busemannHomeomorph y).symm.trans closedBallHomeomorph, fun x ↦ ?_,
    fun γ hγ f hf ↦ ?_⟩
  · rw [Homeomorph.trans_apply, ← Bordification.busemannHomeomorph_point,
      Homeomorph.symm_apply_apply, coe_closedBallHomeomorph, toClosedBall_point]
  · have h1 : f = Bordification.busemannHomeomorph y (.ideal (rayEnd hγ)) := by
      refine Subtype.ext (ContinuousMap.ext fun p ↦ ?_)
      rw [Bordification.coe_busemannHomeomorph, Bordification.horofunction_rayEnd, hf,
        busemannMap_apply]
    rw [h1, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, coe_closedBallHomeomorph,
      toClosedBall_ideal]
    exact tendsto_discCoe_ray hγ

/-- **The ray boundary** (p. 172): for the hyperbolic plane, and for every locally compact Hadamard
space, the set of classes of asymptotic rays, with the topology of locally uniform convergence of
the rays from a point `y`, coincides with the Busemann boundary. The class of a ray corresponds to
its normalized Busemann function. -/
theorem statement_ray_boundary {X : Type*} [MetricSpace X] [IsCATZeroSpace X] [CompleteSpace X]
    [LocallyCompactSpace X] (y : X) :
    (∀ (ξ : ℕ → IdealBoundary X) (η : IdealBoundary X), Tendsto ξ atTop (𝓝 η) ↔
      TendstoLocallyUniformly (fun n ↦ idealRay y (ξ n)) (idealRay y η) atTop) ∧
    ∃ φ : IdealBoundary X ≃ₜ busemannBoundary y, ∀ (γ : ℝ≥0 → X) (hγ : Isometry γ) (p : X),
      (φ (rayEnd hγ) : C(X, ℝ)) p = busemann γ p - busemann γ y := by
  have : ProperSpace X := properSpace_of_completeSpace
  refine ⟨fun ξ η ↦ tendsto_iff_tendstoLocallyUniformly_idealRay y, idealBoundaryHomeomorph y,
    fun γ hγ p ↦ ?_⟩
  rw [coe_idealBoundaryHomeomorph, Bordification.horofunction_rayEnd, busemannMap_apply]

/-- **Exercise 5.3.31, part 4** (p. 172): the strip `ℝ × [0, 1]` with the distance
`|x - x'| + |s - s'|` is a complete locally compact length space. It has exactly two classes of
asymptotic rays, but uncountably many functions belong to its Busemann boundary. -/
theorem exercise_5_3_31_4 : IsLengthSpace Strip ∧ CompleteSpace Strip ∧ LocallyCompactSpace Strip ∧
    Nat.card (IdealBoundary Strip) = 2 ∧ ¬ (busemannBoundary (Strip.mk 0 0)).Countable ∧
    IsEmpty (IdealBoundary Strip ≃ busemannBoundary (Strip.mk 0 0)) :=
  ⟨inferInstance, inferInstance, inferInstance, Strip.natCard_idealBoundary,
    Strip.not_countable_busemannBoundary, Strip.isEmpty_equiv⟩

end MetricGeometry
