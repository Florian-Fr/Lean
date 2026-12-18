module

public import MetricReconstruction.KarcherRiemannian
public import MetricReconstruction.KarcherRipsReconstruction

@[expose] public section

/-!
# Reconstruction using convexity at half the normal radius

Two endpoints at distance less than `R` lie in the convex ball of radius `R / 2` about their
midpoint. This yields a normal ball of radius `R` when the curvature bound excludes conjugate
points. Hinge comparison then uses geodesics in the support ball, which is a convex subset of
the larger normal ball. This gives localization and uniqueness of Karcher means for support
balls of radius `r` when `3 * r / 2` is below the convexity radius and the radius `2 * r` lies
in the comparison hemisphere.
-/

noncomputable section

open Bundle Filter Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal InnerProductSpace Manifold Topology

namespace MetricReconstruction

/-- A positive-radius open ball at the convexity radius is geodesically convex. Each pair of
points is contained in a smaller concentric ball. -/
theorem geodesicallyConvex_ball_of_le_convexityRadius {X : Type*} [PseudoMetricSpace X]
    {s : ℝ} (hρ : ENNReal.ofReal s ≤ convexityRadius X) (p : X) :
    GeodesicallyConvex (ball p s) := by
  intro x hx y hy
  obtain ⟨t, ht, hts⟩ := exists_between (max_lt (mem_ball.mp hx) (mem_ball.mp hy))
  have ht0 := dist_nonneg.trans_lt ((le_max_left _ _).trans_lt ht)
  have hconv := geodesicallyConvex_ball_of_lt_convexityRadius ht0
    ((ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hts, ht0.trans hts⟩).trans_le hρ) p
  obtain ⟨h, hmem⟩ := hconv x (mem_ball.mpr ((le_max_left _ _).trans_lt ht))
    y (mem_ball.mpr ((le_max_right _ _).trans_lt ht))
  exact ⟨h, fun γ hγ τ => ball_subset_ball hts.le (hmem γ hγ τ)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- The exponential map defines a normal domain on a tangent ball when its half-radius is
at most the convexity radius and its radius is at most the spherical conjugate bound. -/
theorem isNormalDomain_ball_of_half_le_convexityRadius {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hR : 0 < R)
    (hρ : ENNReal.ofReal (R / 2) ≤ convexityRadius M)
    (hπ : √κ * R ≤ π) (y : M) :
    IsNormalDomain I M y (ball (0 : TangentSpace I y) R) := by
  have hexp := expDomain_eq_univ_of_completeSpace (I := I) y
  have hconv (p : M) : GeodesicallyConvex (ball p (R / 2)) :=
    geodesicallyConvex_ball_of_le_convexityRadius hρ p
  refine isNormalDomain_ball_of_unique hR hexp ?_ ?_
  · intro v w he hv hw hvr
    let q := riemannianExp I M y v
    let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let p := riemannianExp I M y ((t : ℝ) • v)
    have hseg := isMetricSegment_riemannianExp_smul (I := I) (p := y) (v := v) hv.symm
    have hqy : dist y q = ‖v‖ := hv.symm
    have hpy : y ∈ ball p (R / 2) := by
      have h := hseg.dist_source t
      change dist y p = 1 / 2 * dist y q at h
      rw [hqy] at h
      exact mem_ball.mpr (by linarith)
    have hpq : q ∈ ball p (R / 2) := by
      have h := hseg.dist_eq 1 t
      rw [hseg.target] at h
      change dist q p = |(1 : ℝ) - 1 / 2| * dist y q at h
      rw [hqy] at h
      norm_num at h
      exact mem_ball.mpr (by linarith)
    refine (hconv p).eq_of_riemannianExp_eq hpy hpq rfl hv he.symm ?_
    change ‖w‖ = dist y (riemannianExp I M y v)
    rwa [he]
  · intro v hv
    refine injective_mfderiv_riemannianExp hK (by rw [hexp]; trivial) ?_
    intro hpos
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 => by simp [hv0] at hpos
    have hk := sqrt_pos.2 hκ
    rw [sqrt_mul hκ.le, sqrt_sq hvn.le, one_lt_div (mul_pos hk hvn)]
    exact (mul_lt_mul_of_pos_left hv hk).trans_le hπ

/-- Every Karcher minimizer of a finite law supported in an open ball belongs to that ball
if three halves of the radius is below the convexity radius and twice the radius lies
in the comparison hemisphere. -/
theorem mem_ball_of_karcherMinimizer_of_half_triple_lt_convexityRadius {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r / 2) < convexityRadius M)
    (hrκ : √κ * (2 * r) ≤ π / 2) {μ : FiniteProbability M} {c y : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r)
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) : y ∈ ball c r := by
  have h2 : dist y c < 2 * r := mem_ball_two_mul_of_karcherMinimizer hs hy
  have hr : 0 < r := by linarith [dist_nonneg (x := y) (y := c)]
  by_contra hout
  have hcy : r ≤ dist y c := le_of_not_gt (fun h => hout (mem_ball.mpr h))
  have hk := sqrt_pos.2 hκ
  have h3κ : √κ * (3 * r) < π := by nlinarith [pi_pos]
  have hbound : 3 * r ≤ π / √κ := (le_div_iff₀ hk).mpr (by simpa [mul_comm] using h3κ.le)
  have hexp (p : M) := expDomain_eq_univ_of_completeSpace (I := I) p
  have hconv : GeodesicallyConvex (ball c r) :=
    geodesicallyConvex_ball_of_lt_convexityRadius hr
      ((ENNReal.ofReal_le_ofReal (by linarith : r ≤ 3 * r / 2)).trans_lt hρ) c
  have hsub : ball c r ⊆ ball y (3 * r) := by
    intro x hx
    rw [mem_ball, dist_comm]
    linarith [dist_triangle y c x, mem_ball.mp hx, dist_comm x c]
  have hU := isNormalDomain_ball_of_half_le_convexityRadius hκ hK
    (show 0 < 3 * r by positivity) hρ.le h3κ.le y
  obtain ⟨w, hwc, hwn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (hexp y) c
  have hwB : w ∈ ball (0 : TangentSpace I y) (3 * r) := by
    rw [mem_ball, dist_zero_right, hwn]
    linarith
  have hev : ∀ x ∈ (↑μ.weights.support : Set M), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (riemannianExp I M y (t • w)) x < dist y x := by
    intro x hx
    have hxc : dist c x < r := by rw [dist_comm]; exact hs x hx
    obtain ⟨v, hvx, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (hexp y) x
    have hvB : v ∈ ball (0 : TangentSpace I y) (3 * r) := by
      rw [mem_ball, dist_zero_right, hvn, dist_comm]
      exact hsub (hs x hx)
    have hshort : √κ * dist c x < √κ * ‖w‖ := by
      rw [hwn]
      exact mul_lt_mul_of_pos_left (hxc.trans_le hcy) hk
    have hlong : √κ * ‖w‖ ≤ π / 2 := by
      rw [hwn]
      exact (mul_le_mul_of_nonneg_left h2.le hk.le).trans hrκ
    have hπ : √κ * dist c x ≤ π := by linarith [pi_pos]
    have hhinge := cos_dist_le_modelCos_of_normalBall_of_segment hκ hK hbound hU hwB hvB
      (fun hγ t => hsub (hconv.mem (hwc.symm ▸ mem_ball_self hr) (hvx.symm ▸ hs x hx) hγ t))
      (by rwa [hwc, hvx])
    rw [hwc, hvx] at hhinge
    have hangle : 0 < ⟪w, v⟫_ℝ := by
      refine inner_pos_of_cos_lt_modelCos hκ hlong
        ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hvB) hk).trans h3κ) ?_
      have hcos := strictAntiOn_cos ⟨by positivity, hπ⟩
        ⟨by positivity, by linarith [pi_pos]⟩ hshort
      exact hcos.trans_le hhinge
    filter_upwards [eventually_dist_riemannianExp_smul_lt (hexp y) hangle] with t ht
    rwa [hvx, hvn] at ht
  obtain ⟨t, ht⟩ := ((eventually_all_finite μ.weights.support.finite_toSet).2 hev).exists
  exact (not_lt_of_ge (hy _)) (karcherFun_lt_of_forall_support_dist_lt ht)

variable [MeasurableSpace M] [BorelSpace M]

/-- A finite law in an open ball has a unique Karcher mean under the bounds
`3 * r / 2 < ρ(M)` and `√κ * (2 * r) ≤ π / 2`. -/
theorem existsUnique_karcherMean_riemannian_of_half_triple_lt_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) < convexityRadius M)
    (hrκ : √κ * (2 * r) ≤ π / 2) {μ : FiniteProbability M} {c : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r) :
    ∃! y, IsFrechetBarycenter 2 μ.toMeasure y := by
  have : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨p, hp⟩ := μ.support_nonempty
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp (hs p hp))
  have hρr := (ENNReal.ofReal_le_ofReal (by linarith : r ≤ 3 * r / 2)).trans_lt hρ
  have hconv : GeodesicallyConvex (ball c r) :=
    geodesicallyConvex_ball_of_lt_convexityRadius hr hρr c
  have hmin {y : M} (hy : IsFrechetBarycenter 2 μ.toMeasure y) : y ∈ ball c r :=
    mem_ball_of_karcherMinimizer_of_half_triple_lt_convexityRadius hκ hK hρ hrκ hs
      ((isFrechetBarycenter_two_iff μ y).mp hy)
  obtain ⟨y, hy⟩ := exists_isFrechetBarycenter_two μ
  refine ⟨y, hy, fun z hz => ?_⟩
  refine eq_of_karcherMinimizer_of_forall_support_sq_lt (A := ball c r) ?_
    (hmin hz) (hmin hy) ((isFrechetBarycenter_two_iff μ z).mp hz)
    ((isFrechetBarycenter_two_iff μ y).mp hy)
  intro a ha b hb hab
  obtain ⟨γ, hγ, _⟩ := (hconv a ha b hb).1
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let m := γ t
  have hm : m ∈ ball c r := hconv.mem ha hb hγ t
  have hsub : ball c r ⊆ ball m (2 * r) := by
    intro q hq
    rw [mem_ball, two_mul]
    exact (dist_triangle q c m).trans_lt
      (add_lt_add (mem_ball.mp hq) (by rw [dist_comm]; exact mem_ball.mp hm))
  have hU := isNormalDomain_ball_of_half_le_convexityRadius hκ hK
    (show 0 < 2 * r by positivity)
    (show ENNReal.ofReal ((2 * r) / 2) ≤ convexityRadius M by convert hρr.le using 2; ring)
    (hrκ.trans (by linarith [pi_pos])) m
  exact ⟨m, fun q hq => by
    simpa [dist_comm q] using
      dist_sq_midpoint_lt_of_sectionalCurvatureLE_of_normalBall hκ hK hrκ hconv hsub hU
        (hs q hq) ha hb hab hγ rfl⟩

omit [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem exists_larger_radius {a κ r : ℝ}
    (hρ : ENNReal.ofReal (a * r) < convexityRadius M) (hrκ : √κ * (2 * r) < π / 2) :
    ∃ s > r, ENNReal.ofReal (a * s) < convexityRadius M ∧ √κ * (2 * s) < π / 2 := by
  let U := {t : ℝ | ENNReal.ofReal (a * t) < convexityRadius M} ∩
    {t : ℝ | √κ * (2 * t) < π / 2}
  have hU : IsOpen U := (isOpen_lt
    (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)) continuous_const).inter
    (isOpen_lt (continuous_const.mul (continuous_const.mul continuous_id)) continuous_const)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU r ⟨hρ, hrκ⟩
  refine ⟨r + ε / 2, by linarith, hsub ?_⟩
  rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity : 0 ≤ ε / 2)]
  linarith

private theorem isFrechetBarycenter_two_mem_ball_of_half_triple {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r / 2) < convexityRadius M)
    (hrκ : √κ * (2 * r) ≤ π / 2) {μ : FiniteProbability M} {c y : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r)
    (hy : IsFrechetBarycenter 2 μ.toMeasure y) : y ∈ ball c r :=
  mem_ball_of_karcherMinimizer_of_half_triple_lt_convexityRadius hκ hK hρ hrκ hs
    ((isFrechetBarycenter_two_iff μ y).mp hy)

private theorem isFrechetBarycenter_two_mem_closedBall_of_half_triple {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r / 2) < convexityRadius M)
    (hrκ : √κ * (2 * r) < π / 2) {μ : FiniteProbability M} {c y : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r)
    (hy : IsFrechetBarycenter 2 μ.toMeasure y) : y ∈ closedBall c r := by
  have hρ' : ENNReal.ofReal ((3 / 2 : ℝ) * r) < convexityRadius M := by
    simpa [div_mul_eq_mul_div] using hρ
  obtain ⟨s, hrs, hsρ, hsκ⟩ := exists_larger_radius hρ' hrκ
  by_contra h
  rw [mem_closedBall, not_le] at h
  obtain ⟨t, hrt, hts⟩ := exists_between (lt_min hrs h)
  have htρ : ENNReal.ofReal (3 * t / 2) < convexityRadius M := by
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hsρ
    linarith [hts.trans_le (min_le_left s (dist y c))]
  have htκ : √κ * (2 * t) ≤ π / 2 :=
    (mul_le_mul_of_nonneg_left
      (by linarith [hts.trans_le (min_le_left s (dist y c))]) (sqrt_nonneg _)).trans hsκ.le
  have hyn := isFrechetBarycenter_two_mem_ball_of_half_triple hκ hK htρ htκ
    (fun x hx => mem_ball.mpr ((mem_closedBall.mp (hs x hx)).trans_lt hrt)) hy
  exact (lt_asymm (mem_ball.mp hyn)) (hts.trans_le (min_le_right s (dist y c)))

/-- Open Čech metric thickenings reconstruct at scales with `3 * r / 2` below the
convexity radius and the doubled radius in the comparison hemisphere. -/
theorem karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_lt_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) < convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2) :
    ∃ e : ComplexThickening (cechLt M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  refine karcherHomotopyEquiv_cechLt hr (fun μ => ?_) (fun μ y hy z hz => ?_)
  · obtain ⟨z, hz⟩ := (mem_cechLt.mp μ.2).2
    exact existsUnique_karcherMean_riemannian_of_half_triple_lt_convexityRadius hκ hK hρ hrκ
      (c := z) (fun x hx => by simpa only [mem_ball, dist_comm] using hz x hx)
  · rw [mem_ball, dist_comm]
    exact isFrechetBarycenter_two_mem_ball_of_half_triple hκ hK hρ hrκ (c := z)
      (fun x hx => by simpa only [mem_ball, dist_comm] using hz x hx) hy

/-- Closed Čech metric thickenings reconstruct at scales with `3 * r / 2` below the
convexity radius and the doubled radius strictly below the comparison half-radius. -/
theorem karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_lt_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) < convexityRadius M) (hrκ : √κ * (2 * r) < π / 2) :
    ∃ e : ComplexThickening (cechLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLe hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsGeodesicSpace M := isGeodesicSpace_of_completeSpace I
  refine karcherHomotopyEquiv_cechLe hr (fun μ => ?_) (fun μ y hy z hz => ?_)
  · obtain ⟨z, hz⟩ := (mem_cechLe.mp μ.2).2
    have hρ' : ENNReal.ofReal ((3 / 2 : ℝ) * r) < convexityRadius M := by
      simpa [div_mul_eq_mul_div] using hρ
    obtain ⟨s, hrs, hsρ, hsκ⟩ := exists_larger_radius hρ' hrκ
    exact existsUnique_karcherMean_riemannian_of_half_triple_lt_convexityRadius
      hκ hK (by simpa [div_mul_eq_mul_div] using hsρ) hsκ.le (c := z)
      (fun x hx => by
        have hxz : dist x z ≤ r := by
          simpa only [dist_comm z x] using
            mem_closedBall.mp (closure_ball_subset_closedBall (hz x hx))
        exact mem_ball.mpr (hxz.trans_lt hrs))
  · rw [closure_ball_eq_closedBall_of_isGeodesicSpace y hr, mem_closedBall, dist_comm]
    exact isFrechetBarycenter_two_mem_closedBall_of_half_triple hκ hK hρ hrκ (c := z)
      (fun x hx => by
        simpa only [mem_closedBall, dist_comm z x] using
          mem_closedBall.mp (closure_ball_subset_closedBall (hz x hx))) hy

/-- A cover by open balls gives a Karcher mean reconstruction when three halves of its
radius bound is below the convexity radius and the doubled bound lies in the comparison
hemisphere. -/
theorem karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_lt_convexityRadius
    {ι : Type*} (c : ι → M) (rad : ι → ℝ) {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * R / 2) < convexityRadius M)
    (hRκ : √κ * (2 * R) ≤ π / 2)
    (hrad : ∀ i, rad i ≤ R) (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, (e.invFun x : FiniteProbability M) = FiniteProbability.dirac x := by
  classical
  have : ProperSpace M := properSpace_of_completeSpace I
  have hsing (x : M) : {x} ∈ ballCoverComplex c rad := by
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨Finset.singleton_nonempty x, i, fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hi⟩
  have hD (s : Finset M) (hs : s ∈ ballCoverComplex c rad) (x : M) (hx : x ∈ s)
      (y : M) (hy : y ∈ s) : dist x y ≤ 2 * R := by
    obtain ⟨-, i, hi⟩ := hs
    have hx' := (mem_ball.mp (hi x hx)).le.trans (hrad i)
    have hy' := (mem_ball.mp (hi y hy)).le.trans (hrad i)
    exact (dist_triangle x (c i) y).trans (by rw [dist_comm (c i) y, two_mul]; exact add_le_add hx' hy')
  have hscale (i : ι) :
      ENNReal.ofReal (3 * rad i / 2) < convexityRadius M ∧ √κ * (2 * rad i) ≤ π / 2 :=
    ⟨(ENNReal.ofReal_le_ofReal (by linarith [hrad i])).trans_lt hρ,
      (mul_le_mul_of_nonneg_left (by linarith [hrad i]) (sqrt_nonneg _)).trans hRκ⟩
  have hunique (μ : ComplexThickening (ballCoverComplex c rad)) :
      ∃! y, IsFrechetBarycenter 2 μ.1.toMeasure y := by
    obtain ⟨-, i, hi⟩ := μ.2
    exact existsUnique_karcherMean_riemannian_of_half_triple_lt_convexityRadius hκ hK
      (hscale i).1 (hscale i).2 hi
  have hface (μ : ComplexThickening (ballCoverComplex c rad)) (y : M)
      (hy : IsFrechetBarycenter 2 μ.1.toMeasure y) :
      μ.1.weights.support ∪ {y} ∈ ballCoverComplex c rad := by
    obtain ⟨hs, i, hi⟩ := μ.2
    refine ⟨hs.mono Finset.subset_union_left, i, fun x hx => ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hi x hx
    · rw [Finset.mem_singleton.mp hx]
      exact isFrechetBarycenter_two_mem_ball_of_half_triple hκ hK
        (hscale i).1 (hscale i).2 hi hy
  obtain ⟨e, he, hi⟩ := exists_karcher_homotopyEquiv_of_face _ hsing hD hunique hface
  exact ⟨e, he, fun x => congrArg Subtype.val (hi x)⟩

/-- Closed Vietoris–Rips metric thickenings reconstruct below the convexity radius when
the doubled scale is strictly below the comparison half-radius. -/
theorem karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_lt_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 ≤ r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * (2 * r) < π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨s, hrs, hsρ, hsκ⟩ := exists_larger_radius (a := 1) (by simpa using hρ) hrκ
  have hscale {t : ℝ} (ht : t ≤ s) :
      ENNReal.ofReal t < convexityRadius M ∧ √κ * (2 * t) ≤ π / 2 :=
    ⟨(ENNReal.ofReal_le_ofReal ht).trans_lt (by simpa using hsρ),
      (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)).trans hsκ.le⟩
  refine karcherHomotopyEquiv_vietorisRipsLe hr (fun μ => ?_) (fun μ y hy x hx => ?_)
  · exact existsUnique_karcherMean_riemannian_of_support_diam_lt hκ (hr.trans_lt hrs) hK
      (hscale le_rfl).1 (hscale le_rfl).2
      (fun a ha b hb => (μ.2.2 a ha b hb).trans_lt hrs)
  · rw [dist_comm]
    by_contra h
    rw [not_le] at h
    obtain ⟨t, hrt, hts⟩ := exists_between (lt_min hrs h)
    have hs' := hscale (hts.trans_le (min_le_left s (dist y x))).le
    have hloc := mem_ball_of_karcherMinimizer_of_support_diam_lt hκ hK hs'.1 hs'.2
      (fun a ha b hb => (μ.2.2 a ha b hb).trans_lt hrt) hx
      ((isFrechetBarycenter_two_iff μ.1 y).mp hy)
    exact (lt_asymm (mem_ball.mp hloc)) (hts.trans_le (min_le_right s (dist y x)))

end MetricReconstruction
