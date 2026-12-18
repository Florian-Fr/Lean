module

public import MetricReconstruction.KarcherSupportRange

@[expose] public section

/-!
# Karcher reconstruction at the boundary of the comparison range

For a law with support diameter at most `r`, the squared-distance energy at a support
point is strictly less than `r²` when `r > 0`. A global minimizer is therefore within `r`
of an atom. Shifting that atom slightly toward another one places the support in an open
ball of radius `r` which still contains the minimizer. Radial comparison in a normal ball
then localizes the minimizer to each atom's closed ball.

Any two distinct minimizers are at distance less than `2 * r`, by localization and the
strict energy bound. Distance comparison along the two sides from an atom to the
minimizers gives the strict midpoint inequality for uniqueness.
-/

noncomputable section

open Bundle Filter Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal InnerProductSpace Manifold Topology

namespace MetricReconstruction

private theorem inner_pos_of_cos_le_modelCos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {κ : ℝ} (hκ : 0 < κ) {w v : V}
    (hw : √κ * ‖w‖ < π / 2) (hv : √κ * ‖v‖ < π) (hv0 : v ≠ 0)
    (hcos : cos (√κ * ‖w‖) ≤ modelCos κ w v) : 0 < ⟪w, v⟫_ℝ := by
  have hc : 0 < cos (√κ * ‖w‖) :=
    cos_pos_of_mem_Ioo ⟨by linarith [show 0 ≤ √κ * ‖w‖ by positivity, pi_pos], hw⟩
  have hsin (z : V) (hz : √κ * ‖z‖ < π) : 0 ≤ curvatureSine κ ‖z‖ / ‖z‖ := by
    rw [curvatureSine_of_pos hκ]
    exact div_nonneg (div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) hz.le)
      (sqrt_nonneg _)) (norm_nonneg _)
  by_contra! hn
  have hi : ⟪modelVec κ w, modelVec κ v⟫_ℝ ≤ 0 := by
    simp only [modelVec]
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (hsin w (by linarith [pi_pos]))
      (mul_nonpos_of_nonneg_of_nonpos (hsin v hv) hn)
  have hvcos : cos (√κ * ‖v‖) < 1 := by
    simpa only [cos_zero] using
      cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl hv.le
        (mul_pos (sqrt_pos.mpr hκ) (norm_pos_iff.mpr hv0))
  rw [modelCos, curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ] at hcos
  have hprod := mul_lt_mul_of_pos_left hvcos hc
  linarith [mul_nonpos_of_nonneg_of_nonpos hκ.le hi]

private theorem modelCos_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (κ : ℝ) (w v : V) : modelCos κ w v = modelCos κ v w := by
  rw [modelCos, modelCos, mul_comm (curvatureCosine κ ‖w‖), real_inner_comm]

section Energy

variable {X : Type*} [MetricSpace X]

private theorem karcherFun_lt_radius_sq_of_mem_support {μ : FiniteProbability X} {r : ℝ}
    (hr : 0 < r) {a : X} (ha : a ∈ μ.weights.support)
    (hd : ∀ x ∈ μ.weights.support, dist a x ≤ r) : karcherFun μ a < r ^ 2 := by
  rw [← μ.linearExt_const (r ^ 2)]
  unfold karcherFun FiniteProbability.linearExt Finsupp.sum
  refine Finset.sum_lt_sum (fun x hx => ?_) ⟨a, ha, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hd x hx) _) (μ.nonneg x)
  · have hpos : 0 < μ.weights a :=
      lt_of_le_of_ne (μ.nonneg _) (Finsupp.mem_support_iff.mp ha).symm
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

private theorem exists_atom_dist_lt_of_karcherFun_lt {μ : FiniteProbability X} {r : ℝ} {y : X}
    (hr : 0 ≤ r) (hF : karcherFun μ y < r ^ 2) :
    ∃ a ∈ μ.weights.support, dist y a < r := by
  by_contra! h
  apply hF.not_ge
  rw [karcherFun, ← μ.linearExt_const (r ^ 2)]
  exact μ.linearExt_mono fun x hx => pow_le_pow_left₀ hr (h x hx) _

private theorem karcherMinimizer_eq_atom_of_support_singleton {μ : FiniteProbability X}
    {a y : X} (ha : μ.weights.support = {a})
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) : y = a := by
  have hd : μ = FiniteProbability.dirac a := by
    have h := (Convexity.StdSimplex.support_weights_eq_singleton (w := μ.toStdSimplex)).mp ha
    change μ = ⟨Convexity.StdSimplex.single a⟩
    rw [← h]
  have h := hy a
  simp only [hd, karcherFun, FiniteProbability.linearExt_dirac, dist_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := y) (y := a)])

end Energy

private theorem segment_mem_ball_of_dist_add_le {X : Type*} [PseudoMetricSpace X]
    {y c x : X} {r R : ℝ} (hr : 0 < r) (hyc : dist y c + r ≤ R)
    (hcx : dist c x ≤ r) (hx : x ∈ ball y R)
    {δ : unitInterval → X} (hδ : IsMetricSegment δ c x) (t : unitInterval) :
    δ t ∈ ball y R := by
  by_cases ht : t = 1
  · rwa [ht, hδ.target]
  · have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
    have hdist := hδ.dist_source t
    have hle := mul_le_mul_of_nonneg_left hcx t.2.1
    rw [mem_ball, dist_comm]
    linarith [dist_triangle y c (δ t), mul_lt_mul_of_pos_right ht' hr]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem normalBall_two_mul {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2) (y : M) :
    IsNormalDomain I M y (ball (0 : TangentSpace I y) (2 * r)) :=
  isNormalDomain_ball_of_half_le_convexityRadius hκ hK (by positivity)
    (by convert hρ using 2; ring) (hrκ.trans (by linarith [pi_pos])) y

/-- A finite set of diameter at most a positive scale `r`, with two distinct points, fits in
an open ball of radius `r` whose center is arbitrarily close to any point of the set. -/
theorem exists_subset_ball_near_point_of_diam_le {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2)
    {A : Set M} (hA : A.Finite)
    (hd : ∀ a ∈ A, ∀ x ∈ A, dist a x ≤ r) {a b : M}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) {U : Set M} (hU : U ∈ 𝓝 a) :
    ∃ z ∈ U, A ⊆ ball z r := by
  have hnormal := normalBall_two_mul hκ hr hK hρ hrκ a
  have hexp := expDomain_eq_univ_of_completeSpace (I := I) a
  obtain ⟨v, hvb, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp b
  have hv0 : v ≠ 0 := by rintro rfl; exact hab (by simpa using hvb)
  have hk := sqrt_pos.mpr hκ
  have hbound : 2 * r ≤ π / √κ := by
    apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    linarith [pi_pos]
  have hvB : v ∈ ball (0 : TangentSpace I a) (2 * r) := by
    rw [mem_ball_zero_iff, hvn]
    exact (hd a ha b hb).trans_lt (by linarith)
  have hcont : Continuous fun t : ℝ => riemannianExp I M a (t • v) := by
    have hE : Continuous (riemannianExp I M a) := by
      rw [← continuousOn_univ, ← hexp]
      exact continuousOn_riemannianExp a
    exact hE.comp (continuous_id.smul continuous_const)
  have hs (x : M) (hx : x ∈ A) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), x ∈ ball (riemannianExp I M a (t • v)) r := by
    rcases (hd a ha x hx).lt_or_eq with hlt | heq
    · have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), dist x (riemannianExp I M a (t • v)) < r :=
        ((continuous_const.dist hcont).continuousAt.eventually (gt_mem_nhds
          (by simpa [dist_comm] using hlt)))
      exact nhdsWithin_le_nhds hnear
    · obtain ⟨w, hwx, hwn⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp x
      have hwB : w ∈ ball (0 : TangentSpace I a) (2 * r) := by
        rw [mem_ball_zero_iff, hwn, heq]
        linarith
      have hstay {δ : unitInterval → M} (hδ : IsMetricSegment δ b x) (t : unitInterval) :
          δ t ∈ ball a (2 * r) :=
        segment_mem_ball_of_dist_add_le hr
          (by linarith [hd a ha b hb]) (hd b hb x hx)
          (by rw [mem_ball, dist_comm, heq]; linarith) hδ t
      have hπ : √κ * dist b x ≤ π := by
        have := mul_le_mul_of_nonneg_left (hd b hb x hx) hk.le
        nlinarith [pi_pos]
      have hh := cos_dist_le_modelCos_of_normalBall_of_segment hκ hK hbound hnormal hvB hwB
        (fun hδ => hstay (by rwa [hvb, hwx] at hδ)) (by rwa [hvb, hwx])
      rw [hvb, hwx] at hh
      have hcos : cos (√κ * ‖w‖) ≤ modelCos κ w v := by
        rw [modelCos_comm, hwn, heq]
        refine (cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_
          (mul_le_mul_of_nonneg_left (hd b hb x hx) hk.le)).trans hh
        nlinarith [pi_pos]
      have hwp : √κ * ‖w‖ < π / 2 := by rw [hwn, heq]; nlinarith [pi_pos]
      have hvp : √κ * ‖v‖ < π := by
        rw [hvn]
        have := mul_le_mul_of_nonneg_left (hd a ha b hb) hk.le
        nlinarith [pi_pos]
      have hinner := inner_pos_of_cos_le_modelCos hκ hwp hvp hv0 hcos
      rw [real_inner_comm] at hinner
      filter_upwards [eventually_dist_riemannianExp_smul_lt hexp hinner] with t ht
      rw [hwx, hwn, heq] at ht
      exact mem_ball.mpr (by simpa only [dist_comm] using ht)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), riemannianExp I M a (t • v) ∈ U :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually (by simpa using hU))
  obtain ⟨t, ht, hsub⟩ := (hnear.and ((eventually_all_finite hA).2 hs)).exists
  exact ⟨_, ht, fun x hx => hsub x hx⟩

/-- Localization for closed Vietoris–Rips supports at both comparison endpoints. -/
theorem mem_closedBall_of_karcherMinimizer_of_support_diam_le {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 ≤ r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2)
    {μ : FiniteProbability M} {y c : M}
    (hd : ∀ a ∈ μ.weights.support, ∀ b ∈ μ.weights.support, dist a b ≤ r)
    (hc : c ∈ μ.weights.support) (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) :
    y ∈ closedBall c r := by
  by_cases hsingle : μ.weights.support = {c}
  · rw [karcherMinimizer_eq_atom_of_support_singleton hsingle hy]
    exact mem_closedBall_self hr
  have hr0 : 0 < r := by
    by_contra! hn
    apply hsingle
    exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hc, fun x hx => dist_le_zero.mp ((hd x hx c hc).trans hn)⟩
  have hF := (hy c).trans_lt (karcherFun_lt_radius_sq_of_mem_support hr0 hc (hd c hc))
  obtain ⟨a, ha, hya⟩ := exists_atom_dist_lt_of_karcherFun_lt hr hF
  have hb : ∃ b ∈ μ.weights.support, a ≠ b := by
    by_contra! hb
    exact hsingle (Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hc, fun x hx => (hb x hx).symm.trans (hb c hc)⟩)
  obtain ⟨b, hb, hab⟩ := hb
  obtain ⟨z, hzy, hz⟩ := exists_subset_ball_near_point_of_diam_le hκ hr0 hK hρ hrκ
    μ.weights.support.finite_toSet hd ha hb hab
    (isOpen_ball.mem_nhds (show a ∈ ball y r by simpa only [mem_ball, dist_comm] using hya))
  by_contra hout
  have hcy : r < dist y c := not_le.mp hout
  have hconv : GeodesicallyConvex (ball z r) := geodesicallyConvex_ball_of_le_convexityRadius hρ z
  have hU := normalBall_two_mul hκ hr0 hK hρ hrκ y
  have hsub : ball z r ⊆ ball y (2 * r) := by
    intro x hx
    rw [mem_ball, two_mul]
    exact (dist_triangle x z y).trans_lt (add_lt_add (mem_ball.mp hx) (mem_ball.mp hzy))
  have hexp := expDomain_eq_univ_of_completeSpace (I := I) y
  have hk := sqrt_pos.mpr hκ
  have hbound : 2 * r ≤ π / √κ := by
    apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    linarith [pi_pos]
  obtain ⟨w, hwc, hwn⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp c
  have hwB : w ∈ ball (0 : TangentSpace I y) (2 * r) := by
    rw [mem_ball_zero_iff, hwn, dist_comm]
    exact hsub (hz hc)
  have hev : ∀ x ∈ (↑μ.weights.support : Set M), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (riemannianExp I M y (t • w)) x < dist y x := by
    intro x hx
    obtain ⟨v, hvx, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp x
    have hvB : v ∈ ball (0 : TangentSpace I y) (2 * r) := by
      rw [mem_ball_zero_iff, hvn, dist_comm]
      exact hsub (hz hx)
    have hπ : √κ * dist c x ≤ π := by
      have := mul_le_mul_of_nonneg_left (hd c hc x hx) hk.le
      nlinarith [pi_pos]
    have hh := cos_dist_le_modelCos_of_normalBall_of_segment hκ hK hbound hU hwB hvB
      (fun hδ t => hsub (hconv.mem (hwc.symm ▸ hz hc) (hvx.symm ▸ hz hx) hδ t))
      (by rwa [hwc, hvx])
    rw [hwc, hvx] at hh
    have hlong : √κ * ‖w‖ ≤ π / 2 :=
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hwB).le hk.le).trans hrκ
    have hshort : √κ * dist c x < √κ * ‖w‖ := by
      rw [hwn]
      exact mul_lt_mul_of_pos_left ((hd c hc x hx).trans_lt hcy) hk
    have hangle : 0 < ⟪w, v⟫_ℝ := by
      refine inner_pos_of_cos_lt_modelCos hκ hlong
        ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hvB) hk).trans_le
          (hrκ.trans (by linarith [pi_pos]))) ?_
      exact (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) hshort).trans_le hh
    filter_upwards [eventually_dist_riemannianExp_smul_lt hexp hangle] with t ht
    rwa [hvx, hvn] at ht
  obtain ⟨t, ht⟩ := ((eventually_all_finite μ.weights.support.finite_toSet).2 hev).exists
  exact (hy _).not_gt (karcherFun_lt_of_forall_support_dist_lt ht)

section RipsReconstruction

variable [MeasurableSpace M] [BorelSpace M]

/-- Closed Vietoris–Rips thickenings reconstruct on complete Riemannian manifolds for scales
at most the convexity radius, with the doubled scale in the closed comparison hemisphere. -/
theorem karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 ≤ r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have hloc (μ : ComplexThickening (vietorisRipsLe M r)) {y : M}
      (hy : IsFrechetBarycenter 2 μ.1.toMeasure y) {x : M} (hx : x ∈ μ.1.weights.support) :
      y ∈ closedBall x r :=
    mem_closedBall_of_karcherMinimizer_of_support_diam_le hκ hr hK hρ hrκ μ.2.2 hx
      ((isFrechetBarycenter_two_iff μ.1 y).mp hy)
  refine karcherHomotopyEquiv_vietorisRipsLe hr (fun μ => ?_)
    (fun μ y hy x hx => by simpa only [mem_closedBall, dist_comm] using hloc μ hy hx)
  obtain ⟨p, hp⟩ := μ.1.support_nonempty
  obtain ⟨y, hy⟩ := exists_isFrechetBarycenter_two μ.1
  refine ⟨y, hy, fun z hz => ?_⟩
  have hymin := (isFrechetBarycenter_two_iff μ.1 y).mp hy
  have hzmin := (isFrechetBarycenter_two_iff μ.1 z).mp hz
  by_cases hzero : r = 0
  · exact dist_le_zero.mp ((dist_triangle z p y).trans (by
      have hz' := mem_closedBall.mp (hloc μ hz hp)
      have hy' := mem_closedBall.mp (hloc μ hy hp)
      rw [dist_comm p y]
      linarith))
  have hr0 := lt_of_le_of_ne hr (Ne.symm hzero)
  let A := {a : M | (∀ x ∈ μ.1.weights.support, a ∈ closedBall x r) ∧
    karcherFun μ.1 a < r ^ 2}
  have hF := karcherFun_lt_radius_sq_of_mem_support hr0 hp (μ.2.2 p hp)
  refine eq_of_karcherMinimizer_of_forall_support_sq_lt (A := A) ?_
    ⟨fun x hx => hloc μ hz hx, (hzmin p).trans_lt hF⟩
    ⟨fun x hx => hloc μ hy hx, (hymin p).trans_lt hF⟩ hzmin hymin
  intro a ha b hb hab
  obtain ⟨q, hq, haq⟩ := exists_atom_dist_lt_of_karcherFun_lt hr ha.2
  have hdist : dist a b < 2 * r := by
    have hbq := mem_closedBall.mp (hb.1 q hq)
    linarith [dist_triangle a q b, dist_comm q b]
  obtain ⟨v, hvb, hvn, hγ⟩ := exists_isMetricSegment (I := I) a b
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let m := riemannianExp I M a ((t : ℝ) • v)
  have ham : dist a m < r := by
    have h := hγ.dist_source t
    change dist a m = (1 / 2 : ℝ) * dist a b at h
    linarith
  have hbm : dist b m < r := by
    have h := hγ.dist_eq 1 t
    rw [hγ.target] at h
    change dist b m = |(1 : ℝ) - 1 / 2| * dist a b at h
    norm_num at h
    linarith
  have hU := normalBall_two_mul hκ hr0 hK hρ hrκ m
  have hconv : GeodesicallyConvex (ball m r) := geodesicallyConvex_ball_of_le_convexityRadius hρ m
  have hsub {x : M} (hx : x ∈ μ.1.weights.support) : x ∈ ball m (2 * r) := by
    have hax := mem_closedBall.mp (ha.1 x hx)
    rw [mem_ball]
    linarith [dist_triangle x a m, dist_comm x a]
  have hstays {x e : M} (hxe : dist x e ≤ r) (hem : dist e m < r)
      {δ : unitInterval → M} (hδ : IsMetricSegment δ x e) (u : unitInterval) :
      δ u ∈ ball m (2 * r) := by
    have h := hδ.dist_eq u 1
    rw [hδ.target] at h
    change dist (δ u) e = |(u : ℝ) - 1| * dist x e at h
    rw [abs_of_nonpos (sub_nonpos.mpr u.2.2)] at h
    have hde : dist (δ u) e ≤ r := by
      rw [h]
      exact (mul_le_of_le_one_left dist_nonneg (by linarith [u.2.1])).trans hxe
    rw [mem_ball]
    linarith [dist_triangle (δ u) e m]
  refine ⟨m, fun x hx => ?_⟩
  have hxa := mem_closedBall.mp (ha.1 x hx)
  have hxb := mem_closedBall.mp (hb.1 x hx)
  simpa only [dist_comm x] using
    dist_sq_midpoint_lt_of_sectionalCurvatureLE_of_normalTriangle hκ hK hrκ hconv hU
      (mem_ball.mpr ham) (mem_ball.mpr hbm) hab (hsub hx)
      (mem_ball.mpr (by linarith)) (mem_ball.mpr (by linarith))
      (hstays (by simpa only [dist_comm x a] using hxa) ham)
      (hstays (by simpa only [dist_comm x b] using hxb) hbm) hγ rfl

end RipsReconstruction

/-- Under the bounds `3 * r / 2 ≤ ρ(M)` and `√κ * (2 * r) ≤ π / 2`, every global
Karcher minimizer of a finite law in a closed ball of radius `r` belongs to that ball. -/
theorem mem_closedBall_of_karcherMinimizer_of_half_triple_le_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 ≤ r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) ≤ convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2)
    {μ : FiniteProbability M} {y c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r)
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) :
    y ∈ closedBall c r := by
  exact mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three hκ hr hK hρ
    (by linarith [pi_pos]) hs hy

variable [MeasurableSpace M] [BorelSpace M]

/-- A law in a closed support ball of radius `r > 0` has a unique Karcher mean under the
weak inequalities `3 * r / 2 ≤ ρ(M)` and `√κ * (2 * r) ≤ π / 2`. -/
theorem existsUnique_karcherMean_riemannian_closedBall_of_half_triple_le_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) ≤ convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2)
    {μ : FiniteProbability M} {c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r) :
    ∃! y, IsFrechetBarycenter 2 μ.toMeasure y := by
  exact existsUnique_karcherMean_riemannian_closedBall_of_mul_le_pi_div_three hκ hr hK hρ
    (by linarith [pi_pos]) hs

/-- Closed Čech metric thickenings reconstruct under the weak bounds
`3 * r / 2 ≤ ρ(M)` and `√κ * (2 * r) ≤ π / 2`. -/
theorem karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_le_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) ≤ convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2) :
    ∃ e : ComplexThickening (cechLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLe hr) x := by
  exact karcherHomotopyEquiv_riemannian_cechLe_of_mul_le_pi_div_three hκ hr hK hρ
    (by linarith [pi_pos])

/-- Strict Vietoris–Rips reconstruction includes the convexity radius because every strict
face has diameter bounded by a smaller scale. -/
theorem karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLt M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have hshrink (μ : ComplexThickening (vietorisRipsLt M r)) :
      ∃ s : ℝ, 0 < s ∧ s < r ∧ ENNReal.ofReal s < convexityRadius M ∧
        √κ * (2 * s) ≤ π / 2 ∧
        ∀ a ∈ μ.1.weights.support, ∀ b ∈ μ.1.weights.support, dist a b < s := by
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image
      (μ.1.weights.support ×ˢ μ.1.weights.support) (fun p => dist p.1 p.2)
      (μ.1.support_nonempty.product μ.1.support_nonempty)
    obtain ⟨s, hds, hsr⟩ := exists_between
      (μ.2.2 p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
    refine ⟨s, dist_nonneg.trans_lt hds, hsr,
      ((ENNReal.ofReal_lt_ofReal_iff hr).2 hsr).trans_le hρ, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)).trans hrκ
    · intro a ha b hb
      exact (hmax (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)).trans_lt hds
  refine karcherHomotopyEquiv_vietorisRipsLt hr (fun μ => ?_) (fun μ y hy x hx => ?_)
  · obtain ⟨s, hs, -, hρs, hsκ, hd⟩ := hshrink μ
    exact existsUnique_karcherMean_riemannian_of_support_diam_lt hκ hs hK hρs hsκ hd
  · obtain ⟨s, -, hsr, hρs, hsκ, hd⟩ := hshrink μ
    rw [dist_comm]
    exact (mem_ball.mp (mem_ball_of_karcherMinimizer_of_support_diam_lt hκ hK hρs hsκ hd hx
      ((isFrechetBarycenter_two_iff μ.1 y).mp hy))).trans hsr

/-- Open Čech metric thickenings reconstruct under the weak bounds
`3 * r / 2 ≤ ρ(M)` and `√κ * (2 * r) ≤ π / 2`. -/
theorem karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_le_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) ≤ convexityRadius M) (hrκ : √κ * (2 * r) ≤ π / 2) :
    ∃ e : ComplexThickening (cechLt M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x := by
  exact karcherHomotopyEquiv_riemannian_cechLt_of_mul_le_pi_div_three hκ hr hK hρ
    (by linarith [pi_pos])

/-- A cover by open balls gives a Karcher mean reconstruction when three halves of its
radius bound is at most the convexity radius and its double is in the comparison hemisphere. -/
theorem karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_le_convexityRadius
    {ι : Type*} (c : ι → M) (rad : ι → ℝ) {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * R / 2) ≤ convexityRadius M)
    (hRκ : √κ * (2 * R) ≤ π / 2) (hrad : ∀ i, rad i ≤ R)
    (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, (e.invFun x : FiniteProbability M) = FiniteProbability.dirac x := by
  exact karcherHomotopyEquiv_riemannian_ballCover_of_mul_le_pi_div_three c rad hκ hK hρ
    (by linarith [pi_pos]) hrad hcover

end MetricReconstruction
