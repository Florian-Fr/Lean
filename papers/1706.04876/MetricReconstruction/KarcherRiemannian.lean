module

public import MetricReconstruction.KarcherRadial
public import MetricReconstruction.KarcherReconstruction
public import TopComb.Riemannian.KarcherComparison

@[expose] public section

/-!
# Karcher reconstruction at small Riemannian scales

On a complete Riemannian manifold with sectional curvature at most `κ > 0`, suppose that
`3 * r` is less than the convexity radius and `√κ * (2 * r) < π / 2`. The Karcher mean of
a finite law in an open ball of radius `r` belongs to the ball, by radial descent. Strict
midpoint comparison inside balls of radius `2 * r` gives uniqueness. The same bounds for
closed support balls follow by enlarging the radius and taking the limit.

For a Vietoris–Rips face, apply localization to the balls around its support points. For
a Čech face, apply it to the ball around a witness for the intersection. The mean map
and the Dirac embedding then give homotopy equivalences with the manifold.
-/

noncomputable section

open Bundle Metric Real Set TopComb TopComb.Jung TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal Manifold

namespace MetricReconstruction

variable {M : Type*} [MetricSpace M]

private theorem karcherRadius_mono {κ r s : ℝ} (hrs : r ≤ s)
    (hρ : ENNReal.ofReal (3 * s) < convexityRadius M) (hκ : √κ * (2 * s) < π / 2) :
    ENNReal.ofReal (3 * r) < convexityRadius M ∧ √κ * (2 * r) < π / 2 :=
  ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrs (by norm_num))).trans_lt hρ,
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrs (by norm_num))
      (sqrt_nonneg _)).trans_lt hκ⟩

private theorem exists_larger_karcherRadius {κ r : ℝ}
    (hρ : ENNReal.ofReal (3 * r) < convexityRadius M) (hκ : √κ * (2 * r) < π / 2) :
    ∃ s > r, ENNReal.ofReal (3 * s) < convexityRadius M ∧ √κ * (2 * s) < π / 2 := by
  let U := {t : ℝ | ENNReal.ofReal (3 * t) < convexityRadius M} ∩
    {t : ℝ | √κ * (2 * t) < π / 2}
  have hU : IsOpen U := (isOpen_lt
    (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)) continuous_const).inter
    (isOpen_lt (continuous_const.mul (continuous_const.mul continuous_id)) continuous_const)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU r ⟨hρ, hκ⟩
  refine ⟨r + ε / 2, by linarith, hsub ?_⟩
  rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity : 0 ≤ ε / 2)]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem isFrechetBarycenter_two_mem_ball {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) < π / 2) {μ : FiniteProbability M} {c y : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r)
    (hy : TauCeti.IsFrechetBarycenter 2 μ.toMeasure y) : y ∈ ball c r :=
  mem_ball_of_karcherMinimizer_of_sectionalCurvatureLE hκ hK hρ hrκ.le hs
    ((isFrechetBarycenter_two_iff μ y).mp hy)

/-- A law in an open ball has a unique Karcher mean at the indicated curvature and convexity
scales. -/
theorem existsUnique_karcherMean_riemannian {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) < π / 2) {μ : FiniteProbability M} {c : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r) :
    ∃! y, TauCeti.IsFrechetBarycenter 2 μ.toMeasure y := by
  have : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨x, hx⟩ := μ.support_nonempty
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp (hs x hx))
  have hconv (p : M) : GeodesicallyConvex (ball p r) :=
    geodesicallyConvex_ball_of_lt_convexityRadius hr
      ((ENNReal.ofReal_le_ofReal (by linarith : r ≤ 3 * r)).trans_lt hρ) p
  have hconv₂ (p : M) : GeodesicallyConvex (ball p (2 * r)) :=
    geodesicallyConvex_ball_of_lt_convexityRadius (by positivity)
      ((ENNReal.ofReal_le_ofReal (by linarith : 2 * r ≤ 3 * r)).trans_lt hρ) p
  have hbound : 2 * r < π / (2 * √κ) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) (sqrt_pos.mpr hκ))).mpr
    calc
      2 * r * (2 * √κ) = 2 * (√κ * (2 * r)) := by ring
      _ < π := by linarith only [hrκ]
  obtain ⟨y, hy⟩ := exists_isFrechetBarycenter_two μ
  refine ⟨y, hy, fun z hz => ?_⟩
  refine eq_of_karcherMinimizer_of_forall_support_sq_lt (A := ball c r) ?_
    (isFrechetBarycenter_two_mem_ball hκ hK hρ hrκ hs hz)
    (isFrechetBarycenter_two_mem_ball hκ hK hρ hrκ hs hy)
    ((isFrechetBarycenter_two_iff μ z).mp hz) ((isFrechetBarycenter_two_iff μ y).mp hy)
  intro a ha b hb hab
  obtain ⟨γ, hγ, _⟩ := (hconv c a ha b hb).1
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let m := γ t
  have hm : m ∈ ball c r := (hconv c).mem ha hb hγ t
  have hnear (q : M) (hq : q ∈ ball c r) : q ∈ ball m (2 * r) := by
    rw [mem_ball, show 2 * r = r + r by ring]
    exact (dist_triangle q c m).trans_lt
      (add_lt_add (mem_ball.mp hq) (by rw [dist_comm]; exact mem_ball.mp hm))
  refine ⟨m, fun q hq => ?_⟩
  have h := dist_sq_midpoint_lt_of_sectionalCurvatureLE hK
    (show 0 < 2 * r by positivity) (fun _ => hbound) (hconv₂ m)
    (hnear q (hs q hq)) (hnear a ha) (hnear b hb) hab hγ rfl
  simpa [dist_comm q] using h

private theorem isFrechetBarycenter_two_mem_closedBall {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) < π / 2) {μ : FiniteProbability M} {c y : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r)
    (hy : TauCeti.IsFrechetBarycenter 2 μ.toMeasure y) : y ∈ closedBall c r := by
  obtain ⟨s, hrs, hsρ, hsκ⟩ := exists_larger_karcherRadius hρ hrκ
  rw [mem_closedBall]
  by_contra! hyc
  obtain ⟨t, hrt, hts⟩ := exists_between (lt_min hrs hyc)
  have h := karcherRadius_mono ((lt_min_iff.mp hts).1.le) hsρ hsκ
  have hyn := isFrechetBarycenter_two_mem_ball hκ hK h.1 h.2
    (fun x hx => mem_ball.mpr ((mem_closedBall.mp (hs x hx)).trans_lt hrt)) hy
  exact (lt_asymm (mem_ball.mp hyn)) ((lt_min_iff.mp hts).2)

private theorem existsUnique_karcherMean_riemannian_closed {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) < π / 2) {μ : FiniteProbability M} {c : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r) :
    ∃! y, TauCeti.IsFrechetBarycenter 2 μ.toMeasure y := by
  obtain ⟨s, hrs, hsρ, hsκ⟩ := exists_larger_karcherRadius hρ hrκ
  exact existsUnique_karcherMean_riemannian hκ hK hsρ hsκ
    (fun x hx => mem_ball.mpr ((mem_closedBall.mp (hs x hx)).trans_lt hrs))

/-- Strict Vietoris–Rips thickenings retract to a complete Riemannian manifold at the
indicated curvature and convexity scales. -/
theorem karcherHomotopyEquiv_riemannian_vietorisRipsLt {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) < π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLt M r) ≃ₕ M,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  refine karcherHomotopyEquiv_vietorisRipsLt hr (fun μ => ?_) (fun μ y hy x hx => ?_)
  · obtain ⟨x, hx⟩ := μ.1.support_nonempty
    exact existsUnique_karcherMean_riemannian hκ hK hρ hrκ (fun z hz => μ.2.2 z hz x hx)
  · rw [dist_comm]
    exact isFrechetBarycenter_two_mem_ball hκ hK hρ hrκ (fun z hz => μ.2.2 z hz x hx) hy

/-- Weak Vietoris–Rips thickenings retract to a complete Riemannian manifold at the
indicated curvature and convexity scales. -/
theorem karcherHomotopyEquiv_riemannian_vietorisRipsLe {κ r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) < π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLe M r) ≃ₕ M,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  refine karcherHomotopyEquiv_vietorisRipsLe hr (fun μ => ?_) (fun μ y hy x hx => ?_)
  · obtain ⟨x, hx⟩ := μ.1.support_nonempty
    exact existsUnique_karcherMean_riemannian_closed hκ hK hρ hrκ
      (fun z hz => μ.2.2 z hz x hx)
  · rw [dist_comm]
    exact isFrechetBarycenter_two_mem_closedBall hκ hK hρ hrκ (fun z hz => μ.2.2 z hz x hx) hy

/-- Čech thickenings defined by open balls retract to a complete Riemannian manifold at the
indicated curvature and convexity scales. -/
theorem karcherHomotopyEquiv_riemannian_cechLt {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) < π / 2) :
    ∃ e : ComplexThickening (cechLt M r) ≃ₕ M,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  refine karcherHomotopyEquiv_cechLt hr (fun μ => ?_) (fun μ y hy z hz => ?_)
  · obtain ⟨z, hz⟩ := (mem_cechLt.mp μ.2).2
    exact existsUnique_karcherMean_riemannian hκ hK hρ hrκ (c := z)
      (fun x hx => by simpa only [mem_ball, dist_comm] using hz x hx)
  · rw [mem_ball, dist_comm]
    exact isFrechetBarycenter_two_mem_ball hκ hK hρ hrκ (c := z)
      (fun x hx => by simpa only [mem_ball, dist_comm] using hz x hx) hy

/-- Čech thickenings defined by closures of open balls retract to a complete Riemannian
manifold at the indicated curvature and convexity scales. -/
theorem karcherHomotopyEquiv_riemannian_cechLe {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) < π / 2) :
    ∃ e : ComplexThickening (cechLe M r) ≃ₕ M,
      (∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLe hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have : TauCeti.IsGeodesicSpace M := isGeodesicSpace_of_completeSpace I
  refine karcherHomotopyEquiv_cechLe hr (fun μ => ?_) (fun μ y hy z hz => ?_)
  · obtain ⟨z, hz⟩ := (mem_cechLe.mp μ.2).2
    exact existsUnique_karcherMean_riemannian_closed hκ hK hρ hrκ (c := z)
      (fun x hx => by simpa only [mem_closedBall, dist_comm] using
        closure_ball_subset_closedBall (hz x hx))
  · rw [closure_ball_eq_closedBall_of_isGeodesicSpace y hr, mem_closedBall, dist_comm]
    exact isFrechetBarycenter_two_mem_closedBall hκ hK hρ hrκ (c := z)
      (fun x hx => by simpa only [mem_closedBall, dist_comm] using
        closure_ball_subset_closedBall (hz x hx)) hy

/-- The complex on a metric space whose faces are the nonempty finite sets lying in
one ball of the given family. -/
def ballCoverComplex {X ι : Type*} [MetricSpace X] (c : ι → X) (rad : ι → ℝ) :
    PreAbstractSimplicialComplex X where
  faces := {s | s.Nonempty ∧ ∃ i, ∀ x ∈ s, x ∈ ball (c i) (rad i)}
  isRelLowerSet_faces := fun _ ⟨hs, i, hi⟩ =>
    ⟨hs, fun _ hsub ht => ⟨ht, i, fun x hx => hi x (hsub hx)⟩⟩

/-- The Karcher mean of a law whose support is in a ball of the cover yields a homotopy
equivalence between the thickening of the cover complex and the manifold. The radii in
the cover are allowed to vary up to the given scale. -/
theorem karcherHomotopyEquiv_riemannian_ballCover {ι : Type*} (c : ι → M) (rad : ι → ℝ)
    {κ R : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * R) < convexityRadius M) (hRκ : √κ * (2 * R) < π / 2)
    (hrad : ∀ i, rad i ≤ R) (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
      ∀ μ, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ) := by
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
  have hunique (μ : ComplexThickening (ballCoverComplex c rad)) :
      ∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y := by
    obtain ⟨-, i, hi⟩ := μ.2
    obtain ⟨hρi, hκi⟩ := karcherRadius_mono (hrad i) hρ hRκ
    exact existsUnique_karcherMean_riemannian hκ hK hρi hκi hi
  refine (exists_karcher_homotopyEquiv_of_face _ hsing hD hunique ?_).imp fun e he => he.1
  intro μ y hy
  obtain ⟨hs, i, hi⟩ := μ.2
  obtain ⟨hρi, hκi⟩ := karcherRadius_mono (hrad i) hρ hRκ
  refine ⟨hs.mono Finset.subset_union_left, i, fun x hx => ?_⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hi x hx
  · rw [Finset.mem_singleton.mp hx]
    exact isFrechetBarycenter_two_mem_ball hκ hK hρi hκi hi hy

/-- A complete Riemannian manifold with positive convexity radius and an upper sectional
curvature bound admits a uniform positive reconstruction scale for both strict thickenings. -/
theorem exists_karcherReconstruction_scale {κ : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : 0 < convexityRadius M) :
    ∃ R > 0, ∀ r ∈ Ioo 0 R,
      Nonempty (ComplexThickening (vietorisRipsLt M r) ≃ₕ M) ∧
      Nonempty (ComplexThickening (cechLt M r) ≃ₕ M) := by
  obtain ⟨R, hR, hRρ, hRκ⟩ := exists_larger_karcherRadius (r := 0) (κ := κ)
    (by simpa using hρ) (by simpa using half_pos pi_pos)
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨hrρ, hrκ⟩ := karcherRadius_mono hr.2.le hRρ hRκ
  obtain ⟨eVR, _⟩ := karcherHomotopyEquiv_riemannian_vietorisRipsLt hκ hr.1 hK hrρ hrκ
  obtain ⟨eC, _⟩ := karcherHomotopyEquiv_riemannian_cechLt hκ hr.1 hK hrρ hrκ
  exact ⟨⟨eVR⟩, ⟨eC⟩⟩

end MetricReconstruction
