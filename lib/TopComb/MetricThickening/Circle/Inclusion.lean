module

public import TopComb.MetricThickening.Circle.OddMaps
public import TopComb.MetricThickening.Circle.Determinant
public import TopComb.MetricThickening.Circle.Orbitope
public import TopComb.MetricThickening.Continuity
public import TauCeti.Analysis.Convex.Caratheodory
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

/-!
# The maps between `VR^m(S¹; r)` and the boundary of the orbitope (Section 5)

Section 5 of arXiv:1907.06276 compares the metric thickening `VR^m(S¹; r)` with the boundary
`∂B_{2k}` of the Barvinok–Novik orbitope `B_{2k} = conv(sm_{2k}(S¹))` through three maps.

* The extension `sm_{2k}(Σ λ_i δ_{t_i}) = Σ λ_i sm_{2k}(t_i)` of the symmetric moment curve to
  finitely supported laws (`smLaw`, and `smExt` on `VR^m(S¹; r)`); it is continuous
  (`continuous_smExt`) and, for `r < 2πk/(2k+1)`, misses the origin by Theorem 5
  (`smExt_ne_zero`).
* The radial projection `p : ℝ^{2k} ∖ {0} → ∂B_{2k}`, `p(x) = x / g(x)` for the gauge `g` of
  `B_{2k}` (`radialProj`); the orbitope is a compact convex set with the origin in its
  interior (`zero_mem_interior_orbitope`), so `p` is continuous on `ℝ^{2k} ∖ {0}` and lands in
  `∂B_{2k}`. The composite `p ∘ sm_{2k} : VR^m(S¹; r) → ∂B_{2k}` for `r < 2πk/(2k+1)` is
  `smProj`.
* The map `ι : ∂B_{2k} → VR^m(S¹; r)`, `ι(Σ λ_i sm_{2k}(t_i)) = Σ λ_i δ_{t_i}`, for
  `r ≥ 2π(k−1)/(2k−1)` (`iota`, `iotaAt`). It is defined for all `k` in one way: `iota k x` is
  a law `μ` of `VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(μ) = x`, chosen by `Classical.choice`,
  and a Dirac mass if there is none. The support of every law `μ` with `sm_{2k}(μ) = x` is mapped
  into every face of `B_{2k}` containing `x` (`symMomentGeo_mem_of_isExtreme`), in particular
  into the minimal face of `x`; when the law with `sm_{2k}(μ) = x` is unique, `iota k x` is that
  law (`iota_eq_of_unique`). That `ι` is well defined and continuous on `∂B_{2k}` rests on the
  facial structure of `B_{2k}` (Corollary 12, Lemma 20); see `CircleCase.lean` for `k = 1`.

Whenever `sm_{2k}(ι(x)) = x`, `p ∘ sm_{2k} ∘ ι` is the identity of `∂B_{2k}`
(`smProj_iotaAt`), the retraction in the proof of Corollary 21. Finally `∂B_{2k}` is
homeomorphic to `S^{2k−1}` for `k ≥ 1` (`nonempty_frontier_orbitope_homeomorph_sphere`).
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb TopComb.Rips TopComb.Circle Real Set Topology Pointwise Matrix

/-! ### The symmetric moment curve on finitely supported laws -/

/-- `sm_{2k}(μ) = Σ_x μ(x) sm_{2k}(x)` for a finitely supported probability law `μ` on `S¹`. -/
def smLaw (k : ℕ) (μ : FiniteProbability (GeoSphere 1)) : EuclideanSpace ℝ (Fin (2 * k)) :=
  μ.weights.sum fun x t => t • symMomentGeo k x

/-- The extension `sm_{2k} : VR^m(S¹; r) → ℝ^{2k}` of the symmetric moment curve. -/
def smExt (k : ℕ) {r : ℝ} (μ : MetricThickening (GeoSphere 1) r) :
    EuclideanSpace ℝ (Fin (2 * k)) :=
  smLaw k μ.toFiniteProbability

theorem smLaw_apply (k : ℕ) (μ : FiniteProbability (GeoSphere 1)) (i : Fin (2 * k)) :
    smLaw k μ i = FiniteProbability.linearExt (fun x => symMomentGeo k x i) μ := by
  simp [smLaw, FiniteProbability.linearExt, Finsupp.sum]

@[simp] theorem smLaw_dirac (k : ℕ) (x : GeoSphere 1) :
    smLaw k (FiniteProbability.dirac x) = symMomentGeo k x := by
  simp [smLaw]

@[simp] theorem smExt_dirac (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (x : GeoSphere 1) :
    smExt k (MetricThickening.dirac hr x) = symMomentGeo k x :=
  smLaw_dirac k x

theorem continuous_smLaw (k : ℕ) : Continuous (smLaw k) := by
  have hcoord (i : Fin (2 * k)) : Continuous fun μ : FiniteProbability (GeoSphere 1) =>
      smLaw k μ i := by
    simp_rw [smLaw_apply]
    have hc : Continuous fun x : GeoSphere 1 => symMomentGeo k x i :=
      (PiLp.continuous_apply 2 _ i).comp (symMomentGeo k).continuous
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact FiniteProbability.continuous_linearExt hc ⟨C, fun x => by simpa using hC x trivial⟩
  have h : smLaw k = fun μ => WithLp.toLp 2 fun i => smLaw k μ i := by
    funext μ
    rfl
  rw [h]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hcoord)

theorem continuous_smExt (k : ℕ) (r : ℝ) :
    Continuous (smExt k : MetricThickening (GeoSphere 1) r → _) :=
  (continuous_smLaw k).comp MetricThickening.isometry_toFiniteProbability.continuous

/-- `sm_{2k}(μ)` lies in the convex hull of the image of the support of `μ`. -/
theorem smLaw_mem_convexHull (k : ℕ) (μ : FiniteProbability (GeoSphere 1)) :
    smLaw k μ ∈ convexHull ℝ (symMomentGeo k '' ↑μ.weights.support) := by
  rw [smLaw, Finsupp.sum]
  exact (convex_convexHull ℝ _).sum_mem (fun x _ => μ.nonneg x) μ.total
    fun x hx => subset_convexHull ℝ _ (mem_image_of_mem _ hx)

theorem diam_support_le {r : ℝ} (μ : MetricThickening (GeoSphere 1) r) :
    Metric.diam (↑μ.weights.support : Set (GeoSphere 1)) ≤ r :=
  Metric.diam_le_of_forall_dist_le μ.scale_nonneg fun x hx y hy => μ.dist_le x hx y hy

/-- For `r < 2πk/(2k+1)` the map `sm_{2k}` on `VR^m(S¹; r)` misses the origin (Theorem 5 of
arXiv:1907.06276). -/
theorem smExt_ne_zero (k : ℕ) {r : ℝ} (hr : r < 2 * π * k / (2 * k + 1))
    (μ : MetricThickening (GeoSphere 1) r) : smExt k μ ≠ 0 := by
  intro h
  have hmem := smLaw_mem_convexHull k μ.toFiniteProbability
  rw [← smExt, h] at hmem
  exact zero_notMem_convexHull_symMomentGeo k ((diam_support_le μ).trans_lt hr) hmem

/-- The curves `sm_{2k}` on `S¹` and on angles have the same image. -/
theorem range_symMomentGeo (k : ℕ) : range (symMomentGeo k) = range (symTrigMoment k) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := circlePoint_surjective x.toSphere
    exact ⟨t, by rw [← symMomentGeo_circlePoint, ht]; rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, symMomentGeo_circlePoint k t⟩

theorem symMomentGeo_mem_orbitope (k : ℕ) (x : GeoSphere 1) : symMomentGeo k x ∈ orbitope k :=
  subset_convexHull ℝ _ (by rw [← range_symMomentGeo]; exact mem_range_self x)

theorem smLaw_mem_orbitope (k : ℕ) (μ : FiniteProbability (GeoSphere 1)) :
    smLaw k μ ∈ orbitope k :=
  convexHull_mono (by rw [← range_symMomentGeo]; exact image_subset_range _ _)
    (smLaw_mem_convexHull k μ)

/-- If `sm_{2k}(μ)` lies in a face `F` of `B_{2k}` (an extreme subset), then `sm_{2k}` maps the
support of `μ` into `F`; in particular into the minimal face containing `sm_{2k}(μ)`. -/
theorem symMomentGeo_mem_of_isExtreme (k : ℕ) {F : Set (EuclideanSpace ℝ (Fin (2 * k)))}
    (hF : IsExtreme ℝ (orbitope k) F) (μ : FiniteProbability (GeoSphere 1))
    (hμ : smLaw k μ ∈ F) {x : GeoSphere 1} (hx : x ∈ μ.weights.support) :
    symMomentGeo k x ∈ F := by
  classical
  set w := μ.weights x
  have hw0 : 0 < w := lt_of_le_of_ne (μ.nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
  have hw1 : w ≤ 1 := μ.weights_le_one x
  have hsum : ∑ y ∈ μ.weights.support, μ.weights y = 1 := μ.total
  have hsplit : smLaw k μ = w • symMomentGeo k x +
      ∑ y ∈ μ.weights.support.erase x, μ.weights y • symMomentGeo k y := by
    rw [smLaw, Finsupp.sum, ← Finset.add_sum_erase _ _ hx]
  rcases hw1.lt_or_eq with hw1 | hw1
  · -- `sm(μ)` lies in the open segment from `sm(x)` to the barycenter `z` of the other atoms.
    have hrest : ∑ y ∈ μ.weights.support.erase x, μ.weights y = 1 - w := by
      rw [← hsum, ← Finset.add_sum_erase _ _ hx]
      ring
    set z := (1 - w)⁻¹ • ∑ y ∈ μ.weights.support.erase x, μ.weights y • symMomentGeo k y
    have hz : z ∈ orbitope k := by
      have hpos : 0 < 1 - w := sub_pos.mpr hw1
      have : z = ∑ y ∈ μ.weights.support.erase x, ((1 - w)⁻¹ * μ.weights y) •
          symMomentGeo k y := by
        simp only [z, Finset.smul_sum, mul_smul]
      rw [this]
      refine (convex_convexHull ℝ _).sum_mem (fun y _ => mul_nonneg (inv_nonneg.mpr hpos.le)
        (μ.nonneg y)) ?_ fun y _ => symMomentGeo_mem_orbitope k y
      rw [← Finset.mul_sum, hrest, inv_mul_cancel₀ hpos.ne']
    have hseg : smLaw k μ ∈ openSegment ℝ (symMomentGeo k x) z := by
      refine ⟨w, 1 - w, hw0, sub_pos.mpr hw1, by ring, ?_⟩
      rw [hsplit, smul_inv_smul₀ (sub_pos.mpr hw1).ne']
    exact hF.left_mem_of_mem_openSegment (symMomentGeo_mem_orbitope k x) hz hμ hseg
  · -- `μ` is the Dirac mass at `x`.
    have hrest : ∑ y ∈ μ.weights.support.erase x, μ.weights y = 0 := by
      rw [← Finset.add_sum_erase _ _ hx] at hsum
      change w + _ = 1 at hsum
      linarith
    have hzero : ∀ y ∈ μ.weights.support.erase x, μ.weights y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => μ.nonneg y).mp hrest
    rw [hsplit, hw1, one_smul, Finset.sum_eq_zero fun y hy => by rw [hzero y hy, zero_smul],
      add_zero] at hμ
    exact hμ

/-! ### The orbitope as a convex body -/

namespace OrbitopeBody

theorem isBounded (k : ℕ) : Bornology.IsBounded (orbitope k) := (isCompact_orbitope k).isBounded

/-- The origin is an interior point of `B_{2k}`. -/
theorem mem_nhds_zero (k : ℕ) : orbitope k ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (2 * k))) :=
  mem_interior_iff_mem_nhds.mp (zero_mem_interior_orbitope k)

theorem isVonNBounded (k : ℕ) : Bornology.IsVonNBounded ℝ (orbitope k) :=
  NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded k)

theorem frontier_subset (k : ℕ) : frontier (orbitope k) ⊆ orbitope k :=
  (isClosed_orbitope k).frontier_subset

theorem zero_notMem_frontier (k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (2 * k))) ∉ frontier (orbitope k) :=
  fun h => h.2 (zero_mem_interior_orbitope k)

theorem gauge_pos {k : ℕ} {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ≠ 0) :
    0 < gauge (orbitope k) x :=
  (_root_.gauge_pos (absorbent_nhds_zero (mem_nhds_zero k)) (isVonNBounded k)).mpr hx

theorem gauge_eq_one_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin (2 * k))} :
    gauge (orbitope k) x = 1 ↔ x ∈ frontier (orbitope k) :=
  gauge_eq_one_iff_mem_frontier (convex_orbitope k) (mem_nhds_zero k)

end OrbitopeBody

/-! ### The radial projection to the boundary of the orbitope -/

/-- The radial projection `p(x) = x / g(x)` to `∂B_{2k}`, with `g` the gauge of `B_{2k}`; it is
meaningful for `x ≠ 0`. -/
def radialProj (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) : EuclideanSpace ℝ (Fin (2 * k)) :=
  (gauge (orbitope k) x)⁻¹ • x

theorem gauge_radialProj {k : ℕ} {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ≠ 0) :
    gauge (orbitope k) (radialProj k x) = 1 := by
  rw [radialProj, gauge_smul_of_nonneg (inv_nonneg.mpr (gauge_nonneg x)), smul_eq_mul,
    inv_mul_cancel₀ (OrbitopeBody.gauge_pos hx).ne']

theorem radialProj_mem_frontier {k : ℕ} {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ≠ 0) :
    radialProj k x ∈ frontier (orbitope k) :=
  OrbitopeBody.gauge_eq_one_iff.mp (gauge_radialProj hx)

theorem radialProj_of_mem_frontier {k : ℕ} {x : EuclideanSpace ℝ (Fin (2 * k))}
    (hx : x ∈ frontier (orbitope k)) : radialProj k x = x := by
  rw [radialProj, OrbitopeBody.gauge_eq_one_iff.mpr hx, inv_one, one_smul]

/-- The radial projection lies on the ray through `x`. -/
theorem radialProj_eq_smul (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    ∃ c : ℝ, 0 ≤ c ∧ radialProj k x = c • x :=
  ⟨_, inv_nonneg.mpr (gauge_nonneg x), rfl⟩

theorem continuousOn_radialProj (k : ℕ) : ContinuousOn (radialProj k) {x | x ≠ 0} :=
  ((continuous_gauge (convex_orbitope k) (OrbitopeBody.mem_nhds_zero k)).continuousOn.inv₀
    fun _ hx => (OrbitopeBody.gauge_pos hx).ne').smul continuousOn_id

/-- The composite `p ∘ sm_{2k} : VR^m(S¹; r) → ∂B_{2k}` for `r < 2πk/(2k+1)`. -/
def smProj (k : ℕ) {r : ℝ} (hr : r < 2 * π * k / (2 * k + 1)) :
    C(MetricThickening (GeoSphere 1) r, frontier (orbitope k)) where
  toFun μ := ⟨radialProj k (smExt k μ), radialProj_mem_frontier (smExt_ne_zero k hr μ)⟩
  continuous_toFun := ((continuousOn_radialProj k).comp_continuous (continuous_smExt k r)
    fun μ => smExt_ne_zero k hr μ).subtype_mk _

@[simp] theorem smProj_apply (k : ℕ) {r : ℝ} (hr : r < 2 * π * k / (2 * k + 1))
    (μ : MetricThickening (GeoSphere 1) r) :
    (smProj k hr μ : EuclideanSpace ℝ (Fin (2 * k))) = radialProj k (smExt k μ) := rfl

/-! ### The inclusion `ι` of the boundary of the orbitope -/

/-- The scale `2π(k−1)/(2k−1)` of Corollary 12, Lemma 20 and Conjecture 22 of
arXiv:1907.06276. -/
def faceScale (k : ℕ) : ℝ := 2 * π * (k - 1) / (2 * k - 1)

theorem faceScale_nonneg (k : ℕ) : 0 ≤ faceScale k := by
  rcases k with _ | k
  · norm_num [faceScale]
    positivity
  · simp only [faceScale]
    push_cast
    apply div_nonneg
    · nlinarith [pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

@[simp] theorem faceScale_one : faceScale 1 = 0 := by norm_num [faceScale]

/-- A law of `VR^m(X; δ)` as a law of `VR^m(X; δ')` for `δ ≤ δ'`. -/
def widenScale {X : Type*} [MetricSpace X] {δ δ' : ℝ} (h : δ ≤ δ')
    (μ : MetricThickening X δ) : MetricThickening X δ' where
  toFiniteProbability := μ.toFiniteProbability
  dist_le x hx y hy := (μ.dist_le x hx y hy).trans h

@[simp] theorem weights_widenScale {X : Type*} [MetricSpace X] {δ δ' : ℝ} (h : δ ≤ δ')
    (μ : MetricThickening X δ) : (widenScale h μ).weights = μ.weights := rfl

theorem isometry_widenScale {X : Type*} [MetricSpace X] {δ δ' : ℝ} (h : δ ≤ δ') :
    Isometry (widenScale (X := X) h) :=
  Isometry.of_dist_eq fun _ _ => rfl

@[simp] theorem smExt_widenScale (k : ℕ) {δ δ' : ℝ} (h : δ ≤ δ')
    (μ : MetricThickening (GeoSphere 1) δ) : smExt k (widenScale h μ) = smExt k μ := rfl

/-- The map `ι` of Section 5.2: `iota k x` is a law `μ` of `VR^m(S¹; 2π(k−1)/(2k−1))` with
`sm_{2k}(μ) = x`, chosen by `Classical.choice`, and the Dirac mass at the point `(1, 0)` if there
is no such law. Every such `μ` maps its support into each face of `B_{2k}` containing `x`
(`symMomentGeo_mem_of_isExtreme`). -/
def iota (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    MetricThickening (GeoSphere 1) (faceScale k) :=
  open Classical in
  if h : ∃ μ : MetricThickening (GeoSphere 1) (faceScale k), smExt k μ = x then h.choose
  else MetricThickening.dirac (faceScale_nonneg k) (GeoSphere.ofSphere (circlePoint 0))

/-- `ι : ∂B_{2k} → VR^m(S¹; r)` for `r ≥ 2π(k−1)/(2k−1)`. -/
def iotaAt (k : ℕ) {r : ℝ} (hr : faceScale k ≤ r) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    MetricThickening (GeoSphere 1) r :=
  widenScale hr (iota k x)

theorem smExt_iota {k : ℕ} {x : EuclideanSpace ℝ (Fin (2 * k))}
    (h : ∃ μ : MetricThickening (GeoSphere 1) (faceScale k), smExt k μ = x) :
    smExt k (iota k x) = x := by
  rw [iota, dite_eq_left h]
  exact h.choose_spec

/-- If `μ` is the only law of `VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(μ) = x`, then
`ι(x) = μ`. -/
theorem iota_eq_of_unique {k : ℕ} {x : EuclideanSpace ℝ (Fin (2 * k))}
    {μ : MetricThickening (GeoSphere 1) (faceScale k)} (hμ : smExt k μ = x)
    (huniq : ∀ ν : MetricThickening (GeoSphere 1) (faceScale k), smExt k ν = x → ν = μ) :
    iota k x = μ :=
  huniq _ (smExt_iota ⟨μ, hμ⟩)

/-- The retraction of Corollary 21 of arXiv:1907.06276: if `sm_{2k}(ι(x)) = x` on `∂B_{2k}`, then
`p ∘ sm_{2k} ∘ ι` is the identity of `∂B_{2k}`. -/
theorem smProj_iotaAt (k : ℕ) {r : ℝ} (hr : r < 2 * π * k / (2 * k + 1)) (hr' : faceScale k ≤ r)
    {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ∈ frontier (orbitope k))
    (hι : smExt k (iota k x) = x) : (smProj k hr (iotaAt k hr' x) : _) = x := by
  rw [smProj_apply, iotaAt, smExt_widenScale, hι, radialProj_of_mem_frontier hx]

/-- `∂B_{2k}` is homeomorphic to `S^{2k−1}` for `k ≥ 1`. -/
theorem nonempty_frontier_orbitope_homeomorph_sphere {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (frontier (orbitope k) ≃ₜ Examples.Sphere (2 * k - 1)) := by
  obtain ⟨h, -, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_orbitope k) ⟨0, zero_mem_interior_orbitope k⟩ (OrbitopeBody.isBounded k)
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k - 1 + 1))) := by
    simp only [finrank_euclideanSpace_fin]
    omega
  exact ⟨((h.image _).trans (Homeomorph.setCongr hfr)).trans
    (TauCeti.sphereHomeomorphOfFinrankEq hrank)⟩

end TopComb.CircleThickening
