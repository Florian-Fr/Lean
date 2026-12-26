module

public import TauCeti.Topology.MetricSpace.Length
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import TopComb.IdealBoundary.BusemannFunctions

/-!
# The Busemann compactification of a metric space

Let `X` be a metric space with a reference point `y`. A point `x` gives the **normalized distance
function** `normalizedDist y x`, `z ↦ d(x, z) - d(x, y)`, which is `1`-Lipschitz and vanishes at
`y`. The closure of these functions in the space `C(X, ℝ)` with the topology of uniform convergence
on compact sets is the **Busemann compactification** `busemannCompactification y`, and the functions
in the closure that are not normalized distance functions form the **Busemann boundary**
`busemannBoundary y`.

* `isCompact_busemannCompactification`: the closure is compact, for every metric space `X`.
* `isOpenEmbedding_toCompactification`, `denseRange_toCompactification`: if `X` is a proper geodesic
  space (more generally, if points at a small distance exist in the sense of `HasNearPoints`), then
  `X` is embedded in the closure as an open dense subset.
* `mem_busemannBoundary_iff`: the functions in the boundary are the limits of the normalized
  distance functions along the sequences of points that tend to infinity.
* `tendsto_normalizedDist_ray`, `busemannMap_mem_busemannBoundary`: the Busemann functions of rays,
  normalized at `y`, belong to the boundary.
* `changeBase`: the compactifications for two reference points are homeomorphic over `X`.
* `comp_mem_busemannCompactification_iff`: isometries act.

On functions with Lipschitz constant `1` the topology is that of pointwise convergence
(`tendsto_iff_forall_of_lipschitzWith`), and compactness follows from the theorem of Tychonoff.

This is the compactification described in Section 5.3.3 of D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry* (2001), pp. 171, 172, with the topology of locally uniform convergence;
see also M. Gromov, *Hyperbolic manifolds, groups and actions* (1981), and Section II.8 of
M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999).
-/

@[expose] public section

open Set Filter Metric TauCeti Topology
open scoped Topology NNReal

namespace TopComb.IdealBoundary

/-! ### Functions with Lipschitz constant 1 -/

section Lipschitz

variable {X Z : Type*} [PseudoMetricSpace X] [TopologicalSpace Z]

/-- A family of `1`-Lipschitz functions that depends continuously on a parameter at every point is
continuous for locally uniform convergence. -/
theorem continuous_of_lipschitzWith {F : Z → C(X, ℝ)} (hF : ∀ z, LipschitzWith 1 (F z))
    (h : ∀ x, Continuous fun z => F z x) : Continuous F :=
  ContinuousMap.continuous_of_continuous_uncurry F
    (continuous_prod_of_continuous_lipschitzWith' (fun q : Z × X => F q.1 q.2) 1 hF h)

/-- For `1`-Lipschitz functions locally uniform convergence is pointwise convergence. -/
theorem tendsto_iff_forall_of_lipschitzWith {ι : Type*} {l : Filter ι} {F : ι → C(X, ℝ)}
    {f : C(X, ℝ)} (hF : ∀ i, LipschitzWith 1 (F i)) (hf : LipschitzWith 1 f) :
    Tendsto F l (𝓝 f) ↔ ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x)) := by
  constructor
  · intro h x
    exact ((continuous_eval_const x).tendsto f).comp h
  · intro h
    let S := {g : X → ℝ // LipschitzWith 1 g}
    let G : S → C(X, ℝ) := fun g => ⟨g.1, g.2.continuous⟩
    have hG : Continuous G := continuous_of_lipschitzWith (fun g => g.2)
      fun x => (continuous_apply x).comp continuous_subtype_val
    have h1 : Tendsto (fun i => (⟨F i, hF i⟩ : S)) l (𝓝 ⟨f, hf⟩) :=
      tendsto_subtype_rng.2 (tendsto_pi_nhds.2 h)
    exact (hG.tendsto ⟨f, hf⟩).comp h1

/-- The `1`-Lipschitz functions that vanish at `y`. -/
def normalizedLipschitz (y : X) : Set C(X, ℝ) := {f | LipschitzWith 1 f ∧ f y = 0}

/-- **The `1`-Lipschitz functions that vanish at a given point form a compact set** for locally
uniform convergence. The space is an arbitrary metric space. -/
theorem isCompact_normalizedLipschitz (y : X) : IsCompact (normalizedLipschitz y) := by
  let K : Set (X → ℝ) := {f | LipschitzWith 1 f ∧ f y = 0}
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun x : X =>
      (isCompact_Icc : IsCompact (Icc (-dist x y) (dist x y)))).of_isClosed_subset ?_ ?_
    · have h1 : K = (⋂ (a : X) (b : X), {f | dist (f a) (f b) ≤ dist a b}) ∩ {f | f y = 0} := by
        ext f
        simp only [K, mem_ofPred_eq, mem_inter_iff, mem_iInter, lipschitzWith_iff_dist_le_mul,
          NNReal.coe_one, one_mul]
      rw [h1]
      exact (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_eq (continuous_apply y) continuous_const)
    · rintro f ⟨h1, h2⟩ x -
      have h3 := h1.dist_le_mul x y
      rw [h2, dist_zero_right, NNReal.coe_one, one_mul] at h3
      exact abs_le.1 h3
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let G : K → C(X, ℝ) := fun g => ⟨g.1, g.2.1.continuous⟩
  have hG : Continuous G := continuous_of_lipschitzWith (fun g => g.2.1)
    fun x => (continuous_apply x).comp continuous_subtype_val
  have h1 : normalizedLipschitz y = range G := by
    ext f
    exact ⟨fun h => ⟨⟨f, h⟩, rfl⟩, by rintro ⟨g, rfl⟩; exact g.2⟩
  rw [h1]
  exact isCompact_range hG

end Lipschitz

/-! ### Normalized distance functions -/

section Compactification

variable {X : Type*} [PseudoMetricSpace X]

/-- The **normalized distance function** `z ↦ d(x, z) - d(x, y)` of the point `x`. -/
def normalizedDist (y x : X) : C(X, ℝ) := ⟨fun z => dist x z - dist x y, by fun_prop⟩

@[simp]
theorem normalizedDist_apply (y x z : X) : normalizedDist y x z = dist x z - dist x y := rfl

theorem lipschitzWith_normalizedDist (y x : X) : LipschitzWith 1 (normalizedDist y x) :=
  LipschitzWith.of_le_add fun a b => by
    simp only [normalizedDist_apply]
    linarith [dist_triangle x b a, dist_comm a b]

theorem normalizedDist_mem (y x : X) : normalizedDist y x ∈ normalizedLipschitz y :=
  ⟨lipschitzWith_normalizedDist y x, by simp⟩

theorem continuous_normalizedDist (y : X) : Continuous (normalizedDist y) :=
  continuous_of_lipschitzWith (lipschitzWith_normalizedDist y) fun z => by
    simp only [normalizedDist_apply]
    fun_prop

/-- The **Busemann compactification** of a metric space: the closure of the set of the normalized
distance functions for locally uniform convergence. -/
def busemannCompactification (y : X) : Set C(X, ℝ) := closure (range (normalizedDist y))

/-- The **Busemann boundary** of a metric space: the functions in the closure of the set of the
normalized distance functions that are not normalized distance functions. -/
def busemannBoundary (y : X) : Set C(X, ℝ) :=
  busemannCompactification y \ range (normalizedDist y)

theorem isClosed_normalizedLipschitz (y : X) : IsClosed (normalizedLipschitz y) :=
  (isCompact_normalizedLipschitz y).isClosed

theorem busemannCompactification_subset (y : X) :
    busemannCompactification y ⊆ normalizedLipschitz y :=
  closure_minimal (range_subset_iff.2 (normalizedDist_mem y)) (isClosed_normalizedLipschitz y)

/-- **The Busemann compactification is compact.** -/
theorem isCompact_busemannCompactification (y : X) : IsCompact (busemannCompactification y) :=
  (isCompact_normalizedLipschitz y).of_isClosed_subset isClosed_closure
    (busemannCompactification_subset y)

instance (y : X) : CompactSpace (busemannCompactification y) :=
  isCompact_iff_compactSpace.1 (isCompact_busemannCompactification y)

/-- The point of the compactification that is given by a point of the space. -/
def toCompactification (y x : X) : busemannCompactification y :=
  ⟨normalizedDist y x, subset_closure (mem_range_self x)⟩

@[simp]
theorem coe_toCompactification (y x : X) :
    (toCompactification y x : C(X, ℝ)) = normalizedDist y x := rfl

theorem continuous_toCompactification (y : X) : Continuous (toCompactification y) :=
  (continuous_normalizedDist y).subtype_mk _

theorem denseRange_toCompactification (y : X) : DenseRange (toCompactification y) := by
  intro f
  have h1 : (Subtype.val : busemannCompactification y → C(X, ℝ)) '' range (toCompactification y) =
      range (normalizedDist y) := by
    rw [← range_comp]
    rfl
  rw [closure_subtype, h1]
  exact f.2

theorem injective_normalizedDist {X : Type*} [MetricSpace X] (y : X) :
    Function.Injective (normalizedDist y) := fun a b h => by
  have h1 : dist a a - dist a y = dist b a - dist b y := DFunLike.congr_fun h a
  have h2 : dist a b - dist a y = dist b b - dist b y := DFunLike.congr_fun h b
  rw [dist_self] at h1 h2
  exact dist_le_zero.1 (by linarith [dist_comm a b])

end Compactification

/-! ### The embedding of the space -/

section Embedding

variable (X : Type*) [MetricSpace X]

/-- Around every point `x` there is a radius `r > 0` such that every point `w` at distance at least
`r` from `x` has a point between `x` and `w` at distance `r` from `x`. This holds in geodesic
spaces, and also for the vertices of a connected graph. -/
class HasNearPoints : Prop where
  exists_near (x : X) : ∃ r > 0, ∀ w, r ≤ dist x w → ∃ z, dist x z = r ∧ dist z w = dist x w - r

instance (priority := 100) [IsGeodesicSpace X] : HasNearPoints X where
  exists_near x := ⟨1, one_pos, fun w hw => by
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x w
    have h0 : (0 : ℝ) < dist x w := one_pos.trans_le hw
    have hi : (dist x w)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ hw⟩
    refine ⟨γ (dist x w)⁻¹, ?_, ?_⟩
    · have h1 := hγ.dist_eq 0 (left_mem_Icc.2 zero_le_one) _ hi
      rw [hγ.source, zero_sub, abs_neg, abs_of_nonneg hi.1, inv_mul_cancel₀ h0.ne'] at h1
      exact h1
    · have h1 := hγ.dist_eq _ hi 1 (right_mem_Icc.2 zero_le_one)
      rw [hγ.target, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hi.2), sub_mul,
        inv_mul_cancel₀ h0.ne', one_mul] at h1
      exact h1⟩

variable {X}

/-- If the normalized distance function of `u` is close to that of `x` on the ball with radius `r`,
then `u` is in the ball. -/
private theorem dist_lt_of_near {y x u : X} {r : ℝ} (hr : 0 < r)
    (h : ∀ w, r ≤ dist x w → ∃ z, dist x z = r ∧ dist z w = dist x w - r)
    (hu : ∀ z ∈ closedBall x r, |normalizedDist y u z - normalizedDist y x z| < r) :
    dist x u < r := by
  by_contra! hc
  obtain ⟨z, h1, h2⟩ := h u hc
  have h3 := abs_lt.1 (hu x (mem_closedBall_self hr.le))
  have h4 := abs_lt.1 (hu z (by rw [mem_closedBall', h1]))
  simp only [normalizedDist_apply, dist_self] at h3 h4
  rw [h1, dist_comm u z, h2, dist_comm x y] at h4
  rw [dist_comm x y] at h3
  linarith [h3.2, h4.1, dist_comm u x]

variable [ProperSpace X]

/-- The functions that are close to `normalizedDist y x` on the ball with centre `x` and radius
`r`. -/
private theorem eventually_near (y x : X) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : C(X, ℝ) in 𝓝 (normalizedDist y x), ∀ z ∈ closedBall x r,
      |f z - normalizedDist y x z| < ε := by
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 (normalizedDist y x))) (closedBall x r) (isCompact_closedBall x r)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with f hf z hz
  rw [← Real.dist_eq, dist_comm]
  exact hf z hz

variable [HasNearPoints X]

/-- **Points converge in `X` if their normalized distance functions converge** to the normalized
distance function of a point of `X`. -/
theorem tendsto_of_tendsto_normalizedDist {ι : Type*} {l : Filter ι} {u : ι → X} {x y : X}
    (h : Tendsto (fun i => normalizedDist y (u i)) l (𝓝 (normalizedDist y x))) :
    Tendsto u l (𝓝 x) := by
  obtain ⟨r, hr, hx⟩ := HasNearPoints.exists_near x
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h.eventually (eventually_near y x r hr), h.eventually (eventually_near y x r hε)]
    with i h1 h2
  have h3 := (dist_lt_of_near hr hx h1).le
  have h4 := abs_lt.1 (h2 x (mem_closedBall_self hr.le))
  have h5 := abs_lt.1 (h2 (u i) (by rwa [mem_closedBall']))
  simp only [normalizedDist_apply, dist_self] at h4 h5
  linarith [h4.2, h5.1, dist_comm (u i) x]

/-- **The space is an open subset of its Busemann compactification.** -/
theorem isOpenEmbedding_toCompactification (y : X) : IsOpenEmbedding (toCompactification y) := by
  have hind : IsInducing (toCompactification y) := by
    refine isInducing_iff_nhds.2 fun x => le_antisymm
      ((continuous_toCompactification y).tendsto x).le_comap ?_
    have h1 : Tendsto (toCompactification y) (comap (toCompactification y)
        (𝓝 (toCompactification y x))) (𝓝 (toCompactification y x)) := tendsto_comap
    exact tendsto_of_tendsto_normalizedDist (tendsto_subtype_rng.1 h1)
  refine ⟨⟨hind, fun a b h => injective_normalizedDist y (congrArg Subtype.val h)⟩, ?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, hr, hx⟩ := HasNearPoints.exists_near x
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (eventually_near y x r hr)
  refine mem_of_superset ((hUo.preimage continuous_subtype_val).mem_nhds hxU) fun f hf => ?_
  have h1 : (f : C(X, ℝ)) ∈ closure (U ∩ range (normalizedDist y)) :=
    hUo.inter_closure ⟨hf, f.2⟩
  have h2 : closure (U ∩ range (normalizedDist y)) ⊆ normalizedDist y '' closedBall x r := by
    refine closure_minimal ?_
      ((isCompact_closedBall x r).image (continuous_normalizedDist y)).isClosed
    rintro _ ⟨h3, u, rfl⟩
    exact ⟨u, by rw [mem_closedBall']; exact (dist_lt_of_near hr hx (hU _ h3)).le, rfl⟩
  obtain ⟨u, -, hu⟩ := h2 h1
  exact ⟨u, Subtype.ext hu⟩

theorem isClosed_busemannBoundary (y : X) : IsClosed (busemannBoundary y) := by
  have h1 : busemannBoundary y = Subtype.val '' (range (toCompactification y))ᶜ := by
    ext f
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨f, h1⟩, fun ⟨x, hx⟩ => h2 ⟨x, congrArg Subtype.val hx⟩, rfl⟩
    · rintro ⟨g, h1, rfl⟩
      exact ⟨g.2, fun ⟨x, hx⟩ => h1 ⟨x, Subtype.ext hx⟩⟩
  rw [h1]
  exact isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
    (isOpenEmbedding_toCompactification y).isOpen_range.isClosed_compl

/-- **The Busemann boundary of a proper space is compact.** -/
theorem isCompact_busemannBoundary (y : X) : IsCompact (busemannBoundary y) :=
  (isCompact_busemannCompactification y).of_isClosed_subset (isClosed_busemannBoundary y)
    sdiff_subset

/-- A limit of normalized distance functions along points that tend to infinity is not a normalized
distance function. -/
theorem mem_busemannBoundary_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → X} {y : X}
    {f : C(X, ℝ)} (hu : Tendsto (fun i => dist y (u i)) l atTop)
    (hf : Tendsto (fun i => normalizedDist y (u i)) l (𝓝 f)) : f ∈ busemannBoundary y := by
  refine ⟨mem_closure_of_tendsto hf (.of_forall fun i => mem_range_self _), ?_⟩
  rintro ⟨x, rfl⟩
  exact not_tendsto_nhds_of_tendsto_atTop hu _
    (tendsto_const_nhds.dist (tendsto_of_tendsto_normalizedDist hf))

/-- **The Busemann boundary of a proper space** consists of the limits of the functions
`z ↦ d(z, xₙ) - d(xₙ, y)`, locally uniformly, for sequences `xₙ` that tend to infinity. -/
theorem mem_busemannBoundary_iff {y : X} {f : C(X, ℝ)} : f ∈ busemannBoundary y ↔
    ∃ u : ℕ → X, Tendsto (fun n => dist y (u n)) atTop atTop ∧
      Tendsto (fun n => normalizedDist y (u n)) atTop (𝓝 f) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨g, hg, hgf⟩ := mem_closure_iff_seq_limit.1 h1
    choose u hu using hg
    have h3 : Tendsto (fun n => normalizedDist y (u n)) atTop (𝓝 f) := by simpa only [hu] using hgf
    refine ⟨u, ?_, h3⟩
    rw [Filter.tendsto_atTop]
    intro R
    by_contra hR
    have h4 : ∃ᶠ n in atTop, u n ∈ closedBall y R :=
      (not_eventually.1 hR).mono fun n hn => by rw [mem_closedBall']; exact (not_le.1 hn).le
    obtain ⟨x, -, φ, hφ, hx⟩ := (isCompact_closedBall y R).tendsto_subseq' h4
    exact h2 ⟨x, tendsto_nhds_unique (((continuous_normalizedDist y).tendsto x).comp hx)
      (h3.comp hφ.tendsto_atTop)⟩
  · rintro ⟨u, h1, h2⟩
    exact mem_busemannBoundary_of_tendsto h1 h2

/-- The Busemann boundary of an unbounded proper space is not empty. -/
theorem nonempty_busemannBoundary (h : ¬ Bornology.IsBounded (univ : Set X)) (y : X) :
    (busemannBoundary y).Nonempty := by
  by_contra! h0
  refine h ?_
  have h1 : range (normalizedDist y) = busemannCompactification y :=
    subset_closure.antisymm (sdiff_eq_empty.1 h0)
  have h2 : range (toCompactification y) = univ := eq_univ_of_forall fun f => by
    obtain ⟨x, hx⟩ := h1.ge f.2
    exact ⟨x, Subtype.ext hx⟩
  refine IsCompact.isBounded ((isOpenEmbedding_toCompactification y).isInducing.isCompact_iff.2 ?_)
  rw [image_univ, h2]
  exact isCompact_univ

end Embedding

/-! ### Rays, change of the reference point, isometries -/

section Rays

variable {X Y : Type*}

/-- The Busemann function of a ray, normalized to vanish at `y`. -/
noncomputable def busemannMap [PseudoMetricSpace X] {γ : ℝ≥0 → X} (hγ : Isometry γ) (y : X) :
    C(X, ℝ) :=
  ⟨fun z => busemann γ z - busemann γ y, by
    have := (lipschitzWith_busemann hγ).continuous
    fun_prop⟩

@[simp]
theorem busemannMap_apply [PseudoMetricSpace X] {γ : ℝ≥0 → X} (hγ : Isometry γ) (y z : X) :
    busemannMap hγ y z = busemann γ z - busemann γ y := rfl

theorem lipschitzWith_busemannMap [PseudoMetricSpace X] {γ : ℝ≥0 → X} (hγ : Isometry γ) (y : X) :
    LipschitzWith 1 (busemannMap hγ y) :=
  LipschitzWith.of_le_add fun a b => by
    simp only [busemannMap_apply]
    linarith [busemann_le_add_dist hγ a b]

/-- **The normalized distance functions of the points of a ray converge to the Busemann function of
the ray**, locally uniformly. -/
theorem tendsto_normalizedDist_ray [PseudoMetricSpace X] {γ : ℝ≥0 → X} (hγ : Isometry γ) (y : X) :
    Tendsto (fun t => normalizedDist y (γ t)) atTop (𝓝 (busemannMap hγ y)) := by
  refine (tendsto_iff_forall_of_lipschitzWith (fun t => lipschitzWith_normalizedDist y (γ t))
    (lipschitzWith_busemannMap hγ y)).2 fun z => ?_
  refine ((tendsto_busemann hγ z).sub (tendsto_busemann hγ y)).congr fun t => ?_
  rw [normalizedDist_apply, dist_comm z, dist_comm y]
  ring

theorem tendsto_dist_ray [PseudoMetricSpace X] {γ : ℝ≥0 → X} (hγ : Isometry γ) (y : X) :
    Tendsto (fun t => dist y (γ t)) atTop atTop := by
  refine tendsto_atTop_mono (fun t => ?_)
    (tendsto_atTop_add_const_right _ (-dist y (γ 0)) (NNReal.tendsto_coe_atTop.2 tendsto_id))
  have := neg_dist_le_dist_sub hγ y t
  simp only [id]
  linarith

/-- **The Busemann functions of rays belong to the Busemann boundary** of a proper space. -/
theorem busemannMap_mem_busemannBoundary [MetricSpace X] [ProperSpace X] [HasNearPoints X]
    {γ : ℝ≥0 → X} (hγ : Isometry γ) (y : X) : busemannMap hγ y ∈ busemannBoundary y :=
  mem_busemannBoundary_of_tendsto (tendsto_dist_ray hγ y) (tendsto_normalizedDist_ray hγ y)

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The function `f - f(y)`, which vanishes at `y`. -/
def renormalize (y : X) (f : C(X, ℝ)) : C(X, ℝ) := f - ContinuousMap.const X (f y)

theorem continuous_renormalize (y : X) : Continuous (renormalize y) := by
  unfold renormalize
  have h : Continuous fun f : C(X, ℝ) => ContinuousMap.const X (f y) :=
    ContinuousMap.continuous_const'.comp (continuous_eval_const y)
  exact continuous_id.sub h

theorem renormalize_normalizedDist (y y' x : X) :
    renormalize y (normalizedDist y' x) = normalizedDist y x := by
  ext z
  simp [renormalize]

theorem renormalize_mem {y y' : X} {f : C(X, ℝ)} (hf : f ∈ busemannCompactification y') :
    renormalize y f ∈ busemannCompactification y := by
  refine map_mem_closure (continuous_renormalize y) hf ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x, (renormalize_normalizedDist y y' x).symm⟩

theorem renormalize_renormalize {y y' : X} {f : C(X, ℝ)} (hf : f y = 0) :
    renormalize y (renormalize y' f) = f := by
  ext z
  simp [renormalize, hf]

/-- **The Busemann compactification does not depend on the reference point**: the map
`f ↦ f - f(y')`. -/
def changeBase (y y' : X) : busemannCompactification y ≃ₜ busemannCompactification y' where
  toFun f := ⟨renormalize y' f, renormalize_mem f.2⟩
  invFun f := ⟨renormalize y f, renormalize_mem f.2⟩
  left_inv f := Subtype.ext (renormalize_renormalize (busemannCompactification_subset y f.2).2)
  right_inv f := Subtype.ext (renormalize_renormalize (busemannCompactification_subset y' f.2).2)
  continuous_toFun := ((continuous_renormalize y').comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_renormalize y).comp continuous_subtype_val).subtype_mk _

theorem changeBase_toCompactification (y y' x : X) :
    changeBase y y' (toCompactification y x) = toCompactification y' x :=
  Subtype.ext (renormalize_normalizedDist y' y x)

private theorem comp_mem_of_mem {e : X ≃ᵢ Y} {y : X} {f : C(Y, ℝ)}
    (hf : f ∈ busemannCompactification (e y)) :
    f.comp ⟨e, e.continuous⟩ ∈ busemannCompactification y := by
  refine map_mem_closure (f := fun g : C(Y, ℝ) => g.comp (⟨e, e.continuous⟩ : C(X, Y)))
    (ContinuousMap.continuous_precomp _) hf ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨e.symm x, ?_⟩
  ext z
  simp only [normalizedDist_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [← e.dist_eq, ← e.dist_eq (e.symm x), e.apply_symm_apply]

/-- **Isometries act on the Busemann compactification**: `f` belongs to the compactification of `Y`
with the reference point `e y` if and only if `f ∘ e` belongs to that of `X` with the reference
point `y`. -/
theorem comp_mem_busemannCompactification_iff (e : X ≃ᵢ Y) (y : X) (f : C(Y, ℝ)) :
    f.comp ⟨e, e.continuous⟩ ∈ busemannCompactification y ↔
      f ∈ busemannCompactification (e y) := by
  refine ⟨fun h => ?_, comp_mem_of_mem⟩
  have h0 : f.comp ⟨e, e.continuous⟩ ∈ busemannCompactification (e.symm (e y)) := by
    rwa [e.symm_apply_apply]
  have h1 := comp_mem_of_mem h0
  convert h1 using 1
  ext z
  simp

end Rays

end TopComb.IdealBoundary
