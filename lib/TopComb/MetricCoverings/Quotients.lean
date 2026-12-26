module

public import TopComb.MetricCoverings.Coverings
public import TopComb.MetricCoverings.LiftedMetric
public import TopComb.MetricGluing.Orbits
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
import TauCeti.Topology.SeparatedMap

/-!
# Quotients by groups of isometries as coverings

Let a group `G` act by isometries on an extended metric space `X`, and let `p : X → Y` be the
projection to the space of orbits with the distance of orbits. This is expressed by
`IsMetricOrbitMap G p`: the map `p` is surjective and
`edist (p x) (p y) = ⨅ g, edist x (g • y)`. The projection to the metric quotient
`MetricQuotient (smulRel G)` and the one to the orbit space of a metric space have this property.

* `IsMetricOrbitMap.isLocalIsometryAt_iff`: `p` is a local isometry at `x` if and only if there is
  `ε > 0` such that each `g : G` fixes the ball of radius `ε` at `x` pointwise or moves `x` by at
  least `ε`. For a discrete orbit of `x` this means that the elements that fix `x` fix all points
  near `x` (`IsMetricOrbitMap.isLocalIsometryAt_iff_of_isDiscrete_orbit`).
* `IsMetricOrbitMap.isLocalIsometry_iff_free`: for a faithful action with discrete orbits on a
  connected space, `p` is a local isometry if and only if the action is free.
* `IsTotallyDiscontinuous G X`: every point `x` has a neighbourhood `U` that is disjoint from `g •
  U` if `g • x ≠ x`. For actions by isometries this means that the orbits are discrete
  (`isTotallyDiscontinuous_iff_isDiscrete_orbit`).
* `IsMetricOrbitMap.isQuotientCoveringMap`: for a free action with discrete orbits, `p` is a
  covering map and a local isometry.
* `existsUnique_isLengthMetric_base`: the length metrics on the base of a regular covering
  correspond to the length metrics on the covering space that are invariant under the group
  (`lengthMetric_correspondence`); `lengthMetric_correspondence_addSubgroup` is the case of the
  quotient by a discrete subgroup, for example of a torus.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.4.1 and
  3.4.2.
-/

@[expose] public section

open Set Filter TauCeti Metric TopComb.LengthStructures TopComb.MetricGluing
open scoped ENNReal NNReal Topology

namespace TopComb.MetricCoverings

/-! ### Free and totally discontinuous actions -/

section Actions

variable (G X : Type*) [Group G]

/-- An action on a topological space is **totally discontinuous** if every point `x` has a
neighbourhood `U` such that `g • U` and `U` are disjoint for all `g` with `g • x ≠ x` (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 3.4.14). -/
def IsTotallyDiscontinuous [TopologicalSpace X] [MulAction G X] : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, g • x ≠ x → Disjoint ((g • ·) '' U) U

variable {G X}

/-- Properly discontinuous actions on locally compact Hausdorff spaces are totally
discontinuous. -/
theorem isTotallyDiscontinuous_of_properlyDiscontinuousSMul [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] : IsTotallyDiscontinuous G X := fun x => by
  obtain ⟨U, hU, h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G x
  refine ⟨U, hU, fun g hg => ?_⟩
  by_contra hne
  exact hg (h g (not_disjoint_iff_nonempty_inter.1 hne))

section Topological

variable [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The projection of a free totally discontinuous action is a covering**, and its fibres are the
orbits (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Proposition 3.4.15). -/
theorem IsTotallyDiscontinuous.isQuotientCoveringMap (h : IsTotallyDiscontinuous G X)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G X)) G where
  __ := isQuotientMap_quotient_mk'
  __ := ‹ContinuousConstSMul G X›
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint x := by
    obtain ⟨U, hU, h⟩ := h x
    refine ⟨U, hU, fun g hg => by_contra fun hg1 => ?_⟩
    exact not_disjoint_iff_nonempty_inter.2 hg (h g fun hx => hg1 (hfree g x hx))

/-- The projection of an action to the space of orbits is a covering map with the orbits as
fibres if and only if the action is free and totally discontinuous. -/
theorem isQuotientCoveringMap_quotientMk_iff :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G X)) G ↔
      (∀ (g : G) (x : X), g • x = x → g = 1) ∧ IsTotallyDiscontinuous G X := by
  refine ⟨fun h => ⟨fun g x hx => ?_, fun x => ?_⟩, fun h => h.2.isQuotientCoveringMap h.1⟩
  · have := h.isCancelSMul
    exact isCancelSMul_iff_eq_one_of_smul_eq.1 this g x hx
  · obtain ⟨U, hU, h⟩ := h.disjoint x
    refine ⟨U, hU, fun g hg => by_contra fun hne => hg ?_⟩
    rw [h g (not_disjoint_iff_nonempty_inter.1 hne), one_smul]

end Topological

/-- **The deck transformations of a covering with connected covering space** act freely and totally
discontinuously. -/
theorem free_and_isTotallyDiscontinuous_deck {X Y : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsCoveringMap f) :
    (∀ (g : deck f) (x : X), g • x = x → g = 1) ∧ IsTotallyDiscontinuous (deck f) X := by
  have hfree (g : deck f) (x : X) (h : g • x = x) : g = 1 := by
    refine Subtype.ext (Homeomorph.ext fun y => ?_)
    exact congrFun (hf.eq_of_comp_eq g.1.continuous continuous_id
      (deck.mem_iff.1 g.2) x h) y
  refine ⟨hfree, fun x => ?_⟩
  obtain ⟨U, hU, hxU, hinj⟩ := hf.isLocalHomeomorph.isLocallyInjective x
  refine ⟨U, hU.mem_nhds hxU, fun g hg => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hgz
  exact hg (by rw [hfree g z (hinj hgz hz (congrFun (deck.mem_iff.1 g.2) z)), one_smul])

section Isometric

variable [PseudoEMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- The orbit of `x` is discrete if and only if the points `g • x` different from `x` have a
positive distance from `x`. -/
theorem isDiscrete_orbit_iff {x : X} : IsDiscrete (MulAction.orbit G x) ↔
    ∃ ε > 0, ∀ g : G, g • x = x ∨ ε ≤ edist x (g • x) := by
  constructor
  · intro h
    obtain ⟨U, hU, h1⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 h x (MulAction.mem_orbit_self x)
    have hx : x ∈ U := (h1.ge rfl).1
    obtain ⟨ε, hε, hεU⟩ := EMetric.mem_nhds_iff.1 (hU.mem_nhds hx)
    refine ⟨ε, hε, fun g => or_iff_not_imp_right.2 fun hg => ?_⟩
    exact h1.le ⟨hεU (mem_eball'.2 (not_le.1 hg)), MulAction.mem_orbit x g⟩
  · rintro ⟨ε, hε, h⟩
    refine isDiscrete_iff_forall_mem_exists_isOpen.2 ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨eball (g • x) ε, isOpen_eball, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨hy, k, rfl⟩
      rw [mem_eball', ← edist_smul_left g⁻¹, inv_smul_smul, ← mul_smul] at hy
      have h1 := (h (g⁻¹ * k)).resolve_right (not_le.2 hy)
      rw [mul_smul, inv_smul_eq_iff] at h1
      exact h1
    · rintro _ rfl
      exact ⟨mem_eball_self hε, MulAction.mem_orbit x g⟩

/-- **An action by isometries is totally discontinuous if and only if its orbits are
discrete.** -/
theorem isTotallyDiscontinuous_iff_isDiscrete_orbit :
    IsTotallyDiscontinuous G X ↔ ∀ x : X, IsDiscrete (MulAction.orbit G x) := by
  refine forall_congr' fun x => ⟨fun ⟨U, hU, h⟩ => ?_, fun h => ?_⟩
  · obtain ⟨ε, hε, hεU⟩ := EMetric.mem_nhds_iff.1 hU
    refine isDiscrete_orbit_iff.2 ⟨ε, hε, fun g => or_iff_not_imp_left.2 fun hg => not_lt.1 ?_⟩
    exact fun hlt => Set.disjoint_left.1 (h g hg) ⟨x, mem_of_mem_nhds hU, rfl⟩
      (hεU (mem_eball'.2 hlt))
  · obtain ⟨ε, hε, h⟩ := isDiscrete_orbit_iff.1 h
    refine ⟨eball x (ε / 2), eball_mem_nhds x (ENNReal.half_pos hε.ne'), fun g hg =>
      Set.disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hgz
    refine ((h g).resolve_left hg).not_gt ?_
    calc edist x (g • x) ≤ edist x (g • z) + edist (g • z) (g • x) := edist_triangle _ _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (mem_eball'.1 hgz) (by rwa [edist_smul_left])
      _ = ε := ENNReal.add_halves ε

/-- Discrete orbits of a group of isometries are closed. -/
theorem isClosed_orbit_of_isDiscrete {X : Type*} [EMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] {x : X} (h : IsDiscrete (MulAction.orbit G x)) :
    IsClosed (MulAction.orbit G x) := by
  obtain ⟨ε, hε, h⟩ := isDiscrete_orbit_iff.1 h
  have hε2 := ENNReal.half_pos hε.ne'
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := EMetric.mem_closure_iff.1 hy (ε / 2) hε2
  refine ⟨g, (edist_eq_zero.1 (nonpos_iff_eq_zero.1 (le_of_forall_gt fun c hc => ?_))).symm⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := EMetric.mem_closure_iff.1 hy (min c (ε / 2)) (lt_min hc hε2)
  have h1 : edist x ((g⁻¹ * k) • x) < ε := by
    rw [← edist_smul_left g, smul_smul, mul_inv_cancel_left]
    calc edist (g • x) (k • x) ≤ edist y (g • x) + edist y (k • x) := edist_triangle_left _ _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hg (hk.trans_le (min_le_right _ _))
      _ = ε := ENNReal.add_halves ε
  have h2 := (h (g⁻¹ * k)).resolve_right (not_le.2 h1)
  rw [mul_smul, inv_smul_eq_iff] at h2
  exact (congrArg (edist y) h2).symm.trans_lt (hk.trans_le (min_le_left _ _))

end Isometric

end Actions

/-! ### Projections with the distance of orbits -/

/-- A surjective map `p : X → Y` is a **metric orbit map** for the action of `G` on `X` if the
distance of `p x` and `p y` is the distance of the orbits of `x` and `y`. -/
structure IsMetricOrbitMap (G : Type*) {X Y : Type*} [Group G] [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [MulAction G X] (p : X → Y) : Prop where
  surjective : Function.Surjective p
  map_smul (g : G) (x : X) : p (g • x) = p x
  edist_eq (x y : X) : edist (p x) (p y) = ⨅ g : G, edist x (g • y)

/-- The projection to the metric quotient by the orbits is a metric orbit map. -/
theorem isMetricOrbitMap_mk {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] : IsMetricOrbitMap G (MetricQuotient.mk (smulRel G (X := X))) :=
  ⟨MetricQuotient.mk_surjective, fun g x => MetricQuotient.mk_eq_of_rel (smulRel_smul g x),
    fun x y => by rw [MetricQuotient.edist_mk, gluingEDist_smulRel]⟩

/-- The projection of a metric space to its orbit space is a metric orbit map. -/
theorem isMetricOrbitMap_quotientMk {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] : IsMetricOrbitMap G (Quotient.mk (MulAction.orbitRel G X)) :=
  ⟨Quotient.mk_surjective, fun g x => Quotient.sound (smulRel_smul g x), fun x y => by
    rw [edist_orbitRel_eq_gluingEDist_smulRel, gluingEDist_smulRel]⟩

namespace IsMetricOrbitMap

section Pseudo

variable {G X Y : Type*} [Group G] [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [MulAction G X]
  {p : X → Y} {x : X}

theorem edist_le (hp : IsMetricOrbitMap G p) (g : G) (x y : X) :
    edist (p x) (p y) ≤ edist x (g • y) := (hp.edist_eq x y).trans_le (iInf_le _ g)

theorem lipschitzWith (hp : IsMetricOrbitMap G p) : LipschitzWith 1 p := fun x y => by
  simpa using hp.edist_le 1 x y

theorem image_eball (hp : IsMetricOrbitMap G p) (x : X) (r : ℝ≥0∞) :
    p '' eball x r = eball (p x) r := by
  ext y
  constructor
  · rintro ⟨x', hx', rfl⟩
    exact (show edist (p x') (p x) ≤ edist x' x by simpa using hp.lipschitzWith x' x).trans_lt hx'
  · intro hy
    obtain ⟨y, rfl⟩ := hp.surjective y
    rw [mem_eball', hp.edist_eq, iInf_lt_iff] at hy
    obtain ⟨g, hg⟩ := hy
    exact ⟨g • y, mem_eball'.2 hg, hp.map_smul g y⟩

theorem isOpenQuotientMap (hp : IsMetricOrbitMap G p) : IsOpenQuotientMap p := by
  refine ⟨hp.surjective, hp.lipschitzWith.continuous, IsOpenMap.of_nhds_le fun x s hs => ?_⟩
  obtain ⟨ε, hε, h⟩ := EMetric.mem_nhds_iff.1 (Filter.mem_map.1 hs)
  refine Filter.mem_of_superset (eball_mem_nhds _ hε) ?_
  rw [← hp.image_eball]
  exact image_subset_iff.2 h

/-- The distance of `p x` and `p y` is the distance of `x` from the orbit of `y`. -/
theorem edist_eq_infEDist (hp : IsMetricOrbitMap G p) (x y : X) :
    edist (p x) (p y) = infEDist x (MulAction.orbit G y) := by
  rw [hp.edist_eq, infEDist, MulAction.orbit, iInf_range]

/-- The space of orbits of a group of isometries of a length space is a length space. -/
theorem isLengthSpace [IsLengthSpace X] (hp : IsMetricOrbitMap G p) : IsLengthSpace Y := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun y z c hc => ?_
  obtain ⟨x, rfl⟩ := hp.surjective y
  obtain ⟨z, rfl⟩ := hp.surjective z
  rw [hp.edist_eq, iInf_lt_iff] at hc
  obtain ⟨g, hg⟩ := hc
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt hg
  have h := isCurveJoining_comp hp.lipschitzWith.continuous hγ
  rw [hp.map_smul] at h
  exact ⟨_, h, (eVariationOn_comp_le_of_lipschitzWith_one hp.lipschitzWith γ _).trans_lt hlen⟩

/-- Suppose that each `g : G` fixes the ball of radius `ε` at `x` pointwise or moves `x` by at least
`ε`. Then `p` is a local isometry at `x`. -/
theorem isLocalIsometryAt [IsIsometricSMul G X] (hp : IsMetricOrbitMap G p) {ε : ℝ≥0∞} (hε : 0 < ε)
    (h : ∀ g : G, (∀ w ∈ eball x ε, g • w = w) ∨ ε ≤ edist x (g • x)) : IsLocalIsometryAt p x := by
  have h4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
  have hle : ε / 4 ≤ ε := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by norm_num))
  refine isLocalIsometryAt_iff_exists_eball.2 ⟨ε / 4, h4, fun y hy z hz => ?_, hp.image_eball _ _⟩
  refine le_antisymm (by simpa using hp.lipschitzWith y z) ?_
  rw [hp.edist_eq]
  refine le_iInf fun g => ?_
  rcases h g with hg | hg
  · rw [hg z (eball_subset_eball hle hz)]
  by_contra! hlt
  refine hg.not_gt ?_
  have h1 : edist y (g • z) < ε / 4 + ε / 4 := hlt.trans_le <|
    (edist_triangle_right y z x).trans (add_le_add (le_of_lt hy) (le_of_lt hz))
  calc edist x (g • x) ≤ edist x y + edist y (g • z) + edist (g • z) (g • x) :=
        edist_triangle4 _ _ _ _
    _ < ε / 4 + (ε / 4 + ε / 4) + ε / 4 := by
        refine ENNReal.add_lt_add (ENNReal.add_lt_add (mem_eball'.1 hy) h1) ?_
        rw [edist_smul_left]
        exact hz
    _ = 4 * (ε / 4) := by ring
    _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)

end Pseudo

section Separated

variable {G X Y : Type*} [Group G] [EMetricSpace X] [PseudoEMetricSpace Y] [MulAction G X]
  [IsIsometricSMul G X] {p : X → Y} {x : X}

/-- **Where the projection is a local isometry.** The projection to the space of orbits is a local
isometry at `x` if and only if there is `ε > 0` such that each `g : G` fixes the ball of radius `ε`
at `x` pointwise or moves `x` by at least `ε`. -/
theorem isLocalIsometryAt_iff (hp : IsMetricOrbitMap G p) : IsLocalIsometryAt p x ↔
    ∃ ε > 0, ∀ g : G, (∀ w ∈ eball x ε, g • w = w) ∨ ε ≤ edist x (g • x) := by
  refine ⟨fun h => ?_, fun ⟨ε, hε, h⟩ => hp.isLocalIsometryAt hε h⟩
  obtain ⟨r, hr, h, -⟩ := isLocalIsometryAt_iff_exists_eball.1 h
  have hr2 : r / 2 ≤ r := ENNReal.half_le_self
  refine ⟨r / 2, ENNReal.half_pos hr.ne', fun g => or_iff_not_imp_right.2 fun hg w hw => ?_⟩
  have h1 : g • w ∈ eball x r := by
    rw [mem_eball]
    calc edist (g • w) x ≤ edist (g • w) (g • x) + edist (g • x) x := edist_triangle _ _ _
      _ < r / 2 + r / 2 := by
        refine ENNReal.add_lt_add ?_ (by rw [edist_comm]; exact not_le.1 hg)
        rw [edist_smul_left]
        exact hw
      _ = r := ENNReal.add_halves r
  have h2 := h _ h1 w (eball_subset_eball hr2 hw)
  rw [hp.map_smul, edist_self] at h2
  exact edist_eq_zero.1 h2.symm

/-- **Local isometries and stabilizers.** If the orbit of `x` is discrete, then the projection to
the space of orbits is a local isometry at `x` if and only if the elements that fix `x` fix all
points of a neighbourhood of `x`. -/
theorem isLocalIsometryAt_iff_of_isDiscrete_orbit (hp : IsMetricOrbitMap G p)
    (hx : IsDiscrete (MulAction.orbit G x)) :
    IsLocalIsometryAt p x ↔ ∃ U ∈ 𝓝 x, ∀ g : G, g • x = x → ∀ w ∈ U, g • w = w := by
  rw [hp.isLocalIsometryAt_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨eball x ε, eball_mem_nhds x hε, fun g hg => (h g).resolve_right ?_⟩
    rw [hg, edist_self]
    exact not_le.2 hε
  · rintro ⟨U, hU, h⟩
    obtain ⟨ε, hε, h1⟩ := isDiscrete_orbit_iff.1 hx
    obtain ⟨δ, hδ, hδU⟩ := EMetric.mem_nhds_iff.1 hU
    refine ⟨min ε δ, lt_min hε hδ, fun g => (h1 g).imp (fun h2 w hw => ?_) (min_le_left _ _).trans⟩
    exact h g h2 w (hδU (eball_subset_eball (min_le_right _ _) hw))

/-- If the orbit of `x` is discrete and only the identity fixes `x`, then the projection to the
space of orbits is a local isometry at `x` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.4.6). -/
theorem isLocalIsometryAt_of_free (hp : IsMetricOrbitMap G p)
    (hx : IsDiscrete (MulAction.orbit G x)) (h : ∀ g : G, g • x = x → g = 1) :
    IsLocalIsometryAt p x :=
  (hp.isLocalIsometryAt_iff_of_isDiscrete_orbit hx).2
    ⟨univ, univ_mem, fun g hg w _ => by rw [h g hg, one_smul]⟩

/-- For a free action with discrete orbits the projection is a local isometry. -/
theorem isLocalIsometry_of_free (hp : IsMetricOrbitMap G p)
    (hd : ∀ x : X, IsDiscrete (MulAction.orbit G x))
    (h : ∀ (g : G) (x : X), g • x = x → g = 1) : IsLocalIsometry p :=
  fun x => hp.isLocalIsometryAt_of_free (hd x) fun g => h g x

/-- **Local isometries and free actions** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.4.6). Let a group act faithfully by isometries with discrete orbits on a
connected space. The projection to the space of orbits is a local isometry if and only if the
action is free. -/
theorem isLocalIsometry_iff_free [PreconnectedSpace X] [FaithfulSMul G X]
    (hp : IsMetricOrbitMap G p) (hd : ∀ x : X, IsDiscrete (MulAction.orbit G x)) :
    IsLocalIsometry p ↔ ∀ (g : G) (x : X), g • x = x → g = 1 := by
  refine ⟨fun h g x hx => ?_, hp.isLocalIsometry_of_free hd⟩
  -- the set of points near which `g` is the identity is open and closed
  have h1 (y : X) (hy : g • y = y) : ∀ᶠ w in 𝓝 y, g • w = w := by
    obtain ⟨U, hU, h2⟩ := (hp.isLocalIsometryAt_iff_of_isDiscrete_orbit (hd y)).1 (h y)
    exact Filter.mem_of_superset hU (h2 g hy)
  have h2 : IsClopen {w : X | g • w = w} :=
    ⟨isClosed_eq (isometry_smul X g).continuous continuous_id, isOpen_iff_mem_nhds.2 h1⟩
  have h3 := h2.eq_univ ⟨x, hx⟩
  exact FaithfulSMul.eq_of_smul_eq_smul fun w : X => by
    rw [one_smul]
    exact h3.ge (mem_univ w)

/-- If the orbits are discrete, then the fibres of `p` are the orbits. -/
theorem apply_eq_iff_mem_orbit (hp : IsMetricOrbitMap G p) {y : X}
    (hd : IsDiscrete (MulAction.orbit G y)) : p x = p y ↔ x ∈ MulAction.orbit G y := by
  constructor
  · intro h
    have h1 := hp.edist_eq_infEDist x y
    rw [h, edist_self] at h1
    exact (isClosed_orbit_of_isDiscrete hd).closure_eq ▸ mem_closure_iff_infEDist_zero.2 h1.symm
  · rintro ⟨g, rfl⟩
    exact hp.map_smul g y

/-- **The quotient by a free action with discrete orbits is a covering**, with the orbits as
fibres. By `IsMetricOrbitMap.isLocalIsometry_of_free` it is a local isometry. -/
theorem isQuotientCoveringMap (hp : IsMetricOrbitMap G p)
    (hd : ∀ x : X, IsDiscrete (MulAction.orbit G x))
    (h : ∀ (g : G) (x : X), g • x = x → g = 1) : IsQuotientCoveringMap p G where
  __ := hp.isOpenQuotientMap.isQuotientMap
  continuous_const_smul g := (isometry_smul X g).continuous
  apply_eq_iff_mem_orbit := hp.apply_eq_iff_mem_orbit (hd _)
  disjoint x := by
    obtain ⟨U, hU, h1⟩ := isTotallyDiscontinuous_iff_isDiscrete_orbit.2 hd x
    refine ⟨U, hU, fun g hg => by_contra fun hg1 => ?_⟩
    exact not_disjoint_iff_nonempty_inter.2 hg (h1 g fun hx => hg1 (h g x hx))

end Separated

/-- **The space of orbits is unique**: two metric orbit maps for the same action have isometric
targets. -/
theorem exists_isometryEquiv {G X Y Z : Type*} [Group G] [PseudoEMetricSpace X] [EMetricSpace Y]
    [EMetricSpace Z] [MulAction G X] {p : X → Y} {q : X → Z} (hp : IsMetricOrbitMap G p)
    (hq : IsMetricOrbitMap G q) : ∃ e : Y ≃ᵢ Z, ∀ x, e (p x) = q x := by
  have h (x y : X) : edist (q x) (q y) = edist (p x) (p y) := by rw [hp.edist_eq, hq.edist_eq]
  have h1 (x : X) : q (Function.surjInv hp.surjective (p x)) = q x := by
    rw [← edist_eq_zero, h, Function.surjInv_eq hp.surjective, edist_self]
  refine ⟨IsometryEquiv.mk' (fun y => q (Function.surjInv hp.surjective y))
    (fun z => p (Function.surjInv hq.surjective z)) (fun z => ?_) fun y z => ?_, h1⟩
  · rw [h1, Function.surjInv_eq hq.surjective]
  · rw [h, Function.surjInv_eq hp.surjective, Function.surjInv_eq hp.surjective]

end IsMetricOrbitMap

/-! ### Regular coverings -/

/-- **The base of a regular covering is the space of orbits.** Let `f : X → Y` be a covering map of
length spaces that preserves the length of curves, and whose fibres are the orbits of `G`. Then the
distance of `Y` is the distance of the orbits. -/
theorem _root_.IsQuotientCoveringMap.isMetricOrbitMap {G X Y : Type*} [Group G]
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [IsLengthSpace X] [IsLengthSpace Y]
    [MulAction G X] {f : X → Y} (hf : IsQuotientCoveringMap f G) (h : IsArcwiseIsometry f) :
    IsMetricOrbitMap G f := by
  refine ⟨hf.surjective, fun g x => hf.map_smul g, fun x y => ?_⟩
  have h1 : f ⁻¹' {f y} = MulAction.orbit G y := Set.ext fun z => hf.apply_eq_iff_mem_orbit
  rw [hf.isCoveringMap.hasCurveLifting.edist_eq_infEDist h, h1, infEDist, MulAction.orbit,
    iInf_range]

section Regular

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
  {f : X → Y}

/-- The acting group of a covering acts by isometries for the length metrics of `X` that make `f` a
local isometry to a metric of `Y`. -/
theorem _root_.IsQuotientCoveringMap.isIsometricSMul (hf : IsQuotientCoveringMap f G)
    {dX : EMetricSpace X} {dY : EMetricSpace Y} (hX : IsLengthMetric dX)
    (h : @IsLocalIsometry X Y dX.toPseudoEMetricSpace dY.toPseudoEMetricSpace f) :
    @IsIsometricSMul G X dX.toPseudoEMetricSpace _ := by
  obtain ⟨rfl, hX⟩ := hX
  have := hf.toContinuousConstSMul
  have h1 : IsArcwiseIsometry f := h.isArcwiseIsometry
  exact ⟨fun g => isometry_of_comp_eq h1 h1 (e := Homeomorph.smul g)
    (funext fun x => hf.map_smul g)⟩

/-- **Length metrics on the base of a covering.** Let `f : X → Y` be a covering map whose fibres are
the orbits of `G`. For every length metric of `X` that is invariant under `G` there is exactly one
length metric of `Y` for which `f` is a local isometry. -/
theorem existsUnique_isLengthMetric_base (hf : IsQuotientCoveringMap f G) {dX : EMetricSpace X}
    (hX : IsLengthMetric dX) (hG : @IsIsometricSMul G X dX.toPseudoEMetricSpace _) :
    ∃! dY : EMetricSpace Y, IsLengthMetric dY ∧
      @IsLocalIsometry X Y dX.toPseudoEMetricSpace dY.toPseudoEMetricSpace f := by
  obtain ⟨rfl, hX⟩ := hX
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- transport the metric of the metric quotient
    let q := MetricQuotient.mk (smulRel G (X := X))
    have hq : IsMetricOrbitMap G q := isMetricOrbitMap_mk
    have := hf.isCancelSMul
    have hfree (g : G) (x : X) (hx : g • x = x) : g = 1 :=
      isCancelSMul_iff_eq_one_of_smul_eq.1 this g x hx
    have hd (x : X) : IsDiscrete (MulAction.orbit G x) := by
      refine isTotallyDiscontinuous_iff_isDiscrete_orbit.1 (fun x => ?_) x
      obtain ⟨U, hU, h⟩ := hf.disjoint x
      refine ⟨U, hU, fun g hg => by_contra fun hne => hg ?_⟩
      rw [h g (not_disjoint_iff_nonempty_inter.1 hne), one_smul]
    have hfq (a b : X) : f a = f b ↔ q a = q b :=
      hf.apply_eq_iff_mem_orbit.trans (hq.apply_eq_iff_mem_orbit (hd b)).symm
    have h1 (x : X) : q (Function.surjInv hf.surjective (f x)) = q x :=
      (hfq _ _).1 (Function.surjInv_eq hf.surjective _)
    have h2 (x : X) : f (Function.surjInv hq.surjective (q x)) = f x :=
      (hfq _ _).2 (Function.surjInv_eq hq.surjective _)
    let Φ : Y ≃ₜ MetricQuotient (smulRel G (X := X)) := {
      toFun := fun y => q (Function.surjInv hf.surjective y)
      invFun := fun z => f (Function.surjInv hq.surjective z)
      left_inv := fun y => (h2 _).trans (Function.surjInv_eq hf.surjective y)
      right_inv := fun z => (h1 _).trans (Function.surjInv_eq hq.surjective z)
      continuous_toFun := hf.toIsQuotientMap.continuous_iff.2
        (hq.lipschitzWith.continuous.congr fun x => (h1 x).symm)
      continuous_invFun := hq.isOpenQuotientMap.isQuotientMap.continuous_iff.2
        (hf.isCoveringMap.continuous.congr fun x => (h2 x).symm) }
    have hΦ (x : X) : Φ (f x) = q x := h1 x
    let dY : EMetricSpace Y := (EMetricSpace.induced Φ Φ.injective inferInstance).replaceTopology
      Φ.isInducing.eq_induced
    let e : Y ≃ᵢ MetricQuotient (smulRel G (X := X)) := ⟨Φ.toEquiv, fun _ _ => rfl⟩
    refine ⟨dY, ⟨rfl, isLengthSpace_of_isometryEquiv e⟩, ?_⟩
    have h := e.symm.isLocalIsometry.comp (hq.isLocalIsometry_of_free hd hfree)
    convert h
    ext x
    exact (e.symm_apply_eq.2 (hΦ x).symm).symm
  · have key (d : EMetricSpace Y) (hd : IsLengthMetric d)
        (h : IsLocalIsometry f) (x : X) (y : Y) : d.edist (f x) y = infEDist x (f ⁻¹' {y}) := by
      obtain ⟨rfl, hd⟩ := hd
      exact hf.isCoveringMap.hasCurveLifting.edist_eq_infEDist h.isArcwiseIsometry x y
    rintro d₁ d₂ ⟨h1, h1'⟩ ⟨h2, h2'⟩
    refine EMetricSpace.ext ?_
    ext y z
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact (key d₁ h1 h1' x z).trans (key d₂ h2 h2' x z).symm

/-- **Length metrics of a regular covering** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 3.4.16). Let `f : X → Y` be a covering map whose fibres are the orbits
of `G`, for example a regular covering and its group of deck transformations. The length metrics on
`Y` correspond to the length metrics on `X` that are invariant under `G`: for each metric on one
side there is exactly one on the other side for which `f` is a local isometry. -/
theorem lengthMetric_correspondence (hf : IsQuotientCoveringMap f G) :
    (∀ dY : EMetricSpace Y, IsLengthMetric dY → ∃! dX : EMetricSpace X,
      (IsLengthMetric dX ∧ @IsIsometricSMul G X dX.toPseudoEMetricSpace _) ∧
        @IsLocalIsometry X Y dX.toPseudoEMetricSpace dY.toPseudoEMetricSpace f) ∧
    ∀ dX : EMetricSpace X, IsLengthMetric dX → @IsIsometricSMul G X dX.toPseudoEMetricSpace _ →
      ∃! dY : EMetricSpace Y, IsLengthMetric dY ∧
        @IsLocalIsometry X Y dX.toPseudoEMetricSpace dY.toPseudoEMetricSpace f := by
  refine ⟨fun dY hY => ?_, fun dX hX hG => existsUnique_isLengthMetric_base hf hX hG⟩
  obtain ⟨rfl, hY⟩ := hY
  have : T2Space X := hf.isCoveringMap.t2Space
  obtain ⟨dX, ⟨h1, h2⟩, h3⟩ := existsUnique_isLengthMetric_isLocalIsometry
    hf.isCoveringMap.isLocalHomeomorph
  exact ⟨dX, ⟨⟨h1, hf.isIsometricSMul h1 h2⟩, h2⟩, fun d ⟨⟨h4, _⟩, h5⟩ => h3 d ⟨h4, h5⟩⟩

end Regular

/-- **Length metrics on the quotient by a discrete subgroup**, for example on a torus. Let `L` be a
discrete subgroup of a commutative topological group `V`. The length metrics on `V ⧸ L` correspond
to the length metrics on `V` that are invariant under the translations by the elements of `L`. -/
theorem lengthMetric_correspondence_addSubgroup {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [IsTopologicalAddGroup V] (L : AddSubgroup V) (hL : IsDiscrete (L : Set V)) :
    (∀ dY : EMetricSpace (V ⧸ L), IsLengthMetric dY → ∃! dX : EMetricSpace V,
      (IsLengthMetric dX ∧ ∀ l ∈ L, ∀ x y, dX.edist (l + x) (l + y) = dX.edist x y) ∧
        @IsLocalIsometry V (V ⧸ L) dX.toPseudoEMetricSpace dY.toPseudoEMetricSpace
          QuotientAddGroup.mk) ∧
    ∀ dX : EMetricSpace V, IsLengthMetric dX →
      (∀ l ∈ L, ∀ x y, dX.edist (l + x) (l + y) = dX.edist x y) →
      ∃! dY : EMetricSpace (V ⧸ L), IsLengthMetric dY ∧
        @IsLocalIsometry V (V ⧸ L) dX.toPseudoEMetricSpace dY.toPseudoEMetricSpace
          QuotientAddGroup.mk := by
  have hf := (L.isAddQuotientCoveringMap_of_comm hL).toMultiplicative
  have h (d : EMetricSpace V) : @IsIsometricSMul (Multiplicative L) V d.toPseudoEMetricSpace _ ↔
      ∀ l ∈ L, ∀ x y, d.edist (l + x) (l + y) = d.edist x y :=
    ⟨fun h l hl x y => h.isometry_smul (Multiplicative.ofAdd ⟨l, hl⟩) x y,
      fun h => ⟨fun g x y => h _ g.toAdd.2 x y⟩⟩
  simpa only [h] using lengthMetric_correspondence hf

end TopComb.MetricCoverings
