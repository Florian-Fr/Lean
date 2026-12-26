module

public import TopComb.IdealBoundary.AsymptoticRays
public import TopComb.IdealBoundary.StoppedGeodesics
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The cone topology on a Hadamard space with its ideal boundary

Let `X` be a complete CAT(0) space and `IdealBoundary X` the set of the classes of asymptotic rays.
The type `Bordification X` has the points `point x`, `x : X`, and `ideal ξ`, `ξ : IdealBoundary X`.
For a point `p` of `X` and `z` in the bordification let `geodesicTo p z : ℝ≥0 → X` be the geodesic
from `p` to `z`, the ray `idealRay p ξ` for `z = ideal ξ` and the geodesic that stops at `x` for
`z = point x`. In the **cone topology** `zᵢ` converges to `z` if `geodesicTo p zᵢ t` converges to
`geodesicTo p z t` for every `t`.

* `isInducing_geodesicTo p`: **the cone topology does not depend on the point `p`**. The topology
  on `Bordification X` is defined by the geodesics from all points `p` together, and by this theorem
  it is induced by those from a single point.
* `hasBasis_nhds_ideal`: the usual neighbourhoods of a point `ξ` of the ideal boundary, the points
  `z` for which the geodesic from `p` to `z` is at the time `r` closer than `ε` to the ray to `ξ`.
* `isOpenEmbedding_point`, `denseRange_point`, `isClosed_range_ideal`: `X` is an open dense subset,
  and the ideal boundary is closed.
* `busemannCocycle z v w`, for `z` in the bordification: `d(x, v) - d(x, w)` for a point `x` of `X`,
  and the difference of the values at `v` and `w` of the Busemann function for a point at infinity.
  It is continuous (`continuous_busemannCocycle`), and `tendsto_ideal_iff_busemannCocycle`: `zᵢ`
  converges to `ideal ξ` if and only if the functions `v ↦ busemannCocycle zᵢ v w` converge to the
  Busemann function of `ξ`, normalized at `w`, at every point.
* `Bordification X` is metrizable (instance), hence a Hausdorff space; `IdealBoundary X` has the
  induced topology, and `isInducing_idealRay p`: it is the topology of pointwise convergence (or
  convergence on compact sets) of the rays from `p`.

The independence of `p` is proved with the Busemann cocycle: near a point at infinity the topology
is that of pointwise convergence of the functions `busemannCocycle z · p`, and another point `q`
changes these functions by constants. Compare Proposition II.8.8 and Theorem II.8.13 of M. Bridson,
A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces Topology
open scoped NNReal

namespace TopComb.IdealBoundary

/-- The points of a metric space together with the points of its ideal boundary. -/
inductive Bordification (X : Type*) [MetricSpace X]
  /-- A point of the space. -/
  | point (x : X) : Bordification X
  /-- A point of the ideal boundary. -/
  | ideal (ξ : IdealBoundary X) : Bordification X

namespace Bordification

variable {X : Type*} [MetricSpace X]

theorem point_injective : Function.Injective (point : X → Bordification X) := fun _ _ h => by
  cases h; rfl

theorem ideal_injective : Function.Injective (ideal : IdealBoundary X → Bordification X) :=
  fun _ _ h => by cases h; rfl

theorem range_point_compl : (range (point : X → Bordification X))ᶜ = range ideal := by
  ext z
  cases z <;> simp

variable [IsCATZeroSpace X] [CompleteSpace X]

/-- The geodesic from `p` to a point of the bordification: a ray for a point at infinity, and the
geodesic that stops at `x` for a point `x` of the space. -/
noncomputable def geodesicTo (p : X) : Bordification X → ℝ≥0 → X
  | point x => stoppedGeodesic p x
  | ideal ξ => idealRay p ξ

@[simp] theorem geodesicTo_point (p x : X) : geodesicTo p (point x) = stoppedGeodesic p x := rfl

@[simp]
theorem geodesicTo_ideal (p : X) (ξ : IdealBoundary X) : geodesicTo p (ideal ξ) = idealRay p ξ :=
  rfl

@[simp]
theorem geodesicTo_zero (p : X) (z : Bordification X) : geodesicTo p z 0 = p := by
  cases z <;> simp

theorem lipschitzWith_geodesicTo_time (p : X) (z : Bordification X) :
    LipschitzWith 1 (geodesicTo p z) := by
  cases z with
  | point x => exact lipschitzWith_stoppedGeodesic_time p x
  | ideal ξ => exact (isometry_idealRay p ξ).lipschitzWith

theorem dist_idealRay (p : X) (ξ : IdealBoundary X) (t : ℝ≥0) : dist p (idealRay p ξ t) = t := by
  have h := dist_ray_eq (isometry_idealRay p ξ) (zero_le (a := t))
  rwa [idealRay_zero, NNReal.coe_zero, sub_zero] at h

theorem dist_geodesicTo_le (p : X) (z : Bordification X) (t : ℝ≥0) :
    dist p (geodesicTo p z t) ≤ t := by
  cases z with
  | point x => exact (dist_left_stoppedGeodesic p x t).trans_le (min_le_left _ _)
  | ideal ξ => exact (dist_idealRay p ξ t).le

/-- The geodesic to a point of the geodesic from `p` to `z` is a piece of it. -/
theorem stoppedGeodesic_geodesicTo (p : X) (z : Bordification X) (s t : ℝ≥0) :
    stoppedGeodesic p (geodesicTo p z t) s = geodesicTo p z (min s t) := by
  cases z with
  | point x => exact stoppedGeodesic_stoppedGeodesic p x s t
  | ideal ξ =>
    rw [geodesicTo_ideal]
    rcases le_total s t with h | h
    · rw [min_eq_left h]
      refine (eq_stoppedGeodesic (dist_idealRay p ξ s).le ?_).symm
      rw [dist_comm, dist_ray_eq (isometry_idealRay p ξ) h, dist_comm, dist_idealRay]
    · rw [min_eq_right h]
      exact stoppedGeodesic_of_le (by rw [dist_idealRay]; exact_mod_cast h)

/-- The geodesics from `p` diverge: their distance at the time `s` is at most that at the time
`t ≥ s`. -/
theorem dist_geodesicTo_mono (p : X) (z z' : Bordification X) {s t : ℝ≥0} (h : s ≤ t) :
    dist (geodesicTo p z s) (geodesicTo p z' s) ≤ dist (geodesicTo p z t) (geodesicTo p z' t) := by
  have h1 := (lipschitzWith_stoppedGeodesic p s).dist_le_mul (geodesicTo p z t) (geodesicTo p z' t)
  simpa only [stoppedGeodesic_geodesicTo, min_eq_left h, NNReal.coe_one, one_mul] using h1

/-- A point `z` of the bordification for which the geodesic from `p` has at the time `t` a distance
less than `t` from `p` is a point of `X`, the end of the geodesic. -/
theorem eq_point_of_dist_lt {p : X} {z : Bordification X} {t : ℝ≥0}
    (h : dist p (geodesicTo p z t) < t) : z = point (geodesicTo p z t) := by
  cases z with
  | point x =>
    rw [geodesicTo_point, dist_left_stoppedGeodesic, min_lt_iff] at h
    rw [geodesicTo_point, stoppedGeodesic_of_le (h.resolve_left (lt_irrefl _)).le]
  | ideal ξ =>
    rw [geodesicTo_ideal, dist_idealRay] at h
    exact absurd h (lt_irrefl _)

/-- The points of the bordification are determined by the geodesics from a point `p`. -/
theorem geodesicTo_injective (p : X) :
    Function.Injective (geodesicTo p : Bordification X → ℝ≥0 → X) := by
  have key (x : X) (z : Bordification X) (h : geodesicTo p (point x) = geodesicTo p z) :
      z = point x := by
    have h1 : dist p x < (nndist p x + 1 : ℝ≥0) := by
      rw [NNReal.coe_add, coe_nndist, NNReal.coe_one]
      exact lt_add_one _
    have h2 : geodesicTo p z (nndist p x + 1) = x := by
      rw [← h, geodesicTo_point, stoppedGeodesic_of_le h1.le]
    rw [eq_point_of_dist_lt (z := z) (by rwa [h2]), h2]
  intro z z' h
  cases z with
  | point x => exact (key x z' h).symm
  | ideal ξ =>
    cases z' with
    | point x => exact key x _ h.symm
    | ideal η =>
      have h1 : idealRay p ξ = idealRay p η := h
      have h2 : rayEnd (isometry_idealRay p ξ) = rayEnd (isometry_idealRay p η) :=
        (rayEnd_eq_iff _ _).2 (h1 ▸ .refl _)
      rw [rayEnd_idealRay, rayEnd_idealRay] at h2
      rw [h2]

/-! ### The Busemann cocycle -/

/-- The **Busemann cocycle**: `d(x, v) - d(x, w)` for a point `x` of the space, and the value at `v`
of the Busemann function that vanishes at `w` for a point at infinity. -/
noncomputable def busemannCocycle : Bordification X → X → X → ℝ
  | point x, v, w => dist x v - dist x w
  | ideal ξ, v, w => busemann (idealRay w ξ) v

@[simp]
theorem busemannCocycle_point (x v w : X) :
    busemannCocycle (point x) v w = dist x v - dist x w := rfl

theorem busemannCocycle_ideal (ξ : IdealBoundary X) (v w : X) :
    busemannCocycle (ideal ξ) v w = busemann (idealRay w ξ) v := rfl

/-- The Busemann cocycle in terms of any ray in the class. -/
theorem busemannCocycle_rayEnd {γ : ℝ≥0 → X} (hγ : Isometry γ) (v w : X) :
    busemannCocycle (ideal (rayEnd hγ)) v w = busemann γ v - busemann γ w := by
  have h : AtBoundedDist (idealRay w (rayEnd hγ)) γ :=
    (rayEnd_eq_iff (isometry_idealRay _ _) hγ).1 (rayEnd_idealRay _ _)
  have h1 := busemann_sub_eq_of_atBoundedDist (isometry_idealRay _ _) hγ h v w
  rw [← h1, busemannCocycle_ideal]
  conv_rhs => rw [← idealRay_zero w (rayEnd hγ)]
  rw [idealRay_zero, show busemann (idealRay w (rayEnd hγ)) w =
    busemann (idealRay w (rayEnd hγ)) (idealRay w (rayEnd hγ) 0) by rw [idealRay_zero],
    busemann_ray_zero (isometry_idealRay _ _), sub_zero]

/-- The cocycle identity. -/
theorem busemannCocycle_add (z : Bordification X) (u v w : X) :
    busemannCocycle z u v + busemannCocycle z v w = busemannCocycle z u w := by
  cases z with
  | point x => simp
  | ideal ξ =>
    rw [← rayEnd_idealRay u ξ]
    simp only [busemannCocycle_rayEnd]
    ring

@[simp]
theorem busemannCocycle_self (z : Bordification X) (v : X) : busemannCocycle z v v = 0 := by
  linarith [busemannCocycle_add z v v v]

theorem busemannCocycle_neg (z : Bordification X) (v w : X) :
    busemannCocycle z v w = -busemannCocycle z w v := by
  linarith [busemannCocycle_add z v w v, busemannCocycle_self z v]

theorem lipschitzWith_busemannCocycle (z : Bordification X) (w : X) :
    LipschitzWith 1 fun v => busemannCocycle z v w := by
  cases z with
  | point x =>
    exact LipschitzWith.of_le_add fun a b => by
      simp only [busemannCocycle_point]
      linarith [dist_triangle x b a, dist_comm a b]
  | ideal ξ => exact lipschitzWith_busemann (isometry_idealRay w ξ)

/-- The Busemann cocycle of `z` along the geodesic from `p` to `z`. -/
theorem busemannCocycle_geodesicTo (p : X) (z : Bordification X) (t : ℝ≥0) :
    busemannCocycle z (geodesicTo p z t) p = -dist p (geodesicTo p z t) := by
  cases z with
  | point x =>
    rw [busemannCocycle_point, geodesicTo_point, dist_comm x, dist_stoppedGeodesic_right,
      dist_left_stoppedGeodesic, dist_comm x]
    ring
  | ideal ξ =>
    rw [busemannCocycle_ideal, geodesicTo_ideal, busemann_ray (isometry_idealRay _ _),
      dist_idealRay]

/-- The Busemann cocycle of `z` is the limit of the cocycles of the points of the geodesic to
`z`. -/
theorem tendsto_busemannCocycle_geodesicTo (p : X) (z : Bordification X) (v : X) :
    Tendsto (fun s => busemannCocycle (point (geodesicTo p z s)) v p) atTop
      (𝓝 (busemannCocycle z v p)) := by
  cases z with
  | point x =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (nndist p x)] with s hs
    rw [geodesicTo_point, stoppedGeodesic_of_le (by exact_mod_cast hs)]
  | ideal ξ =>
    refine (tendsto_busemann (isometry_idealRay p ξ) v).congr fun s => ?_
    rw [busemannCocycle_point, geodesicTo_ideal, dist_comm _ p, dist_idealRay, dist_comm]

/-- **The Busemann cocycle is almost determined by the beginning of the geodesic.** -/
theorem abs_busemannCocycle_sub_le (z : Bordification X) {p v : X} {t : ℝ≥0} {D : ℝ} (ht : 0 < t)
    (hv : dist p v ≤ D) (hD : 2 * D ≤ t) :
    |busemannCocycle z v p - busemannCocycle (point (geodesicTo p z t)) v p| ≤ D ^ 2 / t := by
  refine le_of_tendsto (((tendsto_busemannCocycle_geodesicTo p z v).sub_const _).abs) ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  have h := dist_sub_dist_stoppedGeodesic_le (x := geodesicTo p z s) ht hv hD
  rwa [stoppedGeodesic_geodesicTo, min_eq_left hs] at h

/-- **A point `v` where the Busemann cocycle of `z` is almost minimal is near the geodesic from `p`
to `z`.** -/
theorem dist_geodesicTo_sq_le {z : Bordification X} {p v : X} {t : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : dist p v ≤ t) (h2 : busemannCocycle z v p < -t + ε) :
    dist v (geodesicTo p z t) ^ 2 ≤ 2 * t * ε + ε ^ 2 := by
  obtain ⟨s, hs, hst⟩ := (((tendsto_busemannCocycle_geodesicTo p z v).eventually_lt_const h2).and
    (eventually_ge_atTop t)).exists
  have h := dist_stoppedGeodesic_sq_le (x := geodesicTo p z s) hε h1
    (by rw [busemannCocycle_point] at hs; linarith)
  rwa [stoppedGeodesic_geodesicTo, min_eq_left hst] at h

/-! ### Convergence -/

section Convergence

variable {ι : Type*} {l : Filter ι} {u : ι → Bordification X} {p : X}

/-- If the geodesics from `p` converge, then the Busemann cocycles converge. -/
theorem tendsto_busemannCocycle_of_geodesicTo {z : Bordification X}
    (h : ∀ t, Tendsto (fun i => geodesicTo p (u i) t) l (𝓝 (geodesicTo p z t))) (v : X) :
    Tendsto (fun i => busemannCocycle (u i) v p) l (𝓝 (busemannCocycle z v p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D := dist p v
  obtain ⟨t, ht1, ht2, ht0⟩ : ∃ t : ℝ≥0, 2 * D ≤ t ∧ D ^ 2 / t < ε / 3 ∧ 0 < t := by
    have h1 : (0 : ℝ) ≤ 3 * D ^ 2 / ε := by positivity
    have hD : 0 ≤ D := dist_nonneg
    refine ⟨⟨2 * D + 3 * D ^ 2 / ε + 1, by positivity⟩, ?_, ?_, ?_⟩
    · change 2 * D ≤ 2 * D + 3 * D ^ 2 / ε + 1
      linarith
    · change D ^ 2 / (2 * D + 3 * D ^ 2 / ε + 1) < ε / 3
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 3 * D ^ 2 / ε * ε = 3 * D ^ 2 := div_mul_cancel₀ _ hε.ne'
      nlinarith
    · change (0 : ℝ) < 2 * D + 3 * D ^ 2 / ε + 1
      positivity
  have h1 : Tendsto (fun i => busemannCocycle (point (geodesicTo p (u i) t)) v p) l
      (𝓝 (busemannCocycle (point (geodesicTo p z t)) v p)) :=
    ((h t).dist tendsto_const_nhds).sub ((h t).dist tendsto_const_nhds)
  filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 3) (by positivity)] with i hi
  have h2 := abs_le.1 (abs_busemannCocycle_sub_le (u i) ht0 le_rfl ht1)
  have h3 := abs_le.1 (abs_busemannCocycle_sub_le z ht0 le_rfl ht1)
  rw [Real.dist_eq, abs_lt] at hi ⊢
  constructor <;> linarith [hi.1, hi.2, h2.1, h2.2, h3.1, h3.2]

/-- If the Busemann cocycles converge to that of a point at infinity, then the geodesics converge to
the ray. -/
theorem tendsto_geodesicTo_of_busemannCocycle {ξ : IdealBoundary X}
    (h : ∀ v, Tendsto (fun i => busemannCocycle (u i) v p) l
      (𝓝 (busemannCocycle (ideal ξ) v p))) (t : ℝ≥0) :
    Tendsto (fun i => geodesicTo p (u i) t) l (𝓝 (idealRay p ξ t)) := by
  set v := idealRay p ξ t with hv
  have h0 : busemannCocycle (ideal ξ) v p = -t := by
    have h1 := busemannCocycle_geodesicTo p (ideal ξ) t
    rwa [geodesicTo_ideal, dist_idealRay] at h1
  have h1 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, dist v (geodesicTo p (u i) t) ^ 2 ≤
      2 * t * ε + ε ^ 2 := by
    have h2 := h v
    rw [h0] at h2
    filter_upwards [h2.eventually_lt_const (show -(t : ℝ) < -t + ε by linarith)] with i hi
    exact dist_geodesicTo_sq_le hε.le (dist_idealRay p ξ t).le hi
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  set δ := min 1 (ε ^ 2 / (2 * t + 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [h1 δ hδ0] with i hi
  have h2 : δ * (2 * t + 2) ≤ ε ^ 2 := by
    have h3 : δ ≤ ε ^ 2 / (2 * t + 2) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h3
  have h3 : δ ≤ 1 := min_le_left _ _
  rw [dist_comm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (hi.trans_lt ?_)
  nlinarith

/-- If the geodesics from `p` converge to the geodesic to a point `x` of the space, then the end
points belong eventually to the space, and they converge. -/
theorem tendsto_map_point_of_geodesicTo {x : X}
    (h : ∀ t, Tendsto (fun i => geodesicTo p (u i) t) l (𝓝 (stoppedGeodesic p x t))) :
    Tendsto u l (map point (𝓝 x)) := by
  have h1 : dist p x < (nndist p x + 1 : ℝ≥0) := by
    rw [NNReal.coe_add, coe_nndist, NNReal.coe_one]
    exact lt_add_one _
  have h2 := h (nndist p x + 1)
  rw [stoppedGeodesic_of_le h1.le] at h2
  have h3 : ∀ᶠ i in l, point (geodesicTo p (u i) (nndist p x + 1)) = u i := by
    filter_upwards [(tendsto_const_nhds.dist h2).eventually_lt_const h1] with i hi
    exact (eq_point_of_dist_lt hi).symm
  exact (tendsto_map.comp h2).congr' h3

/-- **Convergence of the geodesics from `p` implies convergence of the geodesics from `q`.** -/
theorem tendsto_geodesicTo_of_tendsto {z : Bordification X}
    (h : ∀ t, Tendsto (fun i => geodesicTo p (u i) t) l (𝓝 (geodesicTo p z t))) (q : X)
    (t : ℝ≥0) : Tendsto (fun i => geodesicTo q (u i) t) l (𝓝 (geodesicTo q z t)) := by
  cases z with
  | point x =>
    have h1 : Tendsto (fun w => geodesicTo q w t) (map point (𝓝 x)) (𝓝 (stoppedGeodesic q x t)) :=
      tendsto_map'_iff.2 ((lipschitzWith_stoppedGeodesic q t).continuous.tendsto x)
    exact h1.comp (tendsto_map_point_of_geodesicTo h)
  | ideal ξ =>
    refine tendsto_geodesicTo_of_busemannCocycle (fun v => ?_) t
    have h1 := (tendsto_busemannCocycle_of_geodesicTo h v).sub
      (tendsto_busemannCocycle_of_geodesicTo h q)
    have h2 (w : Bordification X) :
        busemannCocycle w v p - busemannCocycle w q p = busemannCocycle w v q := by
      linarith [busemannCocycle_add w v q p]
    simpa only [h2] using h1

end Convergence

/-! ### The topology -/

/-- The **cone topology** on a Hadamard space with its ideal boundary: a net `zᵢ` converges to `z`
if for all points `p` and all times `t` the point of the geodesic from `p` to `zᵢ` at the time `t`
converges to the point of the geodesic from `p` to `z`. One point `p` is sufficient, see
`isInducing_geodesicTo`. -/
noncomputable instance : TopologicalSpace (Bordification X) :=
  .induced (fun z (q : X × ℝ≥0) => geodesicTo q.1 z q.2) inferInstance

theorem continuous_geodesicTo (p : X) (t : ℝ≥0) :
    Continuous fun z : Bordification X => geodesicTo p z t :=
  (continuous_apply (A := fun _ : X × ℝ≥0 => X) (p, t)).comp
    (continuous_induced_dom (f := fun (z : Bordification X) (q : X × ℝ≥0) => geodesicTo q.1 z q.2))

/-- **The cone topology does not depend on the base point**: for every point `p` of a Hadamard space
the topology of the bordification is induced by the geodesics from `p`. -/
theorem isInducing_geodesicTo (p : X) :
    IsInducing (geodesicTo p : Bordification X → ℝ≥0 → X) := by
  refine isInducing_iff_nhds.2 fun z => le_antisymm
    ((continuous_pi fun t => continuous_geodesicTo p t).tendsto z).le_comap ?_
  have h1 : ∀ t, Tendsto (fun w : Bordification X => geodesicTo p w t)
      (comap (geodesicTo p) (𝓝 (geodesicTo p z))) (𝓝 (geodesicTo p z t)) :=
    tendsto_pi_nhds.1 tendsto_comap
  have h2 := tendsto_geodesicTo_of_tendsto h1
  have h3 : IsInducing fun (z : Bordification X) (q : X × ℝ≥0) => geodesicTo q.1 z q.2 := ⟨rfl⟩
  exact (h3.tendsto_nhds_iff (f := fun w => w)).2 (tendsto_pi_nhds.2 fun q => h2 q.1 q.2)

theorem isEmbedding_geodesicTo (p : X) :
    IsEmbedding (geodesicTo p : Bordification X → ℝ≥0 → X) :=
  ⟨isInducing_geodesicTo p, geodesicTo_injective p⟩

section Tendsto

variable {ι : Type*} {l : Filter ι} {u : ι → Bordification X}

theorem tendsto_iff_geodesicTo (p : X) {z : Bordification X} : Tendsto u l (𝓝 z) ↔
    ∀ t, Tendsto (fun i => geodesicTo p (u i) t) l (𝓝 (geodesicTo p z t)) :=
  (isInducing_geodesicTo p).tendsto_nhds_iff.trans tendsto_pi_nhds

/-- Convergence to a point at infinity in terms of the rays from `p`. -/
theorem tendsto_ideal_iff (p : X) {ξ : IdealBoundary X} : Tendsto u l (𝓝 (ideal ξ)) ↔
    ∀ t, Tendsto (fun i => geodesicTo p (u i) t) l (𝓝 (idealRay p ξ t)) :=
  tendsto_iff_geodesicTo p

/-- **Convergence to a point at infinity is pointwise convergence of the normalized distance
functions to the Busemann function.** -/
theorem tendsto_ideal_iff_busemannCocycle (w : X) {ξ : IdealBoundary X} :
    Tendsto u l (𝓝 (ideal ξ)) ↔
      ∀ v, Tendsto (fun i => busemannCocycle (u i) v w) l (𝓝 (busemannCocycle (ideal ξ) v w)) :=
  ⟨fun h => tendsto_busemannCocycle_of_geodesicTo ((tendsto_ideal_iff w).1 h),
    fun h => (tendsto_ideal_iff w).2 (tendsto_geodesicTo_of_busemannCocycle h)⟩

end Tendsto

/-- The Busemann cocycle is continuous in the point of the bordification. -/
theorem continuous_busemannCocycle (v w : X) :
    Continuous fun z : Bordification X => busemannCocycle z v w :=
  continuous_iff_continuousAt.2 fun _ =>
    tendsto_busemannCocycle_of_geodesicTo ((tendsto_iff_geodesicTo w).1 tendsto_id) v

/-- **The neighbourhoods of a point at infinity in the cone topology**: the sets of the points `z`
for which the geodesic from `p` to `z` has at the time `r` a distance less than `ε` from the ray to
`ξ`. -/
theorem hasBasis_nhds_ideal (p : X) (ξ : IdealBoundary X) :
    (𝓝 (ideal ξ)).HasBasis (fun q : ℝ≥0 × ℝ => 0 < q.1 ∧ 0 < q.2)
      fun q => {z | dist (geodesicTo p z q.1) (idealRay p ξ q.1) < q.2} := by
  constructor
  intro U
  constructor
  · intro hU
    by_contra! hc
    -- otherwise there is a sequence outside of `U` that converges
    have h1 (n : ℕ) : ∃ z : Bordification X, z ∉ U ∧
        dist (geodesicTo p z (n + 1)) (idealRay p ξ (n + 1)) < 1 / (n + 1) := by
      obtain ⟨z, hz, hzU⟩ := not_subset.1 (hc (n + 1, 1 / (n + 1)) ⟨by positivity, by positivity⟩)
      exact ⟨z, hzU, hz⟩
    choose z hzU hz using h1
    have h2 : Tendsto z atTop (𝓝 (ideal ξ)) := by
      refine (tendsto_ideal_iff p).2 fun t => tendsto_iff_dist_tendsto_zero.2 ?_
      refine squeeze_zero' (.of_forall fun n => dist_nonneg) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨N, hN⟩ := exists_nat_ge t
      filter_upwards [eventually_ge_atTop N] with n hn
      have h3 : t ≤ (n : ℝ≥0) + 1 :=
        hN.trans ((Nat.cast_le.2 hn).trans (le_add_of_nonneg_right zero_le_one))
      exact (dist_geodesicTo_mono p (z n) (ideal ξ) h3).trans (hz n).le
    obtain ⟨n, hn⟩ := (h2.eventually hU).exists
    exact hzU n hn
  · rintro ⟨⟨r, ε⟩, ⟨-, hε⟩, h⟩
    exact mem_of_superset (((tendsto_ideal_iff p).1 tendsto_id r).eventually
      (ball_mem_nhds _ hε)) h

/-! ### The space and its ideal boundary as subsets -/

theorem continuous_point : Continuous (point : X → Bordification X) :=
  continuous_induced_rng.2 (continuous_pi fun q =>
    (lipschitzWith_stoppedGeodesic q.1 q.2).continuous)

/-- **The space is an open subset of its bordification.** -/
theorem isOpenEmbedding_point : IsOpenEmbedding (point : X → Bordification X) := by
  have key (x : X) : 𝓝 (point x) = map point (𝓝 x) := by
    refine le_antisymm ?_ (continuous_point.tendsto x)
    exact tendsto_map_point_of_geodesicTo (p := x) ((tendsto_iff_geodesicTo x).1 tendsto_id)
  exact .of_continuous_injective_isOpenMap continuous_point point_injective
    (isOpenMap_iff_nhds_le.2 fun x => (key x).le)

theorem isClosed_range_ideal : IsClosed (range (ideal : IdealBoundary X → Bordification X)) := by
  rw [← range_point_compl]
  exact isOpenEmbedding_point.isOpen_range.isClosed_compl

/-- The points of the geodesic from `p` to `z` converge to `z`. -/
theorem tendsto_point_geodesicTo (p : X) (z : Bordification X) :
    Tendsto (fun s => point (geodesicTo p z s)) atTop (𝓝 z) := by
  refine (tendsto_iff_geodesicTo p).2 fun t => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [geodesicTo_point, stoppedGeodesic_geodesicTo, min_eq_left hs]

/-- The points of a ray converge to its end point in the ideal boundary. -/
theorem tendsto_point_ray {γ : ℝ≥0 → X} (hγ : Isometry γ) :
    Tendsto (fun s => point (γ s)) atTop (𝓝 (ideal (rayEnd hγ))) := by
  have h := tendsto_point_geodesicTo (γ 0) (ideal (rayEnd hγ))
  rwa [geodesicTo_ideal, idealRay_rayEnd hγ] at h

theorem denseRange_point : DenseRange (point : X → Bordification X) := fun z => by
  cases z with
  | point x => exact subset_closure (mem_range_self x)
  | ideal ξ =>
    induction ξ using Quotient.inductionOn with
    | h γ => exact mem_closure_of_tendsto (tendsto_point_ray γ.2) (.of_forall fun s => ⟨_, rfl⟩)

/-! ### Metrizability -/

/-- The bordification is embedded in the space of sequences of points of `X`: the points of the
geodesics from `p` at the integral times. -/
theorem isEmbedding_geodesicTo_nat (p : X) :
    IsEmbedding fun (z : Bordification X) (n : ℕ) => geodesicTo p z n := by
  have hc (n : ℕ) (t : ℝ≥0) (ht : t ≤ n) (z : Bordification X) :
      geodesicTo p z t = stoppedGeodesic p (geodesicTo p z n) t := by
    rw [stoppedGeodesic_geodesicTo, min_eq_left ht]
  refine ⟨isInducing_iff_nhds.2 fun z => le_antisymm
    ((continuous_pi fun n : ℕ => continuous_geodesicTo p n).tendsto z).le_comap ?_, ?_⟩
  · have h1 : ∀ n : ℕ, Tendsto (fun w : Bordification X => geodesicTo p w n)
        (comap (fun (z : Bordification X) (n : ℕ) => geodesicTo p z n)
          (𝓝 fun n : ℕ => geodesicTo p z n)) (𝓝 (geodesicTo p z n)) :=
      tendsto_pi_nhds.1 tendsto_comap
    refine tendsto_id'.1 ((tendsto_iff_geodesicTo p).2 fun t => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge t
    simp only [hc n t hn]
    exact ((lipschitzWith_stoppedGeodesic p t).continuous.tendsto _).comp (h1 n)
  · intro z z' h
    refine geodesicTo_injective p (funext fun t => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge t
    rw [hc n t hn, hc n t hn, show geodesicTo p z n = geodesicTo p z' n from congrFun h n]

/-- **A Hadamard space with its ideal boundary is metrizable.** -/
instance : TopologicalSpace.MetrizableSpace (Bordification X) := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨p⟩⟩
  · have : IsEmpty (Bordification X) := ⟨fun z => by
      cases z with
      | point x => exact h.false x
      | ideal ξ =>
        induction ξ using Quotient.inductionOn with
        | h γ => exact h.false (γ.1 0)⟩
    exact (IsEmbedding.of_subsingleton (Y := Unit) fun _ => ()).metrizableSpace
  · exact (isEmbedding_geodesicTo_nat p).metrizableSpace

end Bordification

/-! ### The ideal boundary -/

section IdealBoundary

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X] [CompleteSpace X]

open Bordification

/-- The cone topology on the ideal boundary of a Hadamard space. -/
noncomputable instance : TopologicalSpace (IdealBoundary X) := .induced ideal inferInstance

theorem isClosedEmbedding_ideal : IsClosedEmbedding (ideal : IdealBoundary X → Bordification X) :=
  ⟨⟨⟨rfl⟩, ideal_injective⟩, isClosed_range_ideal⟩

instance : TopologicalSpace.MetrizableSpace (IdealBoundary X) :=
  isClosedEmbedding_ideal.isEmbedding.metrizableSpace

/-- **The topology of the ideal boundary is that of convergence of the rays from `p`**, for every
point `p` of the space. -/
theorem isEmbedding_idealRay (p : X) :
    IsEmbedding (idealRay p : IdealBoundary X → ℝ≥0 → X) :=
  (isEmbedding_geodesicTo p).comp isClosedEmbedding_ideal.isEmbedding

theorem continuous_idealRay (p : X) (t : ℝ≥0) : Continuous fun ξ => idealRay p ξ t :=
  (continuous_apply t).comp (isEmbedding_idealRay p).continuous

/-- The rays from `p` converge to a ray if and only if their end points converge. The convergence of
the rays is locally uniform. -/
theorem tendsto_iff_tendstoLocallyUniformly_idealRay {ι : Type*} {l : Filter ι}
    {η : ι → IdealBoundary X} {ξ : IdealBoundary X} (p : X) :
    Tendsto η l (𝓝 ξ) ↔ TendstoLocallyUniformly (fun i => idealRay p (η i)) (idealRay p ξ) l := by
  constructor
  · intro h
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε t
    refine ⟨Iio (t + 1), Iio_mem_nhds (lt_add_one t), ?_⟩
    have h1 := ((continuous_idealRay p (t + 1)).tendsto ξ).comp h
    filter_upwards [Metric.tendsto_nhds.1 h1 ε hε] with i hi s hs
    rw [dist_comm]
    exact (dist_geodesicTo_mono p (ideal (η i)) (ideal ξ) (le_of_lt hs)).trans_lt hi
  · intro h
    exact (isEmbedding_idealRay p).tendsto_nhds_iff.2
      (tendsto_pi_nhds.2 fun t => h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t))

/-- Points of the ideal boundary converge if and only if their Busemann functions, normalized at
`w`, converge at every point. -/
theorem tendsto_iff_busemann {ι : Type*} {l : Filter ι} {η : ι → IdealBoundary X}
    {ξ : IdealBoundary X} (w : X) : Tendsto η l (𝓝 ξ) ↔
      ∀ v, Tendsto (fun i => busemann (idealRay w (η i)) v) l (𝓝 (busemann (idealRay w ξ) v)) :=
  isClosedEmbedding_ideal.isEmbedding.tendsto_nhds_iff.trans
    (tendsto_ideal_iff_busemannCocycle w)

end IdealBoundary

end TopComb.IdealBoundary
