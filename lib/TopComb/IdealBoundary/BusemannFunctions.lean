module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UniformSpace.Dini

/-!
# Busemann functions, horoballs and horospheres

Let `X` be a metric space and `γ : ℝ≥0 → X` a ray, that is, an isometric embedding. The **Busemann
function** of `γ` is `busemann γ p = lim (d(p, γ t) - t)` for `t → ∞`. The function `d(p, γ t) - t`
does not increase in `t` and is at least `-d(p, γ 0)`, so the limit exists
(`tendsto_busemann`), in every metric space; the convergence is locally uniform
(`tendstoLocallyUniformly_busemann`).

* `lipschitzWith_busemann`, `busemann_ray`: the Busemann function is `1`-Lipschitz, and its value at
  `γ s` is `-s`.
* `busemann_shift`, `busemann_comp_isometry`: change of the starting point, and isometries.
* `horoball γ r = {busemann γ ≤ r}`, `openHoroball γ r = {busemann γ < r}` and
  `horosphere γ r = {busemann γ = r}`.
* `openHoroball_eq_iUnion_ball`: an open horoball is the union of the open balls with centre `γ t`
  whose boundary passes through a fixed point of the ray.
* `neg_le_busemann_reverse`: for a line the sum of the Busemann functions of the two rays is
  nonnegative.

Compare Section 5.3.3 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), and
Section II.8 of M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999).
-/

@[expose] public section

open Set Filter Metric
open scoped Topology NNReal

namespace TopComb.IdealBoundary

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {γ : ℝ≥0 → X}

/-- The **Busemann function** of a ray `γ`: the limit of `d(p, γ t) - t` for `t → ∞`. -/
noncomputable def busemann (γ : ℝ≥0 → X) (p : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => dist p (γ t) - t

/-- Two points of a ray have the distance of their parameters. -/
theorem dist_ray_eq (hγ : Isometry γ) {s t : ℝ≥0} (h : s ≤ t) : dist (γ s) (γ t) = t - s := by
  rw [hγ.dist_eq, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]

/-- The function `d(p, γ t) - t` does not increase. -/
theorem antitone_dist_sub (hγ : Isometry γ) (p : X) :
    Antitone fun t : ℝ≥0 => dist p (γ t) - t := fun s t h => by
  have h1 := dist_triangle p (γ s) (γ t)
  rw [dist_ray_eq hγ h] at h1
  change dist p (γ t) - t ≤ dist p (γ s) - s
  linarith

theorem neg_dist_le_dist_sub (hγ : Isometry γ) (p : X) (t : ℝ≥0) :
    -dist p (γ 0) ≤ dist p (γ t) - t := by
  have h1 := dist_triangle_left (γ 0) (γ t) p
  rw [dist_ray_eq hγ zero_le, NNReal.coe_zero] at h1
  linarith

/-- **The limit in the definition of the Busemann function exists**, in every metric space. -/
theorem tendsto_busemann (hγ : Isometry γ) (p : X) :
    Tendsto (fun t : ℝ≥0 => dist p (γ t) - t) atTop (𝓝 (busemann γ p)) :=
  tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciInf (antitone_dist_sub hγ p)
    ⟨-dist p (γ 0), by rintro _ ⟨t, rfl⟩; exact neg_dist_le_dist_sub hγ p t⟩⟩

theorem busemann_eq_of_tendsto {p : X} {c : ℝ}
    (h : Tendsto (fun t : ℝ≥0 => dist p (γ t) - t) atTop (𝓝 c)) : busemann γ p = c := h.limUnder_eq

/-- The limit with a real parameter: `γ` is a curve that is isometric on `[0, ∞)`. -/
theorem tendsto_busemann_real {γ : ℝ → X} (hγ : Isometry fun t : ℝ≥0 => γ t) (p : X) :
    Tendsto (fun t : ℝ => dist p (γ t) - t) atTop (𝓝 (busemann (fun t : ℝ≥0 => γ t) p)) := by
  refine ((tendsto_busemann hγ p).comp tendsto_real_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Function.comp_apply, Real.coe_toNNReal t ht]

theorem busemann_le (hγ : Isometry γ) (p : X) (t : ℝ≥0) : busemann γ p ≤ dist p (γ t) - t :=
  (antitone_dist_sub hγ p).le_of_tendsto (tendsto_busemann hγ p) t

theorem neg_dist_le_busemann (hγ : Isometry γ) (p : X) : -dist p (γ 0) ≤ busemann γ p :=
  ge_of_tendsto' (tendsto_busemann hγ p) (neg_dist_le_dist_sub hγ p)

theorem busemann_le_dist (hγ : Isometry γ) (p : X) : busemann γ p ≤ dist p (γ 0) := by
  simpa using busemann_le hγ p 0

theorem busemann_le_add_dist (hγ : Isometry γ) (p q : X) :
    busemann γ p ≤ busemann γ q + dist p q :=
  le_of_tendsto_of_tendsto' (tendsto_busemann hγ p) ((tendsto_busemann hγ q).add_const _)
    fun t => by linarith [dist_triangle p q (γ t)]

/-- Busemann functions are `1`-Lipschitz. -/
theorem lipschitzWith_busemann (hγ : Isometry γ) : LipschitzWith 1 (busemann γ) :=
  LipschitzWith.of_le_add (busemann_le_add_dist hγ)

/-- **The Busemann function on the ray itself.** -/
theorem busemann_ray (hγ : Isometry γ) (s : ℝ≥0) : busemann γ (γ s) = -s :=
  busemann_eq_of_tendsto <| tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [dist_ray_eq hγ ht]
    ring

@[simp]
theorem busemann_ray_zero (hγ : Isometry γ) : busemann γ (γ 0) = 0 := by simp [busemann_ray hγ]

/-- The functions `d(·, γ t) - t` converge to the Busemann function **locally uniformly**. -/
theorem tendstoLocallyUniformly_busemann (hγ : Isometry γ) :
    TendstoLocallyUniformly (fun (t : ℝ≥0) p => dist p (γ t) - t) (busemann γ) atTop :=
  Antitone.tendstoLocallyUniformly_of_forall_tendsto (fun _ => by fun_prop)
    (fun _ _ h p => antitone_dist_sub hγ p h) (lipschitzWith_busemann hγ).continuous
    (tendsto_busemann hγ)

theorem isometry_shift (hγ : Isometry γ) (s : ℝ≥0) : Isometry fun t => γ (t + s) :=
  hγ.comp (Isometry.of_dist_eq fun a b => by simp [NNReal.dist_eq])

/-- If the first piece of the ray, of length `s`, is omitted, the Busemann function grows by `s`. -/
theorem busemann_shift (hγ : Isometry γ) (s : ℝ≥0) (p : X) :
    busemann (fun t => γ (t + s)) p = busemann γ p + s :=
  busemann_eq_of_tendsto <| by
    have h : Tendsto (fun t : ℝ≥0 => t + s) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_self_add) tendsto_id
    refine (((tendsto_busemann hγ p).comp h).add_const (s : ℝ)).congr fun t => ?_
    simp only [Function.comp_apply, NNReal.coe_add]
    ring

/-- An isometric embedding carries the Busemann function of a ray to that of its image. -/
theorem busemann_comp_isometry {i : X → Y} (hi : Isometry i) (γ : ℝ≥0 → X) (p : X) :
    busemann (i ∘ γ) (i p) = busemann γ p := by
  simp only [busemann, Function.comp_apply, hi.dist_eq]

/-! ### Horoballs -/

/-- The closed **horoball** of the points where the Busemann function of `γ` is at most `r`. -/
def horoball (γ : ℝ≥0 → X) (r : ℝ) : Set X := {p | busemann γ p ≤ r}

/-- The open horoball of the points where the Busemann function of `γ` is less than `r`. -/
def openHoroball (γ : ℝ≥0 → X) (r : ℝ) : Set X := {p | busemann γ p < r}

/-- The **horosphere** of the points where the Busemann function of `γ` is equal to `r`. -/
def horosphere (γ : ℝ≥0 → X) (r : ℝ) : Set X := {p | busemann γ p = r}

@[simp] theorem mem_horoball {r : ℝ} {p : X} : p ∈ horoball γ r ↔ busemann γ p ≤ r := Iff.rfl

@[simp] theorem mem_openHoroball {r : ℝ} {p : X} : p ∈ openHoroball γ r ↔ busemann γ p < r :=
  Iff.rfl

@[simp] theorem mem_horosphere {r : ℝ} {p : X} : p ∈ horosphere γ r ↔ busemann γ p = r := Iff.rfl

theorem isClosed_horoball (hγ : Isometry γ) (r : ℝ) : IsClosed (horoball γ r) :=
  isClosed_le (lipschitzWith_busemann hγ).continuous continuous_const

theorem isOpen_openHoroball (hγ : Isometry γ) (r : ℝ) : IsOpen (openHoroball γ r) :=
  isOpen_lt (lipschitzWith_busemann hγ).continuous continuous_const

theorem isClosed_horosphere (hγ : Isometry γ) (r : ℝ) : IsClosed (horosphere γ r) :=
  isClosed_eq (lipschitzWith_busemann hγ).continuous continuous_const

/-- **An open horoball is a union of balls.** The ball with centre `γ t` and radius `t + r`; for
`r ≤ 0` all these balls have the point `γ (-r)` on their boundary spheres. The balls may be
restricted to large `t` (`openHoroball_eq_biUnion_ball`). -/
theorem openHoroball_eq_iUnion_ball (hγ : Isometry γ) (r : ℝ) :
    openHoroball γ r = ⋃ t : ℝ≥0, ball (γ t) (t + r) := by
  ext p
  simp only [mem_openHoroball, mem_iUnion, mem_ball]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := ((tendsto_busemann hγ p).eventually_lt_const h).exists
    exact ⟨t, by linarith⟩
  · rintro ⟨t, ht⟩
    linarith [busemann_le hγ p t]

/-- An open horoball as the union of the balls whose centres are far out on the ray. -/
theorem openHoroball_eq_biUnion_ball (hγ : Isometry γ) (r : ℝ) (T : ℝ≥0) :
    openHoroball γ r = ⋃ t ∈ Ici T, ball (γ t) (t + r) := by
  ext p
  simp only [mem_openHoroball, mem_iUnion, mem_ball, mem_Ici, exists_prop]
  constructor
  · intro h
    obtain ⟨t, ht, hT⟩ :=
      (((tendsto_busemann hγ p).eventually_lt_const h).and (eventually_ge_atTop T)).exists
    exact ⟨t, hT, by linarith⟩
  · rintro ⟨t, -, ht⟩
    linarith [busemann_le hγ p t]

/-- The balls with centre `γ t` and radius `t + r` increase with `t`. -/
theorem monotone_ball_ray (hγ : Isometry γ) (r : ℝ) :
    Monotone fun t : ℝ≥0 => ball (γ t) (t + r) := fun s t h => by
  refine ball_subset_ball' ?_
  rw [dist_ray_eq hγ h]
  linarith

/-- The closed balls with centre `γ t` and radius `t + r` are contained in the closed horoball. -/
theorem iUnion_closedBall_subset_horoball (hγ : Isometry γ) (r : ℝ) :
    ⋃ t : ℝ≥0, closedBall (γ t) (t + r) ⊆ horoball γ r := iUnion_subset fun t p hp => by
  rw [mem_closedBall] at hp
  rw [mem_horoball]
  linarith [busemann_le hγ p t]

/-! ### Lines -/

/-- For a line the sum of the Busemann functions of its two rays is nonnegative. -/
theorem neg_le_busemann_reverse {γ : ℝ → X} (hγ : Isometry γ) (p : X) :
    -busemann (fun t : ℝ≥0 => γ t) p ≤ busemann (fun t : ℝ≥0 => γ (-t)) p := by
  have h1 : Isometry fun t : ℝ≥0 => γ t := hγ.comp NNReal.isometry_coe
  have h2 : Isometry fun t : ℝ≥0 => γ (-t) :=
    hγ.comp ((IsometryEquiv.neg ℝ).isometry.comp NNReal.isometry_coe)
  refine le_of_tendsto_of_tendsto' (tendsto_busemann h1 p).neg (tendsto_busemann h2 p) fun t => ?_
  have h3 := dist_triangle_left (γ t) (γ (-t)) p
  rw [hγ.dist_eq, Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by positivity)] at h3
  linarith

end TopComb.IdealBoundary
