module

public import TopComb.Strainers.Improvement
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import PaperLib.Topology.MetricSpace.BiLipschitz

/-!
# Distance coordinates of a maximal strainer are bi-Lipschitz charts

Let `(a, b)` be a strainer of `m` pairs for `p` with a small constant `ε`, and suppose that there
are no `(m + 1)`-strained points near `p`. Then two points `u`, `v` near `p` differ in some distance
coordinate by at least `2 ε * dist u v` (`IsStrainer.eventually_exists_lt_abs`): otherwise the pair
`(u, v)` could be added to the strainer. Hence the distance coordinates are a bi-Lipschitz
homeomorphism from a ball about `p` onto an open subset of `ℝ^m` (`IsStrainer.eventually_chart`). An
`m`-strained point at which the strainer number is `m` has a chart with the constants `√m` and
`50 m` (`IsStrainedPoint.exists_chart`; D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 10.8.18).
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology NNReal

namespace TopComb.Strainers

/-! ### Charts from open injective maps -/

section Charts

variable {X E : Type*} [MetricSpace X] [MetricSpace E]

/-- A continuous map that is injective on an open set `s` and maps the open subsets of `s` onto open
sets, as an open partial homeomorphism with source `s`. -/
noncomputable def openChart {f : X → E} {s : Set X} (hf : ContinuousOn f s) (hs : IsOpen s)
    (hinj : InjOn f s) (hopen : ∀ U ⊆ s, IsOpen U → IsOpen (f '' U)) [Nonempty X] :
    OpenPartialHomeomorph X E :=
  .ofContinuousOpenRestrict hinj.toPartialEquiv hf (fun U hU => by
    have h1 : hinj.toPartialEquiv.source.domRestrict hinj.toPartialEquiv '' U =
        f '' (Subtype.val '' U) := by
      rw [image_image]; rfl
    rw [h1]
    exact hopen _ (by rintro _ ⟨x, -, rfl⟩; exact x.2) (hs.isOpenMap_subtype_val U hU)) hs

@[simp] theorem coe_openChart {f : X → E} {s : Set X} (hf : ContinuousOn f s) (hs : IsOpen s)
    (hinj : InjOn f s) (hopen : ∀ U ⊆ s, IsOpen U → IsOpen (f '' U)) [Nonempty X] :
    ⇑(openChart hf hs hinj hopen) = f := rfl

@[simp] theorem openChart_source {f : X → E} {s : Set X} (hf : ContinuousOn f s) (hs : IsOpen s)
    (hinj : InjOn f s) (hopen : ∀ U ⊆ s, IsOpen U → IsOpen (f '' U)) [Nonempty X] :
    (openChart hf hs hinj hopen).source = s := rfl

end Charts

/-! ### Maximal strainers -/

section Maximal

variable {X ι : Type*} [MetricSpace X] {κ ε : ℝ} {p : X} {a b : ι → X}

/-- Adding a pair to a strainer. -/
theorem IsStrainer.option (h : IsStrainer κ ε p a b) {u v : X} (huv : π - ε < pointAngle κ p u v)
    (hc : ∀ i, IsCross κ ε p (a i) (b i) u v) :
    IsStrainer κ ε p (fun o : Option ι => o.elim u a) (fun o : Option ι => o.elim v b) := by
  refine ⟨fun o => ?_, fun o o' hoo => ?_⟩
  · cases o with
    | none => exact huv
    | some i => exact h.1 i
  · cases o with
    | none =>
      cases o' with
      | none => exact (hoo rfl).elim
      | some j => exact (hc j).symm
    | some i =>
      cases o' with
      | none => exact hc i
      | some j => exact h.2 i j fun hij => hoo (by rw [hij])

variable [H : IsAlexandrov κ X]

/-- **Distance coordinates of a maximal strainer separate points.** Let `(a, b)` be a strainer of
`m` pairs for `p` with constant `ε ≤ 1 / (24 (m + 1))`, and suppose that there are no `(m +
1)`-strained points near `p`. Then for `u ≠ v` near `p` the distances from some point `a i` differ
by more than `2 ε * dist u v`. For `m = 0` this says that `p` is an isolated point. -/
theorem IsStrainer.eventually_exists_lt_abs [Fintype ι] (h : IsStrainer κ ε p a b) (hε0 : 0 < ε)
    (hε : 24 * (Fintype.card ι + 1) * ε ≤ 1)
    (hmax : ∀ᶠ q in 𝓝 p, ¬ IsStrainedPoint κ (Fintype.card ι + 1) q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ∈ Metric.ball p r, ∀ v ∈ Metric.ball p r, u ≠ v →
      ∃ i, 2 * ε * dist u v < |dist u (a i) - dist v (a i)| := by
  have hm : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hε2 : ε ≤ 1 / 24 := by nlinarith
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem (eventually_eventually_nhds.2 hmax)
    h.eventually_nhds)
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, ∀ x ∈ Metric.ball p r, ∀ u ∈ Metric.ball p r,
      ∀ v ∈ Metric.ball p r, π - ε < pointAngle κ x u v → |dist u (a j) - dist v (a j)| ≤
        2 * ε * dist u v → IsCross κ ε x (a j) (b j) u v :=
    eventually_all.2 fun j => eventually_isCross hε0 (by linarith) (h.1 j)
  have hκ : (0 : ℝ) < 1 / (√κ + 1) := by positivity
  filter_upwards [tendsto_two_mul_nhdsGT_zero.eventually h1,
    Ioo_mem_nhdsGT (half_pos (lt_min hρ hκ))] with r hr hr' u hu v hv huv
  by_contra! hle
  have hrρ : 2 * r < ρ := by linarith [hr'.2, min_le_left ρ (1 / (√κ + 1))]
  have hrκ : 2 * r < 1 / (√κ + 1) := by linarith [hr'.2, min_le_right ρ (1 / (√κ + 1))]
  rw [Metric.mem_ball] at hu hv
  have hd := dist_triangle_right u v p
  obtain ⟨w, hw1, -, hw3⟩ := exists_midpoint_pointAngle_eq_pi (κ := κ) huv (by
    have h3 : √κ * dist u v ≤ √κ * (1 / (√κ + 1)) := by gcongr; linarith
    have h4 : √κ * (1 / (√κ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith [two_le_pi])
  have hw : w ∈ Metric.ball p (2 * r) := by
    rw [Metric.mem_ball]
    linarith [dist_triangle_left w p u]
  have hr0 := hr'.1
  have hwρ := hρU (Metric.ball_subset_ball hrρ.le hw)
  have hsub : Metric.ball p r ⊆ Metric.ball p (2 * r) := Metric.ball_subset_ball (by linarith)
  have h2 := hwρ.2.option (u := u) (v := v) (by rw [hw3]; linarith) fun i =>
    hr i w hw u (hsub hu) v (hsub hv) (by rw [hw3]; linarith) (hle i)
  have h3 : IsStrained κ (Fintype.card ι + 1) ε w := h2.isStrained (Fintype.card_option).ge
  obtain ⟨q, hq, hq'⟩ := h3.improve (ε' := 1 / (100 * ((Fintype.card ι + 1 : ℕ) : ℝ))) hε0
    (by push_cast; exact hε) (by positivity) hwρ.1
  exact hq hq'

/-- **Bi-Lipschitz charts from maximal strainers** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 10.8.18): under the hypotheses of `eventually_exists_lt_abs` the
distance coordinates are a homeomorphism from every small ball about `p` onto an open subset of
`ℝ^m`. They are Lipschitz with constant `√m`, and the inverse with constant `1 / (2 ε)`. -/
theorem IsStrainer.eventually_chart [Fintype ι] (h : IsStrainer κ ε p a b) (hε0 : 0 < ε)
    (hε : 24 * (Fintype.card ι + 1) * ε ≤ 1)
    (hmax : ∀ᶠ q in 𝓝 p, ¬ IsStrainedPoint κ (Fintype.card ι + 1) q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ ι),
      φ.source = Metric.ball p r ∧ ⇑φ = distCoord a ∧
        BiLipschitzOnWith (1 / (2 * ε)).toNNReal (NNReal.sqrt (Fintype.card ι)) φ φ.source := by
  have : Nonempty X := ⟨p⟩
  filter_upwards [h.eventually_exists_lt_abs hε0 hε hmax,
    h.eventually_isOpen hε0 (by nlinarith)] with r h1 h2
  have h3 : BiLipschitzOnWith (1 / (2 * ε)).toNNReal (NNReal.sqrt (Fintype.card ι)) (distCoord a)
      (Metric.ball p r) := by
    refine biLipschitzOnWith_iff_dist.2 fun x hx y hy => ⟨?_, by
      simpa using dist_distCoord_le a x y⟩
    rw [Real.coe_toNNReal _ (by positivity)]
    rcases eq_or_ne x y with rfl | hxy
    · rw [dist_self]; positivity
    · obtain ⟨i, hi⟩ := h1 x hx y hy hxy
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
      exact hi.le.trans (abs_dist_sub_dist_le a x y i)
  exact ⟨openChart (continuous_distCoord a).continuousOn Metric.isOpen_ball h3.injOn h2, rfl, rfl,
    h3⟩

/-- **Charts at strained points** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Theorem 10.8.18). Let `(a, b)` be an `m`-strainer for `p`, and suppose that there are no `(m +
1)`-strained points near `p`. Then on every small ball about `p` the distance coordinates are a
homeomorphism onto an open subset of `ℝ^m`. They are Lipschitz with constant `√m`, and the inverse
with constant `50 m`. For `m = 0` the ball is a point. -/
theorem IsStrainer.eventually_chart_of_fin {m : ℕ} {a b : Fin m → X}
    (h : IsStrainer κ (1 / (100 * m)) p a b) (hmax : ∀ᶠ q in 𝓝 p, ¬ IsStrainedPoint κ (m + 1) q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)),
      φ.source = Metric.ball p r ∧ ⇑φ = distCoord a ∧
        BiLipschitzOnWith (50 * m) (NNReal.sqrt m) φ φ.source := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have h0 : IsStrainer κ (1 / 24) p a b := isStrainer_of_isEmpty _ _ _ _ _
    filter_upwards [h0.eventually_exists_lt_abs (by norm_num) (by simp) (by simpa using hmax),
      h0.eventually_chart (by norm_num) (by simp) (by simpa using hmax)] with r h1 ⟨φ, h2, h3, h4⟩
    refine ⟨φ, h2, h3, fun x hx y hy => ?_, by simpa using h4.2⟩
    rw [h2] at hx hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · exact (h1 x hx y hy hxy).elim fun i => i.elim0
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 := h.eventually_chart (by positivity) (by
      rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]; linarith)
      (by simpa using hmax)
    filter_upwards [h1] with r ⟨φ, h2, h3, h4⟩
    refine ⟨φ, h2, h3, h4.mono_consts ?_ (by simp)⟩
    refine Real.toNNReal_le_iff_le_coe.2 (le_of_eq ?_)
    push_cast
    field_simp
    norm_num

/-- **Charts at strained points**, without the choice of a strainer: an `m`-strained point near
which there are no `(m + 1)`-strained points has a bi-Lipschitz chart in every neighbourhood. -/
theorem IsStrainedPoint.exists_chart {m : ℕ} (h : IsStrainedPoint κ m p)
    (hmax : ∀ᶠ q in 𝓝 p, ¬ IsStrainedPoint κ (m + 1) q) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), p ∈ φ.source ∧ φ.source ⊆ U ∧
      BiLipschitzOnWith (50 * m) (NNReal.sqrt m) φ φ.source := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, ⟨φ, h1, -, h2⟩, hr⟩ :=
    ((h.eventually_chart_of_fin hmax).and (Ioo_mem_nhdsGT hρ)).exists
  exact ⟨φ, by rw [h1]; exact Metric.mem_ball_self hr.1,
    by rw [h1]; exact (Metric.ball_subset_ball hr.2.le).trans hρU, h2⟩

end Maximal

end TopComb.Strainers
