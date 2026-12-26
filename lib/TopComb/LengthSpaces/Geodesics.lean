module

public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shortest paths and geodesics parametrized by arc length

A shortest path on a set `s` of parameters is a curve with `dist (γ u) (γ v) = |u - v|` for
`u, v ∈ s` (`IsShortestOn`), and a geodesic is a curve that is a shortest path near every parameter
(`IsLocalGeodesicOn`). A shortest path on `[0, d]` is, up to an affine change of the parameter, a
geodesic segment in the sense of `TauCeti.IsGeodesicSegment` (`IsShortestOn.isGeodesicSegment`,
`TauCeti.IsGeodesicSegment.isShortestOn`).

A point `m` is between `x` and `y` if `dist x m + dist m y = dist x y`. The points between `x` and
`y` in a geodesic space are the points of the geodesic segments from `x` to `y`
(`exists_isGeodesicSegment_apply_eq`, `TauCeti.IsGeodesicSegment.dist_add_dist`). A set is
geodesically convex if it contains the points between its points (`IsGeodConvex`).
-/

@[expose] public section

open Set Filter Metric TauCeti
open scoped Topology

namespace TopComb.LengthSpaces

/-! ### Shortest paths and geodesics parametrized by arc length -/

section Defs

variable {X : Type*} [PseudoMetricSpace X]

/-- A curve `γ` is a **shortest path on `s`**, parametrized by arc length: the distance of `γ u` and
`γ v` is `|u - v|` for all `u, v ∈ s`. -/
def IsShortestOn (γ : ℝ → X) (s : Set ℝ) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, dist (γ u) (γ v) = |u - v|

/-- A curve `γ` is a **geodesic on `s`**, parametrized by arc length: every `t ∈ s` has a
neighbourhood in `s` on which `γ` is a shortest path. -/
def IsLocalGeodesicOn (γ : ℝ → X) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ ε > 0, IsShortestOn γ (s ∩ ball t ε)

variable {γ : ℝ → X} {s t : Set ℝ}

theorem IsShortestOn.mono (h : IsShortestOn γ t) (hst : s ⊆ t) : IsShortestOn γ s :=
  fun u hu v hv => h u (hst hu) v (hst hv)

/-- A shortest path is a geodesic. -/
theorem IsShortestOn.isLocalGeodesicOn (h : IsShortestOn γ s) : IsLocalGeodesicOn γ s :=
  fun _ _ => ⟨1, one_pos, h.mono inter_subset_left⟩

theorem IsLocalGeodesicOn.mono (h : IsLocalGeodesicOn γ t) (hst : s ⊆ t) :
    IsLocalGeodesicOn γ s := fun u hu => by
  obtain ⟨ε, hε, h'⟩ := h u (hst hu)
  exact ⟨ε, hε, h'.mono (inter_subset_inter_left _ hst)⟩

theorem IsLocalGeodesicOn.continuousOn (h : IsLocalGeodesicOn γ s) : ContinuousOn γ s := by
  refine Metric.continuousOn_iff.2 fun t ht ε hε => ?_
  obtain ⟨δ, hδ, h'⟩ := h t ht
  refine ⟨min δ ε, lt_min hδ hε, fun u hu hut => ?_⟩
  rw [h' u ⟨hu, hut.trans_le (min_le_left _ _)⟩ t ⟨ht, mem_ball_self hδ⟩, ← Real.dist_eq]
  exact hut.trans_le (min_le_right _ _)

/-- A geodesic parametrized by arc length does not increase distances. -/
theorem IsLocalGeodesicOn.dist_le (h : IsLocalGeodesicOn γ s) (hs : s.OrdConnected) {u v : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) : dist (γ u) (γ v) ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]
    exact this hv hu (le_of_not_ge huv)
  have hsub : Icc u v ⊆ s := hs.out hu hv
  have hcont : ContinuousOn γ (Icc u v) := h.continuousOn.mono hsub
  -- The parameters `w` with `d(γ u, γ w) ≤ w - u` form a closed set that can be continued.
  have key : Icc u v ⊆ {w | dist (γ u) (γ w) ≤ w - u} := by
    have hclosed : IsClosed ({w | dist (γ u) (γ w) ≤ w - u} ∩ Icc u v) := by
      rw [inter_comm]
      have : ContinuousOn (fun w => dist (γ u) (γ w) - (w - u)) (Icc u v) :=
        ((continuous_const.dist continuous_id).comp_continuousOn hcont).sub (by fun_prop)
      have h' := this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      convert h' using 1
      ext w
      simp
    refine hclosed.Icc_subset_of_forall_exists_gt (by simp) fun w hw z hz => ?_
    obtain ⟨ε, hε, h'⟩ := h w (hsub ⟨hw.2.1, hw.2.2.le⟩)
    obtain ⟨w', hw'⟩ := exists_between (lt_min (lt_min hz hw.2.2) (lt_add_of_pos_right w hε))
    have hw₂ := hw'.2
    simp only [lt_min_iff] at hw₂
    refine ⟨w', ?_, hw'.1, hw₂.1.1.le⟩
    have h1 := h' w ⟨hsub ⟨hw.2.1, hw.2.2.le⟩, mem_ball_self hε⟩ w'
      ⟨hsub ⟨hw.2.1.trans hw'.1.le, hw₂.1.2.le⟩, by
        rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hw'.1)]; linarith⟩
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hw'.1)] at h1
    have h2 : dist (γ u) (γ w) ≤ w - u := hw.1
    change dist (γ u) (γ w') ≤ w' - u
    linarith [dist_triangle (γ u) (γ w) (γ w')]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
  exact key (right_mem_Icc.2 huv)

/-- A curve that does not increase distances on `[0, a)` has a limit at `a` in a complete space. -/
theorem exists_tendsto_of_dist_le [CompleteSpace X] {a : ℝ} (ha : 0 < a)
    (h : ∀ u ∈ Ico 0 a, ∀ v ∈ Ico 0 a, dist (γ u) (γ v) ≤ |u - v|) :
    ∃ y, Tendsto γ (𝓝[<] a) (𝓝 y) := by
  have : Cauchy (map γ (𝓝[<] a)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    refine ⟨γ '' (Ico 0 a ∩ ball a (ε / 2)), image_mem_map ?_, ?_⟩
    · exact inter_mem (Ico_mem_nhdsLT ha)
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)))
    · rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩ _ ⟨v, ⟨hv, hv'⟩, rfl⟩
      refine (h u hu v hv).trans_lt ?_
      rw [← Real.dist_eq]
      rw [mem_ball] at hu' hv'
      linarith [dist_triangle_right u v a]
  exact CompleteSpace.complete this

/-- A geodesic segment of positive length, parametrized by arc length. -/
theorem _root_.TauCeti.IsGeodesicSegment.isShortestOn {γ : ℝ → X} {x y : X}
    (h : IsGeodesicSegment γ x y) :
    IsShortestOn (fun t => γ (t / dist x y)) (Icc 0 (dist x y)) := by
  intro u hu v hv
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · rw [← h0, Icc_self] at hu hv
    rw [mem_singleton_iff.1 hu, mem_singleton_iff.1 hv]
    simp
  have hI {w : ℝ} (hw : w ∈ Icc 0 (dist x y)) : w / dist x y ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hw.1 h0.le, (div_le_one h0).2 hw.2⟩
  change dist (γ _) (γ _) = _
  rw [h.dist_eq _ (hI hu) _ (hI hv), ← sub_div, abs_div, abs_of_pos h0, div_mul_cancel₀ _ h0.ne']

/-- A shortest path on `[0, d]` is a geodesic segment after an affine change of the parameter. -/
theorem IsShortestOn.isGeodesicSegment {γ : ℝ → X} {d : ℝ} (hd : 0 ≤ d)
    (h : IsShortestOn γ (Icc 0 d)) :
    IsGeodesicSegment (fun t => γ (t * d)) (γ 0) (γ d) where
  source := by simp
  target := by simp
  dist_eq s hs t ht := by
    have hI {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : w * d ∈ Icc 0 d :=
      ⟨mul_nonneg hw.1 hd, mul_le_of_le_one_left hd hw.2⟩
    rw [h _ (hI hs) _ (hI ht), h 0 (left_mem_Icc.2 hd) d (right_mem_Icc.2 hd), ← sub_mul, abs_mul,
      zero_sub, abs_neg]

/-- Every point of a geodesic segment lies between its end points. -/
theorem _root_.TauCeti.IsGeodesicSegment.dist_add_dist {γ : ℝ → X} {x y : X}
    (h : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (γ t) + dist (γ t) y = dist x y := by
  rw [h.dist_source_apply ht, h.dist_apply_target ht]
  ring

/-- **Two shortest paths form a shortest path** if the distance of the end points is the sum of the
two lengths. -/
theorem IsShortestOn.append {γ σ : ℝ → X} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hγ : IsShortestOn γ (Icc 0 p)) (hσ : IsShortestOn σ (Icc 0 q)) (h : γ p = σ 0)
    (hd : dist (γ 0) (σ q) = p + q) :
    IsShortestOn (fun t => if t ≤ p then γ t else σ (t - p)) (Icc 0 (p + q)) := by
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]
    exact this v hv u hu (le_of_not_ge huv)
  by_cases h1 : v ≤ p
  · simp only [h1, huv.trans h1, ite_true]
    exact hγ u ⟨hu.1, huv.trans h1⟩ v ⟨hv.1, h1⟩
  have h1' := lt_of_not_ge h1
  by_cases h2 : u ≤ p
  · simp only [h1, h2, ite_true, ite_false]
    have e1 := hγ u ⟨hu.1, h2⟩ p ⟨hp, le_rfl⟩
    have e2 := hσ 0 ⟨le_rfl, hq⟩ (v - p) ⟨by linarith, by linarith [hv.2]⟩
    have e3 := hγ 0 ⟨le_rfl, hp⟩ u ⟨hu.1, h2⟩
    have e4 := hσ (v - p) ⟨by linarith, by linarith [hv.2]⟩ q ⟨hq, le_rfl⟩
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1, hv.2])] at e1 e2 e3 e4
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    refine le_antisymm ?_ ?_
    · have := dist_triangle (γ u) (γ p) (σ (v - p))
      rw [← h] at e2
      linarith
    · have := dist_triangle4 (γ 0) (γ u) (σ (v - p)) (σ q)
      linarith
  · have h2' := lt_of_not_ge h2
    simp only [h1, h2, ite_false]
    rw [hσ _ ⟨by linarith, by linarith [hu.2]⟩ _ ⟨by linarith, by linarith [hv.2]⟩]
    congr 1
    ring

/-- A point `m` between `x` and `y`, that is, with `d(x, m) + d(m, y) = d(x, y)`, lies on a geodesic
segment from `x` to `y` if it is joined with `x` and with `y` by geodesic segments. -/
theorem exists_isGeodesicSegment_through {X : Type*} [MetricSpace X] {γ σ : ℝ → X} {x y m : X}
    (hγ : IsGeodesicSegment γ x m) (hσ : IsGeodesicSegment σ m y)
    (hm : dist x m + dist m y = dist x y) :
    ∃ τ : ℝ → X, IsGeodesicSegment τ x y ∧ ∃ t ∈ Icc (0 : ℝ) 1, τ t = m := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · have h1 : x = y := dist_eq_zero.1 h0.symm
    have h3 := dist_nonneg (x := x) (y := m)
    have h4 := dist_nonneg (x := m) (y := y)
    have h2 : x = m := dist_eq_zero.1 (by linarith)
    subst h1 h2
    exact ⟨_, isGeodesicSegment_const x, 0, by simp, rfl⟩
  have e0 (ρ : ℝ → X) {a b : X} (hρ : IsGeodesicSegment ρ a b) : ρ (0 / dist a b) = a := by
    rw [zero_div, hρ.source]
  have e1 (ρ : ℝ → X) {a b : X} (hρ : IsGeodesicSegment ρ a b) :
      ρ (dist a b / dist a b) = b := by
    rcases eq_or_ne (dist a b) 0 with h | h
    · rw [h, div_zero, hρ.source]; exact dist_eq_zero.1 h
    · rw [div_self h, hρ.target]
  have hs := hγ.isShortestOn.append dist_nonneg dist_nonneg hσ.isShortestOn
    ((e1 γ hγ).trans (e0 σ hσ).symm) (by rw [e0 γ hγ, e1 σ hσ, hm])
  rw [hm] at hs
  have hs' := hs.isGeodesicSegment h0.le
  have hsrc : (if (0 : ℝ) ≤ dist x m then γ (0 / dist x m) else σ ((0 - dist x m) / dist m y))
      = x := by
    rw [ite_eq_left dist_nonneg, e0 γ hγ]
  have htgt : (if dist x y ≤ dist x m then γ (dist x y / dist x m)
      else σ ((dist x y - dist x m) / dist m y)) = y := by
    split_ifs with h
    · have h2 : dist m y = 0 := le_antisymm (by linarith) dist_nonneg
      have h3 : m = y := dist_eq_zero.1 h2
      rw [← h3]; exact e1 γ hγ
    · rw [show dist x y - dist x m = dist m y by linarith]; exact e1 σ hσ
  simp only [hsrc, htgt] at hs'
  refine ⟨_, hs', dist x m / dist x y, ⟨by positivity, (div_le_one h0).2 (by
    linarith [dist_nonneg (x := m) (y := y)])⟩, ?_⟩
  simp only [div_mul_cancel₀ _ h0.ne', le_refl, ite_true]
  exact e1 γ hγ

/-- In a geodesic space every point between `x` and `y` lies on a geodesic segment from `x` to `y`.
-/
theorem exists_isGeodesicSegment_apply_eq {X : Type*} [MetricSpace X] [IsGeodesicSpace X]
    {x y m : X}
    (hm : dist x m + dist m y = dist x y) :
    ∃ τ : ℝ → X, IsGeodesicSegment τ x y ∧ ∃ t ∈ Icc (0 : ℝ) 1, τ t = m := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment m y
  exact exists_isGeodesicSegment_through hγ hσ hm

/-- A set is **geodesically convex** if it contains every point between two of its points. In a
geodesic space this means that it contains every shortest path between two of its points. -/
def IsGeodConvex (C : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃m⦄, dist x m + dist m y = dist x y → m ∈ C

theorem isGeodConvex_univ : IsGeodConvex (univ : Set X) := fun _ _ _ _ _ _ => mem_univ _

theorem IsGeodConvex.inter {C D : Set X} (hC : IsGeodConvex C) (hD : IsGeodConvex D) :
    IsGeodConvex (C ∩ D) := fun _ hx _ hy _ hm => ⟨hC hx.1 hy.1 hm, hD hx.2 hy.2 hm⟩

theorem isGeodConvex_iInter {ι : Sort*} {C : ι → Set X} (h : ∀ i, IsGeodConvex (C i)) :
    IsGeodConvex (⋂ i, C i) := fun _ hx _ hy _ hm =>
  mem_iInter.2 fun i => h i (mem_iInter.1 hx i) (mem_iInter.1 hy i) hm

theorem IsGeodConvex.apply_mem {C : Set X} (hC : IsGeodConvex C) {γ : ℝ → X} {x y : X}
    (hγ : IsGeodesicSegment γ x y) (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t ∈ C := hC hx hy (hγ.dist_add_dist ht)

end Defs

end TopComb.LengthSpaces
