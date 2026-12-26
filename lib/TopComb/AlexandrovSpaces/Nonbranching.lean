module

public import TopComb.AlexandrovSpaces.Hinge

/-!
# Shortest paths do not branch

In a metric space of curvature at least `κ` a geodesic is determined by any of its pieces. All
statements of this file concern the local curvature bound `CurvatureGE κ X`, and geodesics are
curves parametrized by arc length that are locally shortest paths (`IsLocalGeodesicOn`). Neither
completeness nor local compactness is needed.

* `eqOn_of_eqOn_Icc`: **nonbranching**. Two geodesics on an interval that coincide on a smaller
  interval coincide.
* `exists_isLocalGeodesicOn_union`: two geodesics with a common piece are pieces of one geodesic.
* `eqOn_of_upperAngle_eq_zero_of_curvatureGE`: two geodesics that start at one point with angle zero
  coincide as long as both are defined.
* `eqOn_of_two_common_points`: two shortest paths with two common points coincide between these
  points, except when these are the end points of both paths.

These are Exercises 10.1.2, 10.1.4 and 10.1.5 of D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry* (2001).
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology Pointwise

namespace TopComb.AlexandrovSpaces

/-! ### Change of the parameter -/

section Parameter

variable {X : Type*} [PseudoMetricSpace X] {γ η η' : ℝ → X} {s : Set ℝ}

/-- A shortest path with a shift of the parameter. -/
theorem _root_.TopComb.LengthSpaces.IsShortestOn.comp_const_add (h : IsShortestOn γ s) (c : ℝ) :
    IsShortestOn (fun t => γ (c + t)) ((fun t => c + t) ⁻¹' s) := fun u hu v hv => by
  rw [h _ hu _ hv]; congr 1; ring

/-- A shortest path with the opposite direction. -/
theorem _root_.TopComb.LengthSpaces.IsShortestOn.comp_const_sub (h : IsShortestOn γ s) (c : ℝ) :
    IsShortestOn (fun t => γ (c - t)) ((fun t => c - t) ⁻¹' s) := fun u hu v hv => by
  rw [h _ hu _ hv, abs_sub_comm]; congr 1; ring

/-- A geodesic with the opposite direction. -/
theorem _root_.TopComb.LengthSpaces.IsLocalGeodesicOn.comp_neg (h : IsLocalGeodesicOn γ s) :
    IsLocalGeodesicOn (fun t => γ (-t)) (-s) := fun t ht => by
  obtain ⟨ε, hε, h'⟩ := h (-t) ht
  refine ⟨ε, hε, fun u hu v hv => ?_⟩
  have hmem {w : ℝ} (hw : w ∈ -s ∩ ball t ε) : -w ∈ s ∩ ball (-t) ε :=
    ⟨hw.1, by rw [mem_ball, dist_neg_neg]; exact hw.2⟩
  rw [h' _ (hmem hu) _ (hmem hv), abs_sub_comm]
  congr 1; ring

/-- Near an inner point of an interval a geodesic is a shortest path on a symmetric interval. -/
theorem _root_.TopComb.LengthSpaces.IsLocalGeodesicOn.exists_isShortestOn_Icc
    (h : IsLocalGeodesicOn γ s) {t : ℝ} (ht : s ∈ 𝓝 t) :
    ∃ δ > 0, ∀ ε ≤ δ, IsShortestOn (fun u => γ (t + u)) (Icc (-ε) ε) := by
  obtain ⟨ε, hε, h'⟩ := h t (mem_of_mem_nhds ht)
  obtain ⟨ρ, hρ, hs⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (ball_mem_nhds t hε))
  refine ⟨ρ / 2, by positivity, fun δ hδ => (h'.comp_const_add t).mono fun u hu => hs ?_⟩
  rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
  constructor <;> linarith [hu.1, hu.2]

/-- The upper angle only depends on the curves near the common point. -/
theorem upperAngle_congr_right {ε : ℝ} (hε : 0 < ε) (h : EqOn η η' (Icc 0 ε)) :
    upperAngle γ η = upperAngle γ η' := by
  refine limsup_congr ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin (Ioo_mem_nhdsGT hε)] with q hq
  simp only [compAngleAt, h ⟨le_rfl, hε.le⟩, h (Ioo_subset_Icc_self hq.2)]

end Parameter

variable {X : Type*} [MetricSpace X] {κ : ℝ} {γ σ : ℝ → X}

/-! ### Angle zero -/

/-- Two shortest paths that start at one point with angle zero coincide near this point. -/
theorem CurvatureGE.exists_eqOn_of_upperAngle_eq_zero [CurvatureGE κ X] {a : ℝ} (ha : 0 < a)
    (hγ : IsShortestOn γ (Icc 0 a)) (hσ : IsShortestOn σ (Icc 0 a)) (h0 : γ 0 = σ 0)
    (hθ : upperAngle γ σ = 0) : ∃ ε > 0, EqOn γ σ (Icc 0 ε) := by
  obtain ⟨r₁, hr₁, h₁⟩ := CurvatureGE.exists_ball (κ := κ) (γ 0)
  obtain ⟨r₂, hr₂, h₂⟩ := exists_ball_perimeter_lt κ (γ 0)
  have hr : 0 < min a (min r₁ r₂) := by positivity
  refine ⟨min a (min r₁ r₂) / 2, by positivity, fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact h0
  have hs' : s < min a (min r₁ r₂) := by linarith [hs.2]
  simp only [lt_min_iff] at hs'
  obtain ⟨sa, s1, s2⟩ := hs'
  have hγ' := hγ.mono (Icc_subset_Icc_right sa.le)
  have hσ' := hσ.mono (Icc_subset_Icc_right sa.le)
  have d1 := hγ.dist_zero ⟨hs.1, sa.le⟩
  have d2 := hσ.dist_zero ⟨hs.1, sa.le⟩
  have m1 : MapsTo γ (Icc 0 s) (ball (γ 0) r₁) := fun t ht => by
    rw [mem_ball', hγ'.dist_zero ht]; exact ht.2.trans_lt s1
  have m2 : MapsTo σ (Icc 0 s) (ball (γ 0) r₁) := fun t ht => by
    rw [mem_ball', h0, hσ'.dist_zero ht]; exact ht.2.trans_lt s1
  have hP := h₂ (γ 0) (mem_ball_self hr₂) (γ s) (by rwa [mem_ball', d1]) (σ s)
    (by rwa [mem_ball', h0, d2])
  have hmod := isModelTriangle_dist hP
  rw [dist_comm (σ s) (γ 0), dist_comm (σ s) (γ s), d1, h0, d2] at hmod
  rw [dist_comm (σ s) (γ 0), d1, h0, d2] at hP
  have h1 := h₁.compAngle_le_upperAngle hs0 hs0 hγ' hσ' h0 m1 m2 hP
  have h2 := hav_le_of_compAngle_le hmod.swap hs0 hs0 (upperAngle_le_pi γ σ) h1
  rw [hθ, cos_zero, sub_self, sub_self, hav_zero_right, zero_div, mul_zero, add_zero] at h2
  by_contra hne
  exact absurd (hav_pos (κ := κ) (dist_pos.2 hne) hmod.lt₃.le) (not_lt.2 h2)

/-! ### Nonbranching -/

/-- Two shortest paths that coincide up to an inner point coincide a little further. -/
private theorem exists_eqOn_right [CurvatureGE κ X] {a : ℝ} (ha : 0 < a)
    (hγ : IsShortestOn γ (Icc (-a) a)) (hσ : IsShortestOn σ (Icc (-a) a))
    (h : EqOn γ σ (Icc (-a) 0)) : ∃ ε > 0, EqOn γ σ (Icc 0 ε) := by
  have h0 : γ 0 = σ 0 := h ⟨by linarith, le_rfl⟩
  have hsub : Icc 0 a ⊆ Icc (-a) a := Icc_subset_Icc_left (by linarith)
  refine CurvatureGE.exists_eqOn_of_upperAngle_eq_zero (κ := κ) ha (hγ.mono hsub) (hσ.mono hsub)
    h0 ?_
  have h1 := CurvatureGE.upperAngle_add_eq_pi (κ := κ) ha ha ha hγ (hσ.mono hsub) h0
  have h2 : upperAngle σ (fun t => γ (-t)) = upperAngle σ (fun t => σ (-t)) :=
    upperAngle_congr_right ha fun t ht => h ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [h2, (hasAngle_pi_of_isShortestOn ha ha hσ).upperAngle_eq] at h1
  linarith

private theorem eqOn_right [CurvatureGE κ X] {s : Set ℝ} (hs : s.OrdConnected)
    (hγ : IsLocalGeodesicOn γ s) (hσ : IsLocalGeodesicOn σ s) {a b : ℝ} (hab : a < b)
    (has : a ∈ s) (h : EqOn γ σ (Icc a b)) {t : ℝ} (ht : t ∈ s) (hbt : b ≤ t) : γ t = σ t := by
  have hsub : Icc a t ⊆ s := hs.out has ht
  -- the parameters `u` such that the curves coincide on `[a, u]`
  have key : Icc b t ⊆ {u | EqOn γ σ (Icc a u)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (isClosed_of_closure_subset fun u hu => ?_)
      h ?_
    · have hut : u ∈ Icc b t := closure_minimal inter_subset_right isClosed_Icc hu
      have hau : a < u := hab.trans_le hut.1
      have hlt : EqOn γ σ (Ico a u) := fun v hv => by
        obtain ⟨w, hw, hvw⟩ := mem_closure_iff_nhds.1 hu _ (Ioi_mem_nhds hv.2)
        exact hvw.1 ⟨hv.1, (mem_Ioi.1 hw).le⟩
      refine ⟨fun v hv => ?_, hut⟩
      rcases hv.2.lt_or_eq with hvu | rfl
      · exact hlt ⟨hv.1, hvu⟩
      have hne : (𝓝[Ioo a v] v).NeBot := right_nhdsWithin_Ioo_neBot hau
      have hsub' : Ioo a v ⊆ s := fun w hw => hsub ⟨hw.1.le, hw.2.le.trans hut.2⟩
      have hv : v ∈ s := hsub ⟨hau.le, hut.2⟩
      refine tendsto_nhds_unique (((hγ.continuousOn v hv).mono hsub'))
        (((hσ.continuousOn v hv).mono hsub').congr' ?_)
      exact eventually_mem_nhdsWithin.mono fun w hw => (hlt ⟨hw.1.le, hw.2⟩).symm
    · rintro u ⟨hu, hub, hut⟩
      have hau : a < u := hab.trans_le hub
      have hnhds : s ∈ 𝓝 u := mem_of_superset (Icc_mem_nhds hau hut) hsub
      obtain ⟨δ₁, hδ₁, h₁⟩ := hγ.exists_isShortestOn_Icc hnhds
      obtain ⟨δ₂, hδ₂, h₂⟩ := hσ.exists_isShortestOn_Icc hnhds
      have hδ : 0 < min (min δ₁ δ₂) (u - a) := lt_min (lt_min hδ₁ hδ₂) (by linarith)
      obtain ⟨ε, hε, hE⟩ := exists_eqOn_right (κ := κ) hδ
        (h₁ _ ((min_le_left _ _).trans (min_le_left _ _)))
        (h₂ _ ((min_le_left _ _).trans (min_le_right _ _)))
        fun v hv => hu ⟨by linarith [hv.1, min_le_right (min δ₁ δ₂) (u - a)], by linarith [hv.2]⟩
      filter_upwards [Ioo_mem_nhdsGT (show u < u + ε by linarith)] with w hw v hv
      rcases le_total v u with hvu | hvu
      · exact hu ⟨hv.1, hvu⟩
      · have := hE (x := v - u) ⟨by linarith, by linarith [hv.2, hw.2]⟩
        simpa using this
  exact key ⟨hbt, le_rfl⟩ ⟨(hab.trans_le hbt).le, le_rfl⟩

/-- **Geodesics do not branch** in a metric space of curvature at least `κ`: two geodesics on an
interval `s` that coincide on an interval `[a, b]` with `a < b` coincide on `s`. (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 10.1.2.) -/
theorem eqOn_of_eqOn_Icc [CurvatureGE κ X] {s : Set ℝ} (hs : s.OrdConnected)
    (hγ : IsLocalGeodesicOn γ s) (hσ : IsLocalGeodesicOn σ s) {a b : ℝ} (hab : a < b)
    (has : a ∈ s) (hbs : b ∈ s) (h : EqOn γ σ (Icc a b)) : EqOn γ σ s := by
  intro t ht
  rcases le_total b t with hbt | htb
  · exact eqOn_right (κ := κ) hs hγ hσ hab has h ht hbt
  rcases le_total a t with hat | hta
  · exact h ⟨hat, htb⟩
  -- reverse the direction
  have hs' : (-s).OrdConnected := ⟨fun x hx y hy z hz => hs.out hy hx
    ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩
  have := eqOn_right (κ := κ) hs' hγ.comp_neg hσ.comp_neg (neg_lt_neg hab)
    (by simpa using hbs) (fun u hu => h ⟨by linarith [hu.2], by linarith [hu.1]⟩) (t := -t)
    (by simpa using ht) (neg_le_neg hta)
  simpa using this

/-- **Geodesics with a common piece are pieces of one geodesic** in a metric space of curvature at
least `κ`. Here `γ` is a geodesic on the interval `s`, `σ` is a geodesic on the interval `t`, and
they coincide on an interval `[a, b]` with `a < b` contained in both. (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Exercise 10.1.2.) -/
theorem exists_isLocalGeodesicOn_union [CurvatureGE κ X] {s t : Set ℝ} (hs : s.OrdConnected)
    (ht : t.OrdConnected) (hγ : IsLocalGeodesicOn γ s) (hσ : IsLocalGeodesicOn σ t) {a b : ℝ}
    (hab : a < b) (ha : a ∈ s ∩ t) (hb : b ∈ s ∩ t) (h : EqOn γ σ (Icc a b)) :
    ∃ τ : ℝ → X, IsLocalGeodesicOn τ (s ∪ t) ∧ EqOn τ γ s ∧ EqOn τ σ t := by
  classical
  have hst : EqOn γ σ (s ∩ t) := eqOn_of_eqOn_Icc (κ := κ) (hs.inter ht)
    (hγ.mono inter_subset_left) (hσ.mono inter_subset_right) hab ha hb h
  set τ : ℝ → X := fun u => if u ∈ s then γ u else σ u
  have hτs : EqOn τ γ s := fun u hu => ite_eq_left hu
  have hτt : EqOn τ σ t := fun u hu => by
    by_cases hus : u ∈ s
    · rw [hτs hus, hst ⟨hus, hu⟩]
    · exact ite_eq_right hus
  -- near every parameter of the union the curve is one of the two geodesics
  have main {s' : Set ℝ} {γ' : ℝ → X} (hγ' : IsLocalGeodesicOn γ' s') (hτ : EqOn τ γ' s') {u : ℝ}
      (hu : u ∈ s') (hnear : ∃ ε > 0, (s ∪ t) ∩ ball u ε ⊆ s') :
      ∃ ε > 0, IsShortestOn τ ((s ∪ t) ∩ ball u ε) := by
    obtain ⟨ε₁, hε₁, h₁⟩ := hγ' u hu
    obtain ⟨ε₂, hε₂, h₂⟩ := hnear
    have hsub : (s ∪ t) ∩ ball u (min ε₁ ε₂) ⊆ s' ∩ ball u ε₁ := fun v hv =>
      ⟨h₂ ⟨hv.1, ball_subset_ball (min_le_right _ _) hv.2⟩,
        ball_subset_ball (min_le_left _ _) hv.2⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun v hv w hw => ?_⟩
    rw [hτ (hsub hv).1, hτ (hsub hw).1]
    exact h₁ v (hsub hv) w (hsub hw)
  have hnear (u : ℝ) (hu : u ∈ s ∪ t) : (u ∈ s ∧ ∃ ε > 0, (s ∪ t) ∩ ball u ε ⊆ s) ∨
      (u ∈ t ∧ ∃ ε > 0, (s ∪ t) ∩ ball u ε ⊆ t) := by
    -- an interval that contains `a`, `b` and a point beyond `u` contains a neighbourhood of `u`
    -- in the union
    have aux {s' : Set ℝ} (hs' : s'.OrdConnected) (ha' : a ∈ s') (hb' : b ∈ s') {w : ℝ}
        (hw : w ∈ s') (hwu : (a < u ∧ u < w) ∨ (w < u ∧ u < b)) :
        u ∈ s' ∧ ∃ ε > 0, (s ∪ t) ∩ ball u ε ⊆ s' := by
      rcases hwu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (Icc_mem_nhds h1 h2)
        exact ⟨hs'.out ha' hw ⟨h1.le, h2.le⟩, ε, hε, fun v hv => hs'.out ha' hw (h3 hv.2)⟩
      · obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (Icc_mem_nhds h1 h2)
        exact ⟨hs'.out hw hb' ⟨h1.le, h2.le⟩, ε, hε, fun v hv => hs'.out hw hb' (h3 hv.2)⟩
    -- the same if `u` is the last or the first point of the union
    have aux' {s' : Set ℝ} (hs' : s'.OrdConnected) (ha' : a ∈ s') (hb' : b ∈ s') (hu' : u ∈ s')
        (hwu : (a < u ∧ ∀ w ∈ s ∪ t, w ≤ u) ∨ (u < b ∧ ∀ w ∈ s ∪ t, u ≤ w)) :
        ∃ ε > 0, (s ∪ t) ∩ ball u ε ⊆ s' := by
      rcases hwu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (Ioi_mem_nhds h1)
        exact ⟨ε, hε, fun v hv => hs'.out ha' hu' ⟨(h3 hv.2).le, h2 v hv.1⟩⟩
      · obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (Iio_mem_nhds h1)
        exact ⟨ε, hε, fun v hv => hs'.out hu' hb' ⟨h2 v hv.1, (h3 hv.2).le⟩⟩
    rcases lt_or_ge a u with hau | hau
    · by_cases hw : ∃ w ∈ s ∪ t, u < w
      · obtain ⟨w, hw | hw, huw⟩ := hw
        · exact .inl (aux hs ha.1 hb.1 hw (.inl ⟨hau, huw⟩))
        · exact .inr (aux ht ha.2 hb.2 hw (.inl ⟨hau, huw⟩))
      · push Not at hw
        rcases hu with hu | hu
        · exact .inl ⟨hu, aux' hs ha.1 hb.1 hu (.inl ⟨hau, hw⟩)⟩
        · exact .inr ⟨hu, aux' ht ha.2 hb.2 hu (.inl ⟨hau, hw⟩)⟩
    · have hub : u < b := hau.trans_lt hab
      by_cases hw : ∃ w ∈ s ∪ t, w < u
      · obtain ⟨w, hw | hw, huw⟩ := hw
        · exact .inl (aux hs ha.1 hb.1 hw (.inr ⟨huw, hub⟩))
        · exact .inr (aux ht ha.2 hb.2 hw (.inr ⟨huw, hub⟩))
      · push Not at hw
        rcases hu with hu | hu
        · exact .inl ⟨hu, aux' hs ha.1 hb.1 hu (.inr ⟨hub, hw⟩)⟩
        · exact .inr ⟨hu, aux' ht ha.2 hb.2 hu (.inr ⟨hub, hw⟩)⟩
  refine ⟨τ, fun u hu => ?_, hτs, hτt⟩
  rcases hnear u hu with ⟨hu', hn⟩ | ⟨hu', hn⟩
  · exact main hγ hτs hu' hn
  · exact main hσ hτt hu' hn

/-- **Geodesics with angle zero.** In a metric space of curvature at least `κ` two geodesics on an
interval `s` that contains `[0, a]` for some `a > 0`, with `γ 0 = σ 0` and angle zero at this point,
coincide on `s`. So of two geodesics that start at one point with angle zero, one is a part of the
other. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 10.1.4.) -/
theorem eqOn_of_upperAngle_eq_zero_of_curvatureGE [CurvatureGE κ X] {s : Set ℝ}
    (hs : s.OrdConnected) (hγ : IsLocalGeodesicOn γ s) (hσ : IsLocalGeodesicOn σ s) {a : ℝ}
    (ha : 0 < a) (h0s : 0 ∈ s) (has : a ∈ s) (h0 : γ 0 = σ 0) (hθ : upperAngle γ σ = 0) :
    EqOn γ σ s := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hγ 0 h0s
  obtain ⟨ε₂, hε₂, h₂⟩ := hσ 0 h0s
  have hρ : 0 < min a (min ε₁ ε₂ / 2) := by positivity
  have hsub {r : ℝ} (hr : min ε₁ ε₂ ≤ r) : Icc 0 (min a (min ε₁ ε₂ / 2)) ⊆ s ∩ ball 0 r :=
    fun u hu => ⟨hs.out h0s has ⟨hu.1, hu.2.trans (min_le_left _ _)⟩, by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [hu.2, min_le_right a (min ε₁ ε₂ / 2), lt_min hε₁ hε₂]⟩
  obtain ⟨ε, hε, h⟩ := CurvatureGE.exists_eqOn_of_upperAngle_eq_zero (κ := κ) hρ
    (h₁.mono (hsub (min_le_left _ _))) (h₂.mono (hsub (min_le_right _ _))) h0 hθ
  have hb : 0 < min a ε := lt_min ha hε
  exact eqOn_of_eqOn_Icc (κ := κ) hs hγ hσ hb h0s
    (hs.out h0s has ⟨hb.le, min_le_left _ _⟩) (h.mono (Icc_subset_Icc_right (min_le_right _ _)))

/-! ### Two common points -/

/-- If one of the paths continues before the first common point, the paths coincide between the
common points. -/
private theorem eqOn_of_pos [CurvatureGE κ X] {l m s₁ s₂ t₁ t₂ : ℝ} (hγ : IsShortestOn γ (Icc 0 l))
    (hσ : IsShortestOn σ (Icc 0 m)) (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hs₂ : s₂ ≤ l) (ht₁ : 0 ≤ t₁)
    (ht : t₁ < t₂) (ht₂ : t₂ ≤ m) (h₁ : γ s₁ = σ t₁) (h₂ : γ s₂ = σ t₂) :
    ∀ u ∈ Icc 0 (s₂ - s₁), γ (s₁ + u) = σ (t₁ + u) := by
  have e : s₂ - s₁ = t₂ - t₁ := by
    have h3 := hγ s₂ ⟨by linarith, hs₂⟩ s₁ ⟨hs₁.le, by linarith⟩
    rw [h₁, h₂, hσ t₂ ⟨by linarith, ht₂⟩ t₁ ⟨ht₁, by linarith⟩, abs_of_pos (by linarith),
      abs_of_pos (by linarith)] at h3
    exact h3.symm
  have hσ' : IsShortestOn (fun u => σ (t₁ + u)) (Icc 0 (s₂ - s₁)) :=
    (hσ.comp_const_add t₁).mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hτ := (hγ.mono (Icc_subset_Icc_right (hs.le.trans hs₂))).append hs₁.le (by linarith) hσ'
    (by rw [add_zero, h₁]) (by
      rw [show t₁ + (s₂ - s₁) = t₂ by linarith, ← h₂, hγ.dist_zero ⟨by linarith, hs₂⟩]; ring)
  rw [add_sub_cancel] at hτ
  have key := eqOn_of_eqOn_Icc (κ := κ) (ordConnected_Icc)
    (hγ.mono (Icc_subset_Icc_right hs₂)).isLocalGeodesicOn hτ.isLocalGeodesicOn hs₁
    ⟨le_rfl, by linarith⟩ ⟨hs₁.le, hs.le⟩ fun u hu => by simp [hu.2]
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp [h₁]
  have := key (x := s₁ + u) ⟨by linarith, by linarith [hu.2]⟩
  simpa [hu0.not_ge] using this

/-- **Shortest paths with two common points** `γ s₁ = σ t₁` and `γ s₂ = σ t₂` in a metric space of
curvature at least `κ`: if the common points are not the end points of both paths, then the paths
coincide between them. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 10.1.5.) The paths then are pieces of one geodesic by
`exists_isLocalGeodesicOn_union`. -/
theorem eqOn_of_two_common_points [CurvatureGE κ X] {l m s₁ s₂ t₁ t₂ : ℝ}
    (hγ : IsShortestOn γ (Icc 0 l)) (hσ : IsShortestOn σ (Icc 0 m)) (hs₁ : 0 ≤ s₁) (hs : s₁ < s₂)
    (hs₂ : s₂ ≤ l) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (ht₂ : t₂ ≤ m) (h₁ : γ s₁ = σ t₁)
    (h₂ : γ s₂ = σ t₂) (hne : ¬ (s₁ = 0 ∧ s₂ = l ∧ t₁ = 0 ∧ t₂ = m)) :
    ∀ u ∈ Icc 0 (s₂ - s₁), γ (s₁ + u) = σ (t₁ + u) := by
  have e : s₂ - s₁ = t₂ - t₁ := by
    have h3 := hγ s₂ ⟨by linarith, hs₂⟩ s₁ ⟨hs₁, by linarith⟩
    rw [h₁, h₂, hσ t₂ ⟨by linarith, ht₂⟩ t₁ ⟨ht₁, by linarith⟩, abs_of_pos (by linarith),
      abs_of_pos (by linarith)] at h3
    exact h3.symm
  have hγ' : IsShortestOn (fun u => γ (l - u)) (Icc 0 l) :=
    (hγ.comp_const_sub l).mono fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hσ' : IsShortestOn (fun u => σ (m - u)) (Icc 0 m) :=
    (hσ.comp_const_sub m).mono fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  intro u hu
  rcases hs₁.lt_or_eq with h | h
  · exact eqOn_of_pos (κ := κ) hγ hσ h hs hs₂ ht₁ ht ht₂ h₁ h₂ u hu
  rcases ht₁.lt_or_eq with h' | h'
  · exact (eqOn_of_pos (κ := κ) hσ hγ h' ht ht₂ hs₁ hs hs₂ h₁.symm h₂.symm u (e ▸ hu)).symm
  rcases hs₂.lt_or_eq with h'' | h''
  · have := eqOn_of_pos (κ := κ) hγ' hσ' (s₁ := l - s₂) (s₂ := l - s₁) (t₁ := m - t₂)
      (t₂ := m - t₁) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by simpa using h₂) (by simpa using h₁) (s₂ - s₁ - u)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    convert this using 2 <;> linarith
  rcases ht₂.lt_or_eq with h''' | h'''
  · have := eqOn_of_pos (κ := κ) hσ' hγ' (s₁ := m - t₂) (s₂ := m - t₁) (t₁ := l - s₂)
      (t₂ := l - s₁) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by simpa using h₂.symm) (by simpa using h₁.symm) (s₂ - s₁ - u)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    convert this.symm using 2 <;> linarith
  exact absurd ⟨h.symm, h'', h'.symm, h'''⟩ hne

end TopComb.AlexandrovSpaces
