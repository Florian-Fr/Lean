module

public import TopComb.GromovHyperbolic.PathsOutsideBalls

/-!
# Quasi-geodesics and the Morse lemma

A curve `γ` is a `C`-quasi-geodesic on a set `s` of parameters if the length of each of its parts is
at most `C` times the distance of the endpoints of the part (`IsQuasiGeodesicOn C γ s`).

**The Morse lemma** says that in a `δ`-hyperbolic space `X` a `C`-quasi-geodesic lies in the
`M`-neighbourhood of every segment `S` with the same endpoints, and `S` in the `M`-neighbourhood of
the curve, where `M` depends only on `δ` and `C`. Here `X` is any pseudometric space that satisfies
the condition on four points, geodesic or not, and `M = 2 (m + 2) (1 + C) δ` for every `m` with
`6 C ≤ 2 ^ m` (`IsGromovHyperbolicWith.exists_mem_segment_dist_le`,
`IsGromovHyperbolicWith.exists_mem_curve_dist_le`).

The first step shows that `S` is close to the curve. Take the point `x` of `S` with the largest
distance `D` from the curve, and the points `y`, `z` of `S` at distance `2 D` from `x`. They are
`D`-close to points `y'`, `z'` of the curve, and the part of the curve between `y'` and `z'` has
length at most `6 C D` and does not enter the ball of radius `D` about `x`. As `x` lies between `y`
and `z`, their Gromov product at `x` vanishes, and the estimate for curves outside a ball
gives `D ≤ 2 (m + 2) δ`. The second step is a connectedness argument: for a point `γ t` there is a
point of `S` that is close to a point before `γ t` and to a point after `γ t`.

A source is M. Bridson, A. Haefliger, *Metric spaces of non-positive curvature* (1999),
Theorem III.H.1.7.
-/

@[expose] public section

open Set Metric TauCeti

namespace TopComb.GromovHyperbolic

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b δ C : ℝ} {S : Set X}

/-- The curve `γ` is a **`C`-quasi-geodesic** on the set `s` of parameters: it is continuous, and
the length of the part of `γ` between two parameters is at most `C` times the distance of the
endpoints of the part. -/
structure IsQuasiGeodesicOn (C : ℝ) (γ : ℝ → X) (s : Set ℝ) : Prop where
  /-- A quasi-geodesic is a continuous curve. -/
  continuousOn : ContinuousOn γ s
  /-- The length of a part is at most `C` times the distance of its endpoints. -/
  eVariationOn_le : ∀ u ∈ s, ∀ v ∈ s, u ≤ v →
    eVariationOn γ (Icc u v) ≤ ENNReal.ofReal (C * dist (γ u) (γ v))

namespace IsQuasiGeodesicOn

theorem mono_const {C' : ℝ} {s : Set ℝ} (h : IsQuasiGeodesicOn C γ s) (hC : C ≤ C') :
    IsQuasiGeodesicOn C' γ s :=
  ⟨h.1, fun u hu v hv huv ↦ (h.2 u hu v hv huv).trans (by gcongr)⟩

theorem mono {s t : Set ℝ} (h : IsQuasiGeodesicOn C γ t) (hst : s ⊆ t) : IsQuasiGeodesicOn C γ s :=
  ⟨h.1.mono hst, fun u hu v hv ↦ h.2 u (hst hu) v (hst hv)⟩

end IsQuasiGeodesicOn

/-- A shortest path is a `1`-quasi-geodesic. -/
theorem _root_.TauCeti.IsGeodesicSegment.isQuasiGeodesicOn {x y : X}
    (h : IsGeodesicSegment γ x y) : IsQuasiGeodesicOn 1 γ (Icc 0 1) :=
  ⟨h.continuousOn, fun u hu v hv huv ↦ by
    rw [h.eVariationOn_eq_edist hu hv huv, one_mul, edist_dist]⟩

/-- **The `1`-quasi-geodesics are the shortest paths**: a continuous curve is a `1`-quasi-geodesic
if and only if the length of each of its parts is the distance of the endpoints. -/
theorem isQuasiGeodesicOn_one_iff {s : Set ℝ} (hγ : ContinuousOn γ s) : IsQuasiGeodesicOn 1 γ s ↔
    ∀ u ∈ s, ∀ v ∈ s, u ≤ v → eVariationOn γ (Icc u v) = edist (γ u) (γ v) := by
  refine ⟨fun h u hu v hv huv ↦ le_antisymm ?_
    (eVariationOn.edist_le γ (left_mem_Icc.2 huv) (right_mem_Icc.2 huv)),
    fun h ↦ ⟨hγ, fun u hu v hv huv ↦ ?_⟩⟩
  · simpa [edist_dist] using h.2 u hu v hv huv
  · rw [h u hu v hv huv, one_mul, edist_dist]

/-- **Every point of a segment is close to a quasi-geodesic with the same endpoints.** If `X` is
`δ`-hyperbolic, `γ` is a `C`-quasi-geodesic on `[a, b]` and `6 C ≤ 2 ^ m`, then every point of a
segment from `γ a` to `γ b` is at distance at most `2 (m + 2) δ` from a point of the curve. -/
theorem _root_.Metric.IsGromovHyperbolicWith.exists_mem_curve_dist_le
    (h : IsGromovHyperbolicWith δ X) (hC : 0 ≤ C) (hab : a ≤ b)
    (hγ : IsQuasiGeodesicOn C γ (Icc a b)) (hS : IsSegment S (γ a) (γ b)) {m : ℕ}
    (hm : 6 * C ≤ 2 ^ m) {x : X} (hx : x ∈ S) :
    ∃ t ∈ Icc a b, dist x (γ t) ≤ 2 * (m + 2) * δ := by
  -- The curve `K` is compact.
  set K := γ '' Icc a b with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hKn : K.Nonempty := (nonempty_Icc.2 hab).image γ
  have haK : γ a ∈ K := ⟨a, left_mem_Icc.2 hab, rfl⟩
  have hbK : γ b ∈ K := ⟨b, right_mem_Icc.2 hab, rfl⟩
  have hnear (y : X) : ∃ s ∈ Icc a b, infDist y K = dist y (γ s) := by
    obtain ⟨_, ⟨s, hs, rfl⟩, hys⟩ := hKc.exists_infDist_eq_dist hKn y
    exact ⟨s, hs, hys⟩
  -- The point of the segment with the largest distance `D` from `K`.
  obtain ⟨x₀, hx₀, hmax⟩ := hS.isCompact.exists_isMaxOn hS.nonempty
    (continuous_infDist_pt K).continuousOn
  set D := infDist x₀ K with hD
  suffices hDle : D ≤ 2 * (m + 2) * δ by
    obtain ⟨s, hs, hxs⟩ := hnear x
    exact ⟨s, hs, hxs ▸ (hmax hx : infDist x K ≤ D).trans hDle⟩
  have hD0 : 0 ≤ D := infDist_nonneg
  have hDle {s : ℝ} (hs : s ∈ Icc a b) : D ≤ dist x₀ (γ s) := infDist_le_dist_of_mem ⟨s, hs, rfl⟩
  -- On each side of `x₀` there is a point `y` of the segment, at distance at most `2 D`, that has a
  -- large Gromov product at `x₀` with a `D`-close point of the curve.
  have hside {e : X} (he : e ∈ K) {T : Set X} (hT : IsSegment T x₀ e) (hTS : T ⊆ S) :
      ∃ y ∈ T, dist x₀ y ≤ 2 * D ∧ ∃ s ∈ Icc a b, dist y (γ s) ≤ D ∧
        D ≤ gromovProduct x₀ y (γ s) := by
    rcases le_total (dist x₀ e) (2 * D) with h' | h'
    · obtain ⟨s, hs, rfl⟩ := he
      exact ⟨γ s, hT.right_mem, h', s, hs, by rwa [dist_self], by
        rw [gromovProduct_self]
        exact hDle hs⟩
    · obtain ⟨y, hy, hxy, -⟩ := hT.exists_dist_eq (by positivity) h'
      obtain ⟨s, hs, hys⟩ := hnear y
      have h1 : dist y (γ s) ≤ D := hys ▸ hmax (hTS hy)
      refine ⟨y, hy, hxy.le, s, hs, h1, ?_⟩
      rw [gromovProduct_eq, hxy]
      linarith [hDle hs]
  obtain ⟨S₁, S₂, hS₁, hS₂, hS₁₂⟩ := hS.exists_subsegments hx₀
  obtain ⟨y, hy, hy2, s, hs, hys, hyg⟩ := hside haK hS₁.symm (hS₁₂ ▸ subset_union_left)
  obtain ⟨z, hz, hz2, t, ht, hzt, hzg⟩ := hside hbK hS₂ (hS₁₂ ▸ subset_union_right)
  -- The point `x₀` lies between `y` and `z`.
  have h0 : gromovProduct x₀ y z = 0 := by
    have h1 := hS₁.dist_add_dist hy
    have h2 := hS₂.dist_add_dist hz
    have h3 := hS.dist_add_dist hx₀
    have h4 := dist_triangle4 (γ a) y z (γ b)
    refine le_antisymm ?_ (gromovProduct_nonneg _ _ _)
    rw [gromovProduct_eq, dist_comm x₀ y]
    linarith
  -- The Gromov product of the points of the curve, by the estimate for curves outside a ball.
  have hst : D - 6 * C * D / 2 ^ (m + 1) - m * δ ≤ gromovProduct x₀ (γ s) (γ t) := by
    have hd : dist (γ s) (γ t) ≤ 6 * D := by
      linarith [dist_triangle4 (γ s) y z (γ t), dist_triangle_left y z x₀, dist_comm (γ s) y]
    have key {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
        (hd : dist (γ u) (γ v) ≤ 6 * D) :
        D - 6 * C * D / 2 ^ (m + 1) - m * δ ≤ gromovProduct x₀ (γ u) (γ v) := by
      have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
      refine h.le_gromovProduct_of_curve huv (hγ.continuousOn.mono hsub) (by positivity)
        ((hγ.eVariationOn_le u hu v hv huv).trans ?_) (fun r hr ↦ hDle (hsub hr)) m
      refine ENNReal.ofReal_le_ofReal ?_
      calc C * dist (γ u) (γ v) ≤ C * (6 * D) := by gcongr
        _ = 6 * C * D := by ring
    rcases le_total s t with h' | h'
    · exact key hs ht h' hd
    · rw [gromovProduct_comm]
      exact key ht hs h' (by rwa [dist_comm])
  have h1 := h.le_gromovProduct x₀ y (γ s) (γ t)
  have h2 := h.le_gromovProduct x₀ y (γ t) z
  rw [h0] at h2
  have h3 : 6 * C * D / 2 ^ (m + 1) ≤ D / 2 := by
    rw [pow_succ, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_le_mul_of_nonneg_right hm hD0]
  have h4 : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg m) h.nonneg
  have h5 : 0 ≤ 6 * C * D / 2 ^ (m + 1) := by positivity
  rw [gromovProduct_comm x₀ z] at hzg
  have hδ := h.nonneg
  rcases min_le_iff.1 (sub_le_iff_le_add.1 h2) with h6 | h6
  · rcases min_le_iff.1 (sub_le_iff_le_add.1 (h1.trans h6)) with h7 | h7 <;> linarith
  · linarith

/-- **The Morse lemma**: if `X` is `δ`-hyperbolic, `γ` is a `C`-quasi-geodesic on `[a, b]` and
`6 C ≤ 2 ^ m`, then every point of the curve is at distance at most `2 (m + 2) (1 + C) δ` from a
point of a segment from `γ a` to `γ b`. This is Theorem 8.4.20 of D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry* (2001), with an explicit constant. -/
theorem _root_.Metric.IsGromovHyperbolicWith.exists_mem_segment_dist_le
    (h : IsGromovHyperbolicWith δ X) (hC : 0 ≤ C) (hγ : IsQuasiGeodesicOn C γ (Icc a b))
    (hS : IsSegment S (γ a) (γ b)) {m : ℕ} (hm : 6 * C ≤ 2 ^ m) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ x ∈ S, dist (γ t) x ≤ 2 * (m + 2) * (1 + C) * δ := by
  have hab : a ≤ b := ht.1.trans ht.2
  set H := 2 * (m + 2) * δ with hH
  have hH0 : 0 ≤ H := mul_nonneg (by positivity) h.nonneg
  have h1 : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h2 : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hc1 : IsCompact (γ '' Icc a t) :=
    isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono h1)
  have hc2 : IsCompact (γ '' Icc t b) :=
    isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono h2)
  -- A point of the segment that is close to points of the curve before and after `t`.
  obtain ⟨x, hx, hx1, hx2⟩ := hS.exists_le_and_le (δ := H) (continuous_infDist_pt (γ '' Icc a t))
    (continuous_infDist_pt (γ '' Icc t b)) (fun x hx ↦ by
      obtain ⟨s, hs, hxs⟩ := h.exists_mem_curve_dist_le hC hab hγ hS hm hx
      rcases le_total s t with h' | h'
      · exact Or.inl ((infDist_le_dist_of_mem
          (mem_image_of_mem γ (mem_Icc.2 ⟨hs.1, h'⟩))).trans hxs)
      · exact Or.inr ((infDist_le_dist_of_mem
          (mem_image_of_mem γ (mem_Icc.2 ⟨h', hs.2⟩))).trans hxs))
    (by rwa [infDist_zero_of_mem (mem_image_of_mem γ (left_mem_Icc.2 ht.1))])
    (by rwa [infDist_zero_of_mem (mem_image_of_mem γ (right_mem_Icc.2 ht.2))])
  obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := hc1.exists_infDist_eq_dist ((nonempty_Icc.2 ht.1).image γ) x
  obtain ⟨_, ⟨r, hr, rfl⟩, hr'⟩ := hc2.exists_infDist_eq_dist ((nonempty_Icc.2 ht.2).image γ) x
  rw [hs'] at hx1
  rw [hr'] at hx2
  have hsr : dist (γ s) (γ r) ≤ 2 * H := by linarith [dist_triangle_left (γ s) (γ r) x]
  -- The curve between these points is short.
  have hlen := hγ.eVariationOn_le s (h1 hs) r (h2 hr) (hs.2.trans hr.1)
  have hsum : dist (γ s) (γ t) + dist (γ t) (γ r) ≤ C * (2 * H) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← edist_dist, ← edist_dist]
    calc edist (γ s) (γ t) + edist (γ t) (γ r)
        ≤ eVariationOn γ (Icc s t) + eVariationOn γ (Icc t r) :=
          add_le_add (eVariationOn.edist_le γ (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2))
            (eVariationOn.edist_le γ (left_mem_Icc.2 hr.1) (right_mem_Icc.2 hr.1))
      _ = eVariationOn γ (Icc s r) := by
          rw [← eVariationOn.union γ (isGreatest_Icc hs.2) (isLeast_Icc hr.1),
            Icc_union_Icc_eq_Icc hs.2 hr.1]
      _ ≤ _ := hlen.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  refine ⟨x, hx, ?_⟩
  have h3 : 2 * (m + 2) * (1 + C) * δ = H + C * H := by rw [hH]; ring
  rw [h3]
  rcases le_total (dist (γ s) (γ t)) (dist (γ t) (γ r)) with h' | h'
  · linarith [dist_triangle_right (γ t) x (γ s), dist_comm (γ t) (γ s)]
  · linarith [dist_triangle_right (γ t) x (γ r)]

/-! ### Stability of quasi-geodesics -/

/-- The space `X` is **quasi-geodesically stable**: for every `C` there is a number `M` such that
every `C`-quasi-geodesic lies in the closed `M`-neighbourhood of every segment with the same
endpoints. -/
def IsQuasiGeodesicallyStable (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ C : ℝ, ∃ M : ℝ, ∀ ⦃γ : ℝ → X⦄ ⦃a b : ℝ⦄ ⦃S : Set X⦄, IsQuasiGeodesicOn C γ (Icc a b) →
    IsSegment S (γ a) (γ b) → ∀ t ∈ Icc a b, ∃ x ∈ S, dist (γ t) x ≤ M

/-- **The constant of the Morse lemma depends only on `δ` and `C`**, and not on the space. -/
theorem exists_forall_isQuasiGeodesicOn_dist_le (δ C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (X : Type*) [PseudoMetricSpace X], IsGromovHyperbolicWith δ X →
      ∀ ⦃γ : ℝ → X⦄ ⦃a b : ℝ⦄ ⦃S : Set X⦄, IsQuasiGeodesicOn C γ (Icc a b) →
        IsSegment S (γ a) (γ b) →
          (∀ t ∈ Icc a b, ∃ x ∈ S, dist (γ t) x ≤ M) ∧
            (a ≤ b → ∀ x ∈ S, ∃ t ∈ Icc a b, dist x (γ t) ≤ M) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (6 * max C 0) (one_lt_two (α := ℝ))
  have hC : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨2 * (m + 2) * (1 + max C 0) * |δ|, by positivity, fun X _ h γ a b S hγ hS ↦ ?_⟩
  rw [abs_of_nonneg h.nonneg]
  have hγ' := hγ.mono_const (le_max_left C 0)
  refine ⟨fun t ht ↦ h.exists_mem_segment_dist_le hC hγ' hS hm.le ht, fun hab x hx ↦ ?_⟩
  obtain ⟨t, ht, hxt⟩ := h.exists_mem_curve_dist_le hC hab hγ' hS hm.le hx
  refine ⟨t, ht, hxt.trans ?_⟩
  have hδ := h.nonneg
  calc 2 * (m + 2) * δ = 2 * (m + 2) * 1 * δ := by ring
    _ ≤ 2 * (m + 2) * (1 + max C 0) * δ := by
        gcongr
        linarith

/-- **Hyperbolic spaces are quasi-geodesically stable.** -/
theorem isQuasiGeodesicallyStable [IsGromovHyperbolic X] : IsQuasiGeodesicallyStable X := by
  obtain ⟨δ, hδ⟩ := (isGromovHyperbolic_iff X).1 ‹_›
  intro C
  obtain ⟨M, -, hM⟩ := exists_forall_isQuasiGeodesicOn_dist_le δ C
  exact ⟨M, fun γ a b S hγ hS ↦ (hM X hδ hγ hS).1⟩

end TopComb.GromovHyperbolic
